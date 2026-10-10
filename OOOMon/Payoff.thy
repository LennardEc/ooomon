(*  THE WITNESS: a legal event sequence, the gapped trace it builds, and the verdict the real
    monitor emits at a formula whose completion gate was unsatisfiable before the window
    campaign.

    Everything here is INSTANTIATION.  No lemma of the development is weakened, restated or
    given an extra hypothesis; nothing in OOOMon is touched.  The auxiliary facts about
    lower/upper/all_gaps are reproved from the definitions rather than cited.

    The one hypothesis nobody had ever discharged is
        extends_list evs rempty \<pi>
    and it is discharged here, for a seven-token sequence that delivers timestamps OUT OF ORDER
    and leaves two interior time-points undated and two dated ones undecided.
*)

theory Payoff
  imports EndToEnd
begin

section \<open>Interval helpers\<close>

lemma rep_interval: "enat l \<le> r \<Longrightarrow> Rep_\<I> (interval l r) = (l, r)"
  unfolding interval_def using Abs_\<I>_inverse by simp

lemma left_interval [simp]: "enat l \<le> r \<Longrightarrow> left (interval l r) = l"
  by (simp add: left.rep_eq rep_interval)

lemma right_interval [simp]: "enat l \<le> r \<Longrightarrow> right (interval l r) = r"
  by (simp add: right.rep_eq rep_interval)


section \<open>One recorded timestamp retires a whole prefix of candidates\<close>

lemma finite_upper_set:
  "finite (insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>}))))"
proof -
  have "{x. i \<le> x \<and> x < rlength \<pi>} = {i ..< rlength \<pi>}" by auto
  thus ?thesis by (simp add: Option.these_def)
qed

lemma upper_le_known:
  assumes t: "r\<tau> \<pi> k = Some s" and ik: "i \<le> k"
  shows "upper \<pi> i \<le> enat s"
proof -
  have kl: "k < rlength \<pi>" using t by (simp add: r\<tau>_rlength)
  have "enat s \<in> insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>})))"
    using t ik kl by (force simp: Option.these_def)
  thus ?thesis unfolding upper_def by (rule Min_le[OF finite_upper_set])
qed

lemma fail_prefix_from_one_ts:
  assumes t0: "r\<tau> \<pi> j0 = Some c" and jj: "j \<le> j0"
      and rI: "right I = enat b" and li: "s \<le> lower \<pi> i" and gt: "c + b < s"
  shows "all_gaps \<pi> i j (\<lambda>d. \<not> mem d I)"
proof -
  have "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
        lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> \<not> mem (t - t') I"
proof (intro allI impI)
  fix t t'
  assume a: "lower \<pi> i \<le> t" and "enat t \<le> upper \<pi> i"
    and "lower \<pi> j \<le> t'" and d: "enat t' \<le> upper \<pi> j"
  have "upper \<pi> j \<le> enat c" by (rule upper_le_known[OF t0 jj])
  hence tc: "t' \<le> c" using d by (metis enat_ord_simps(1) order_trans)
  have ts: "s \<le> t" using a li by simp
  have "b < t - t'" using tc ts gt by simp
  hence "\<not> t - t' \<le> right I" unfolding rI by simp
  thus "\<not> mem (t - t') I" by blast
qed
  thus ?thesis unfolding all_gaps_def by blast
qed


section \<open>A concrete trace, and the three ways a legal token extends one\<close>

text \<open>The vehicle: a list of time-point slots plus a completed set, lifted through the
  \<^type>\<open>rtrace\<close> typedef under its own invariant.\<close>

definition ok_otrace :: "('a set \<times> nat option) list \<Rightarrow> nat set \<Rightarrow> bool" where
  "ok_otrace xs D \<longleftrightarrow> sorted (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) xs)) \<and>
                       (\<forall>i\<in>D. i < length xs \<and> snd (xs ! i) \<noteq> None)"

lift_definition otrace :: "('a set \<times> nat option) list \<Rightarrow> nat set \<Rightarrow> 'a rtrace" is
  "\<lambda>xs D. if ok_otrace xs D then (xs, D) else ([], {})"
  by (auto simp: ok_otrace_def)

lemma dset_otrace [simp]: "ok_otrace xs D \<Longrightarrow> dset (otrace xs D) = D"
  by transfer simp

lemma rlength_otrace [simp]: "ok_otrace xs D \<Longrightarrow> rlength (otrace xs D) = length xs"
  by transfer simp

lemma r\<tau>_otrace [simp]:
  "ok_otrace xs D \<Longrightarrow> r\<tau> (otrace xs D) i = (if i < length xs then snd (xs ! i) else None)"
  by transfer simp

lemma r\<Gamma>_otrace [simp]:
  "ok_otrace xs D \<Longrightarrow> r\<Gamma> (otrace xs D) i = (if i < length xs then fst (xs ! i) else {})"
  by transfer simp

lemma rlength_rempty [simp]: "rlength rempty = 0"
  by transfer simp

text \<open>Six slots is all this demo needs, and the accessor obligations of \<^const>\<open>extends\<close>
  are universally quantified, so one decomposition lemma serves every step.\<close>

lemma ball6: "(\<forall>j<(6::nat). P j) = (P 0 \<and> P 1 \<and> P 2 \<and> P 3 \<and> P 4 \<and> P 5)"
proof
  assume "\<forall>j<(6::nat). P j" thus "P 0 \<and> P 1 \<and> P 2 \<and> P 3 \<and> P 4 \<and> P 5" by simp
next
  assume a: "P 0 \<and> P 1 \<and> P 2 \<and> P 3 \<and> P 4 \<and> P 5"
  show "\<forall>j<(6::nat). P j"
  proof (intro allI impI)
    fix j :: nat assume "j < 6"
    then consider "j = 0" | "j = 1" | "j = 2" | "j = 3" | "j = 4" | "j = 5" by linarith
    thus "P j" using a by cases simp_all
  qed
qed

text \<open>The first timestamp is the one that puts time-points on the wire at all:
  \<^const>\<open>extends\<close> only demands \<open>rlength \<pi> \<le> rlength \<pi>'\<close>, so a single
  token may reveal a whole block of slots.\<close>

lemma extends_pTS_grow:
  assumes ok': "ok_otrace ys {}"
      and ly: "length ys = n"
      and i: "i < n"
      and tau: "\<forall>j < n. snd (ys ! j) = (if j = i then Some t else None)"
      and gam: "\<forall>j < n. fst (ys ! j) = {}"
  shows "extends (pTS i t) rempty (otrace ys {})"
proof -
  have v: "valid (pTS i t) rempty" by simp
  have l: "rlength rempty \<le> rlength (otrace ys {})" by simp
  have d: "dset (otrace ys {}) = dset rempty" using ok' by simp
  have g: "\<forall>j. r\<Gamma> (otrace ys {}) j = r\<Gamma> rempty j"
  proof (intro allI)
    fix j show "r\<Gamma> (otrace ys {}) j = r\<Gamma> rempty j"
    proof (cases "j < n")
      case True thus ?thesis using ok' gam ly by simp
    next
      case False thus ?thesis using ok' ly by simp
    qed
  qed
  have s: "\<forall>j. r\<tau> (otrace ys {}) j = (if j = i then Some t else r\<tau> rempty j)"
  proof (intro allI)
    fix j show "r\<tau> (otrace ys {}) j = (if j = i then Some t else r\<tau> rempty j)"
    proof (cases "j < n")
      case True thus ?thesis using ok' tau ly by simp
    next
      case False
      hence "j \<noteq> i" using i by auto
      thus ?thesis using ok' ly False by simp
    qed
  qed
  from v l d g s show ?thesis unfolding extends_def by simp
qed

lemma extends_pTS_otrace:
  assumes ok: "ok_otrace xs D" and ok': "ok_otrace ys D"
      and lx: "length xs = n" and ly: "length ys = n"
      and i: "i < n" and none: "snd (xs ! i) = None" and nd: "i \<notin> D"
      and gam: "\<forall>j < n. fst (ys ! j) = fst (xs ! j)"
      and tau: "\<forall>j < n. snd (ys ! j) = (if j = i then Some t else snd (xs ! j))"
  shows "extends (pTS i t) (otrace xs D) (otrace ys D)"
proof -
  have v: "valid (pTS i t) (otrace xs D)" using ok lx i none nd by simp
  have l: "rlength (otrace xs D) \<le> rlength (otrace ys D)" using ok ok' lx ly by simp
  have d: "dset (otrace ys D) = dset (otrace xs D)" using ok ok' by simp
  have g: "\<forall>j. r\<Gamma> (otrace ys D) j = r\<Gamma> (otrace xs D) j"
  proof (intro allI)
    fix j show "r\<Gamma> (otrace ys D) j = r\<Gamma> (otrace xs D) j"
    proof (cases "j < n")
      case True thus ?thesis using ok ok' gam lx ly by simp
    next
      case False thus ?thesis using ok ok' lx ly by simp
    qed
  qed
  have s: "\<forall>j. r\<tau> (otrace ys D) j = (if j = i then Some t else r\<tau> (otrace xs D) j)"
  proof (intro allI)
    fix j show "r\<tau> (otrace ys D) j = (if j = i then Some t else r\<tau> (otrace xs D) j)"
    proof (cases "j < n")
      case True thus ?thesis using ok ok' tau lx ly by simp
    next
      case False
      hence "j \<noteq> i" using i by auto
      thus ?thesis using ok ok' lx ly False by simp
    qed
  qed
  from v l d g s show ?thesis unfolding extends_def by simp
qed

lemma extends_pVal_otrace:
  assumes ok: "ok_otrace xs D" and ok': "ok_otrace ys D"
      and lx: "length xs = n" and ly: "length ys = n"
      and i: "i < n" and fresh: "(pr, w) \<notin> fst (xs ! i)" and nd: "i \<notin> D"
      and gam: "\<forall>j < n. fst (ys ! j) =
                  (if j = i then insert (pr, w) (fst (xs ! j)) else fst (xs ! j))"
      and tau: "\<forall>j < n. snd (ys ! j) = snd (xs ! j)"
  shows "extends (pVal pr i w) (otrace xs D) (otrace ys D)"
proof -
  have v: "valid (pVal pr i w) (otrace xs D)" using ok lx i fresh nd by simp
  have l: "rlength (otrace xs D) \<le> rlength (otrace ys D)" using ok ok' lx ly by simp
  have d: "dset (otrace ys D) = dset (otrace xs D)" using ok ok' by simp
  have s: "\<forall>j. r\<tau> (otrace ys D) j = r\<tau> (otrace xs D) j"
  proof (intro allI)
    fix j show "r\<tau> (otrace ys D) j = r\<tau> (otrace xs D) j"
    proof (cases "j < n")
      case True thus ?thesis using ok ok' tau lx ly by simp
    next
      case False thus ?thesis using ok ok' lx ly by simp
    qed
  qed
  have g: "\<forall>j. r\<Gamma> (otrace ys D) j =
                (if j = i then insert (pr, w) (r\<Gamma> (otrace xs D) j) else r\<Gamma> (otrace xs D) j)"
  proof (intro allI)
    fix j
    show "r\<Gamma> (otrace ys D) j =
            (if j = i then insert (pr, w) (r\<Gamma> (otrace xs D) j) else r\<Gamma> (otrace xs D) j)"
    proof (cases "j < n")
      case True thus ?thesis using ok ok' gam lx ly by simp
    next
      case False
      hence "j \<noteq> i" using i by auto
      thus ?thesis using ok ok' lx ly False by simp
    qed
  qed
  from v l d g s show ?thesis unfolding extends_def by simp
qed

lemma extends_pStl_otrace:
  assumes ok: "ok_otrace xs D" and ok': "ok_otrace xs D'"
      and dd: "D' = insert c D"
      and fresh: "c \<notin> D"
      and dated: "c < length xs \<and> snd (xs ! c) \<noteq> None"
  shows "extends (pStl c) (otrace xs D) (otrace xs D')"
proof -
  have v: "valid (pStl c) (otrace xs D)" using ok fresh dated by simp
  have l: "rlength (otrace xs D) \<le> rlength (otrace xs D')" using ok ok' by simp
  have d: "dset (otrace xs D') = insert c (dset (otrace xs D))"
    using ok ok' dd by simp
  have g: "\<forall>j. r\<Gamma> (otrace xs D') j = r\<Gamma> (otrace xs D) j" using ok ok' by simp
  have s: "\<forall>j. r\<tau> (otrace xs D') j = r\<tau> (otrace xs D) j" using ok ok' by simp
  from v l d g s show ?thesis unfolding extends_def by simp
qed


section \<open>The event sequence, and the trace it builds\<close>

type_synonym eslot = "(Formula.name \<times> event_data list) set \<times> nat option"

text \<open>Six time-points.  Time-points \<open>1\<close> and \<open>2\<close> never get a timestamp at all.
  \<open>0\<close> and \<open>3\<close> get one but are never claimed.  Only \<open>4\<close> and \<open>5\<close>
  are claimed complete, and the single fact \<open>(p, [EInt 7])\<close> sits at \<open>4\<close>,
  carrying a genuine data value that the verdict tuples below must reproduce.\<close>

definition B1 :: "eslot list" where
  "B1 = [({}, Some 0), ({}, None), ({}, None), ({}, None), ({}, None), ({}, None)]"

definition B2 :: "eslot list" where
  "B2 = [({}, Some 0), ({}, None), ({}, None), ({}, None), ({}, None), ({}, Some 31)]"

definition B3 :: "eslot list" where
  "B3 = [({}, Some 0), ({}, None), ({}, None), ({}, Some 20), ({}, None), ({}, Some 31)]"

definition B4 :: "eslot list" where
  "B4 = [({}, Some 0), ({}, None), ({}, None), ({}, Some 20), ({}, Some 30), ({}, Some 31)]"

definition B5 :: "Formula.name \<Rightarrow> eslot list" where
  "B5 p = [({}, Some 0), ({}, None), ({}, None), ({}, Some 20),
           ({(p, [EInt 7])}, Some 30), ({}, Some 31)]"

definition wtr :: "Formula.name \<Rightarrow> (Formula.name \<times> event_data list) rtrace" where
  "wtr p = otrace (B5 p) {4, 5}"

text \<open>The token sequence.  The timestamp of time-point \<open>5\<close> arrives BEFORE those of
  \<open>3\<close> and \<open>4\<close>, so this is not a prefix stream.\<close>

definition evsW :: "Formula.name \<Rightarrow> event_data pinput list" where
  "evsW p = [pTS 0 0, pTS 5 31, pTS 3 20, pTS 4 30, pVal p 4 [EInt 7], pStl 4, pStl 5]"

lemma ok_B1 [simp]: "ok_otrace B1 {}" by (simp add: ok_otrace_def B1_def)
lemma ok_B2 [simp]: "ok_otrace B2 {}" by (simp add: ok_otrace_def B2_def)
lemma ok_B3 [simp]: "ok_otrace B3 {}" by (simp add: ok_otrace_def B3_def)
lemma ok_B4 [simp]: "ok_otrace B4 {}" by (simp add: ok_otrace_def B4_def)
lemma ok_B5 [simp]: "ok_otrace (B5 p) {}" by (simp add: ok_otrace_def B5_def)
lemma ok_B5c [simp]: "ok_otrace (B5 p) {4}" by (simp add: ok_otrace_def B5_def)
lemma ok_B5d [simp]: "ok_otrace (B5 p) {4, 5}" by (simp add: ok_otrace_def B5_def)


subsection \<open>Step by step\<close>

lemma ext1: "extends (pTS 0 0) rempty (otrace B1 {})"
  by (rule extends_pTS_grow[where n = 6]) (simp_all add: ball6 B1_def ok_otrace_def)

lemma ext2: "extends (pTS 5 31) (otrace B1 {}) (otrace B2 {})"
  by (rule extends_pTS_otrace[where n = 6]) (simp_all add: ball6 B1_def B2_def ok_otrace_def)

lemma ext3: "extends (pTS 3 20) (otrace B2 {}) (otrace B3 {})"
  by (rule extends_pTS_otrace[where n = 6]) (simp_all add: ball6 B2_def B3_def ok_otrace_def)

lemma ext4: "extends (pTS 4 30) (otrace B3 {}) (otrace B4 {})"
  by (rule extends_pTS_otrace[where n = 6]) (simp_all add: ball6 B3_def B4_def ok_otrace_def)

lemma ext5: "extends (pVal p 4 [EInt 7]) (otrace B4 {}) (otrace (B5 p) {})"
  by (rule extends_pVal_otrace[where n = 6]) (simp_all add: ball6 B4_def B5_def ok_otrace_def)

lemma ext6: "extends (pStl 4) (otrace (B5 p) {}) (otrace (B5 p) {4})"
  by (rule extends_pStl_otrace) (simp_all add: B5_def ok_otrace_def)

lemma ext7: "extends (pStl 5) (otrace (B5 p) {4}) (wtr p)"
  unfolding wtr_def
  by (rule extends_pStl_otrace) (simp_all add: B5_def ok_otrace_def insert_commute)


subsection \<open>THE HYPOTHESIS NOBODY HAD DISCHARGED\<close>

lemma extends_list_NilI: "extends_list [] \<pi> \<pi>" by simp

lemma extends_list_ConsI:
  "extends ev \<pi> \<pi>' \<Longrightarrow> extends_list evs \<pi>' \<pi>'' \<Longrightarrow>
   extends_list (ev # evs) \<pi> \<pi>''"
  by auto

theorem reachable: "extends_list (evsW p) rempty (wtr p)"
proof -
  have c7: "extends_list [pStl 5] (otrace (B5 p) {4}) (wtr p)"
    by (rule extends_list_ConsI[OF ext7 extends_list_NilI])
  have c6: "extends_list [pStl 4, pStl 5] (otrace (B5 p) {}) (wtr p)"
    by (rule extends_list_ConsI[OF ext6 c7])
  have c5: "extends_list [pVal p 4 [EInt 7], pStl 4, pStl 5] (otrace B4 {}) (wtr p)"
    by (rule extends_list_ConsI[OF ext5 c6])
  have c4: "extends_list [pTS 4 30, pVal p 4 [EInt 7], pStl 4, pStl 5] (otrace B3 {}) (wtr p)"
    by (rule extends_list_ConsI[OF ext4 c5])
  have c3: "extends_list [pTS 3 20, pTS 4 30, pVal p 4 [EInt 7], pStl 4, pStl 5]
              (otrace B2 {}) (wtr p)"
    by (rule extends_list_ConsI[OF ext3 c4])
  have c2: "extends_list [pTS 5 31, pTS 3 20, pTS 4 30, pVal p 4 [EInt 7], pStl 4, pStl 5]
              (otrace B1 {}) (wtr p)"
    by (rule extends_list_ConsI[OF ext2 c3])
  show ?thesis unfolding evsW_def by (rule extends_list_ConsI[OF ext1 c2])
qed

section \<open>The trace really is gapped\<close>

lemma wtr_dset [simp]: "dset (wtr p) = {4, 5}" by (simp add: wtr_def)

lemma wtr_rlength [simp]: "rlength (wtr p) = 6" by (simp add: wtr_def B5_def ok_otrace_def)

lemma wtr_tau:
  "r\<tau> (wtr p) 0 = Some 0" "r\<tau> (wtr p) 1 = None" "r\<tau> (wtr p) 2 = None"
  "r\<tau> (wtr p) 3 = Some 20" "r\<tau> (wtr p) 4 = Some 30" "r\<tau> (wtr p) 5 = Some 31"
  by (simp_all add: wtr_def B5_def ok_otrace_def)

theorem witness_trace_is_gapped:
  "r\<tau> (wtr p) 1 = None \<and> r\<tau> (wtr p) 2 = None \<and> 1 < rlength (wtr p) \<and> 2 < rlength (wtr p)
   \<and> r\<tau> (wtr p) 0 = Some 0 \<and> (0::nat) \<notin> dset (wtr p)
   \<and> r\<tau> (wtr p) 3 = Some 20 \<and> (3::nat) \<notin> dset (wtr p)
   \<and> dset (wtr p) = {4, 5}"
  using wtr_tau by simp

text \<open>Undatedness FORCES undecidedness, so the first half above is not a choice; the second
  half, a DATED but UNDECIDED time-point, is the one that is genuinely a choice of the input.\<close>

theorem undated_forces_undecided: "r\<tau> \<pi> i = None \<Longrightarrow> i \<notin> dset \<pi>"
  using dset_complete_has_ts by blast


section \<open>The bounds, and the one-timestamp cut\<close>

lemma wtr_lower4: "lower (wtr p) 4 = 30" by (rule lower_eq_known[OF wtr_tau(5)])
lemma wtr_upper4: "upper (wtr p) 4 = enat 30" by (rule upper_eq_known[OF wtr_tau(5)])
lemma wtr_lower5: "lower (wtr p) 5 = 31" by (rule lower_eq_known[OF wtr_tau(6)])
lemma wtr_upper5: "upper (wtr p) 5 = enat 31" by (rule upper_eq_known[OF wtr_tau(6)])

abbreviation JW :: \<I> where "JW \<equiv> interval 0 (enat 5)"

lemma wtr_prefix_dead4:
  assumes j: "j \<le> 3" shows "all_gaps (wtr p) 4 j (\<lambda>d. \<not> mem d JW)"
proof -
  have r: "right JW = enat 5" by simp
  have l: "(30 :: nat) \<le> lower (wtr p) 4" unfolding wtr_lower4 by simp
  show ?thesis by (rule fail_prefix_from_one_ts[OF wtr_tau(4) j r l]) simp
qed

lemma wtr_prefix_dead5:
  assumes j: "j \<le> 3" shows "all_gaps (wtr p) 5 j (\<lambda>d. \<not> mem d JW)"
proof -
  have r: "right JW = enat 5" by simp
  have l: "(31 :: nat) \<le> lower (wtr p) 5" unfolding wtr_lower5 by simp
  show ?thesis by (rule fail_prefix_from_one_ts[OF wtr_tau(4) j r l]) simp
qed

lemma wtr_live44: "\<not> all_gaps (wtr p) 4 4 (\<lambda>d. \<not> mem d JW)"
proof
  assume "all_gaps (wtr p) 4 4 (\<lambda>d. \<not> mem d JW)"
  then consider (d) "4 = (4::nat)" "\<not> mem 0 JW"
    | (b) "\<forall>t t'. lower (wtr p) 4 \<le> t \<longrightarrow> enat t \<le> upper (wtr p) 4 \<longrightarrow>
        lower (wtr p) 4 \<le> t' \<longrightarrow> enat t' \<le> upper (wtr p) 4 \<longrightarrow> \<not> mem (t - t') JW"
    unfolding all_gaps_def by blast
  thus False
  proof cases
    case d thus False by simp
  next
    case b
    from b[rule_format, of 30 30] show False unfolding wtr_lower4 wtr_upper4 by simp
  qed
qed

lemma wtr_live54: "\<not> all_gaps (wtr p) 5 4 (\<lambda>d. \<not> mem d JW)"
proof
  assume "all_gaps (wtr p) 5 4 (\<lambda>d. \<not> mem d JW)"
  then consider (d) "5 = (4::nat)" "\<not> mem 0 JW"
    | (b) "\<forall>t t'. lower (wtr p) 5 \<le> t \<longrightarrow> enat t \<le> upper (wtr p) 5 \<longrightarrow>
        lower (wtr p) 4 \<le> t' \<longrightarrow> enat t' \<le> upper (wtr p) 4 \<longrightarrow> \<not> mem (t - t') JW"
    unfolding all_gaps_def by blast
  thus False
  proof cases
    case d thus False by simp
  next
    case b
    from b[rule_format, of 31 30] show False unfolding wtr_lower5 wtr_upper5 wtr_lower4 wtr_upper4 by simp
  qed
qed

lemma wtr_live55: "\<not> all_gaps (wtr p) 5 5 (\<lambda>d. \<not> mem d JW)"
proof
  assume "all_gaps (wtr p) 5 5 (\<lambda>d. \<not> mem d JW)"
  then consider (d) "5 = (5::nat)" "\<not> mem 0 JW"
    | (b) "\<forall>t t'. lower (wtr p) 5 \<le> t \<longrightarrow> enat t \<le> upper (wtr p) 5 \<longrightarrow>
        lower (wtr p) 5 \<le> t' \<longrightarrow> enat t' \<le> upper (wtr p) 5 \<longrightarrow> \<not> mem (t - t') JW"
    unfolding all_gaps_def by blast
  thus False
  proof cases
    case d thus False by simp
  next
    case b
    from b[rule_format, of 31 31] show False unfolding wtr_lower5 wtr_upper5 by simp
  qed
qed

lemma wtr_cand4:
  assumes j: "j \<le> 4" and nf: "\<not> all_gaps (wtr p) 4 j (\<lambda>d. \<not> mem d JW)"
  shows "j = 4"
proof (rule ccontr)
  assume "j \<noteq> 4"
  hence "j \<le> 3" using j by simp
  hence "all_gaps (wtr p) 4 j (\<lambda>d. \<not> mem d JW)" by (rule wtr_prefix_dead4)
  thus False using nf by simp
qed

lemma wtr_cand5:
  assumes j: "j \<le> 5" and nf: "\<not> all_gaps (wtr p) 5 j (\<lambda>d. \<not> mem d JW)"
  shows "j = 4 \<or> j = 5"
proof (rule ccontr)
  assume "\<not> (j = 4 \<or> j = 5)"
  hence "j \<le> 3" using j by simp
  hence "all_gaps (wtr p) 5 j (\<lambda>d. \<not> mem d JW)" by (rule wtr_prefix_dead5)
  thus False using nf by simp
qed

lemma wtr_test54: "all_gaps (wtr p) 5 4 (\<lambda>d. mem d JW)"
  unfolding all_gaps_def wtr_lower5 wtr_upper5 wtr_lower4 wtr_upper4 by auto

lemma wtr_test44: "all_gaps (wtr p) 4 4 (\<lambda>d. mem d JW)"
  unfolding all_gaps_def wtr_lower4 wtr_upper4 by auto


subsection \<open>A second interval, with the degenerate witness designed out\<close>

text \<open>\<open>JW1\<close> keeps the right bound of \<open>JW\<close> but raises the left bound to
  \<open>1\<close>.  Any witness \<open>j = i\<close> must pass \<open>mem (t - t) JW1 = mem 0 JW1\<close>,
  which FAILS for every trace and every time-point, so the interval itself rules the
  degenerate self-witness out.  The prefix cut only ever used \<open>right JW\<close>, so its
  \<open>JW1\<close> twins are verbatim ports.\<close>

abbreviation JW1 :: \<I> where "JW1 \<equiv> interval 1 (enat 5)"

lemma wtr_prefix_dead5_JW1:
  assumes j: "j \<le> 3" shows "all_gaps (wtr p) 5 j (\<lambda>d. \<not> mem d JW1)"
proof -
  have r: "right JW1 = enat 5" by simp
  have l: "(31 :: nat) \<le> lower (wtr p) 5" unfolding wtr_lower5 by simp
  show ?thesis by (rule fail_prefix_from_one_ts[OF wtr_tau(4) j r l]) simp
qed

lemma wtr_cand5_JW1:
  assumes j: "j \<le> 5" and nf: "\<not> all_gaps (wtr p) 5 j (\<lambda>d. \<not> mem d JW1)"
  shows "j = 4 \<or> j = 5"
proof (rule ccontr)
  assume "\<not> (j = 4 \<or> j = 5)"
  hence "j \<le> 3" using j by simp
  hence "all_gaps (wtr p) 5 j (\<lambda>d. \<not> mem d JW1)" by (rule wtr_prefix_dead5_JW1)
  thus False using nf by simp
qed

lemma wtr_test54_JW1: "all_gaps (wtr p) 5 4 (\<lambda>d. mem d JW1)"
  unfolding all_gaps_def wtr_lower5 wtr_upper5 wtr_lower4 wtr_upper4 by auto

lemma wtr_no_test44_JW1: "\<not> all_gaps (wtr p) 4 4 (\<lambda>d. mem d JW1)"
proof
  assume "all_gaps (wtr p) 4 4 (\<lambda>d. mem d JW1)"
  then consider (d) "4 = (4::nat)" "mem 0 JW1"
    | (b) "\<forall>t t'. lower (wtr p) 4 \<le> t \<longrightarrow> enat t \<le> upper (wtr p) 4 \<longrightarrow>
        lower (wtr p) 4 \<le> t' \<longrightarrow> enat t' \<le> upper (wtr p) 4 \<longrightarrow> mem (t - t') JW1"
    unfolding all_gaps_def by blast
  thus False
  proof cases
    case d thus False by simp
  next
    case b
    from b[rule_format, of 30 30] show False unfolding wtr_lower4 wtr_upper4 by simp
  qed
qed

lemma wtr_no_test55_JW1: "\<not> all_gaps (wtr p) 5 5 (\<lambda>d. mem d JW1)"
proof
  assume "all_gaps (wtr p) 5 5 (\<lambda>d. mem d JW1)"
  then consider (d) "5 = (5::nat)" "mem 0 JW1"
    | (b) "\<forall>t t'. lower (wtr p) 5 \<le> t \<longrightarrow> enat t \<le> upper (wtr p) 5 \<longrightarrow>
        lower (wtr p) 5 \<le> t' \<longrightarrow> enat t' \<le> upper (wtr p) 5 \<longrightarrow> mem (t - t') JW1"
    unfolding all_gaps_def by blast
  thus False
  proof cases
    case d thus False by simp
  next
    case b
    from b[rule_format, of 31 31] show False unfolding wtr_lower5 wtr_upper5 by simp
  qed
qed


section \<open>The temporal child, and its completed set\<close>

abbreviation SQ :: "Formula.name \<Rightarrow> tra" where
  "SQ q \<equiv> Since (Pred q [Formula.Var 0]) JW (Pred q [Formula.Var 0])"

lemma wtr_Since_complete4: "4 \<in> compl_set (wtr p) (SQ q)"
proof -
  have "j \<in> dset (wtr p) \<and> (\<forall>k \<in> {j <.. 4}. k \<in> dset (wtr p))"
    if j: "j \<le> 4" and nf: "\<not> all_gaps (wtr p) 4 j (\<lambda>d. \<not> mem d JW)" for j
    using wtr_cand4[OF j nf] by auto
  thus ?thesis by auto
qed

lemma wtr_Since_complete5: "5 \<in> compl_set (wtr p) (SQ q)"
proof -
  have "j \<in> dset (wtr p) \<and> (\<forall>k \<in> {j <.. 5}. k \<in> dset (wtr p))"
    if j: "j \<le> 5" and nf: "\<not> all_gaps (wtr p) 5 j (\<lambda>d. \<not> mem d JW)" for j
    using wtr_cand5[OF j nf] by auto
  thus ?thesis by auto
qed

text \<open>Sparse: \<open>4\<close> and \<open>5\<close> are decided by a temporal formula while the DATED
  time-point \<open>3\<close> below them is not decided at all.\<close>

theorem temporal_completion_is_sparse:
  "4 \<in> compl_set (wtr p) (SQ q) \<and> 5 \<in> compl_set (wtr p) (SQ q)
   \<and> (\<forall>i<4. i \<notin> compl_set (wtr p) (SQ q))
   \<and> r\<tau> (wtr p) 3 = Some 20"
proof (intro conjI)
  show "4 \<in> compl_set (wtr p) (SQ q)" by (rule wtr_Since_complete4)
  show "5 \<in> compl_set (wtr p) (SQ q)" by (rule wtr_Since_complete5)
  show "\<forall>i<4. i \<notin> compl_set (wtr p) (SQ q)"
    using compl_set_subset_dset[of "wtr p" "SQ q"] by auto
  show "r\<tau> (wtr p) 3 = Some 20" by (rule wtr_tau(4))
qed


section \<open>The facts on the trace\<close>

lemma wtr_gamma_sub: "r\<Gamma> (wtr p) k \<subseteq> {(p, [EInt 7])}"
proof (cases "k < 6")
  case True
  then consider "k = 0" | "k = 1" | "k = 2" | "k = 3" | "k = 4" | "k = 5" by linarith
  thus ?thesis by cases (simp_all add: wtr_def B5_def ok_otrace_def)
next
  case False thus ?thesis by (simp add: wtr_def B5_def ok_otrace_def)
qed

lemma wtr_gamma: "r\<Gamma> (wtr p) i = (if i = 4 then {(p, [EInt 7])} else {})"
proof (cases "i < 6")
  case True
  then consider "i = 0" | "i = 1" | "i = 2" | "i = 3" | "i = 4" | "i = 5" by linarith
  thus ?thesis by cases (simp_all add: wtr_def B5_def ok_otrace_def)
next
  case False thus ?thesis by (simp add: wtr_def B5_def ok_otrace_def)
qed

lemma wtr_no_q:
  assumes pq: "q \<noteq> p" shows "\<not> ooomon (wtr p) v k (Pred q [Formula.Var 0])"
proof
  assume "ooomon (wtr p) v k (Pred q [Formula.Var 0])"
  hence "(q, [v ! 0]) \<in> r\<Gamma> (wtr p) k" by simp
  hence "(q, [v ! 0]) \<in> {(p, [EInt 7])}" using wtr_gamma_sub by blast
  thus False using pq by simp
qed

lemma ooomon_Since_witness: "ooomon \<pi> v i (Since \<alpha> I \<beta>) \<Longrightarrow> \<exists>j. ooomon \<pi> v j \<beta>"
  by auto

lemma wtr_no_q_Since:
  assumes pq: "q \<noteq> p" shows "\<not> ooomon (wtr p) v i (SQ q)"
  using ooomon_Since_witness wtr_no_q[OF pq] by blast

text \<open>The demo predicate now carries an argument, so satisfaction at \<open>4\<close> FORCES the
  valuation: the payload of the one recorded fact is the only value the variable can take.\<close>

lemma wtr_p4: "ooomon (wtr p) v 4 (Pred p [Formula.Var 0]) \<longleftrightarrow> v ! 0 = EInt 7"
  by (simp add: wtr_gamma)

lemma wtr_p4I: "v ! 0 = EInt 7 \<Longrightarrow> ooomon (wtr p) v 4 (Pred p [Formula.Var 0])"
  by (simp add: wtr_gamma)

lemma wtr_not_p5: "\<not> ooomon (wtr p) v 5 (Pred p [Formula.Var 0])"
  by (simp add: wtr_gamma)

lemma wtr_pred_p_forces:
  assumes "ooomon (wtr p) v k (Pred p [Formula.Var 0])"
  shows "k = 4 \<and> v ! 0 = EInt 7"
  using assms by (simp add: wtr_gamma split: if_splits)


section \<open>The payoff formulas\<close>

abbreviation phiA :: "Formula.name \<Rightarrow> Formula.name \<Rightarrow> tra" where
  "phiA p q \<equiv> AntiJoin (Pred p [Formula.Var 0]) (SQ q)"

abbreviation phiC :: "Formula.name \<Rightarrow> Formula.name \<Rightarrow> tra" where
  "phiC p q \<equiv> NegSince (SQ q) JW1 (Pred p [Formula.Var 0])"

text \<open>Both formulas are OPEN: they share the one free variable \<open>0\<close>, so every verdict
  below carries a genuine data value and the valuation-agreement hypothesis of the trace-level
  soundness capstone does real work.  The free-variable side conditions of \<^const>\<open>wf_tra\<close>
  hold on the nose: \<^const>\<open>AntiJoin\<close> needs the right child's variables inside the left
  child's, the \<^const>\<open>Since\<close> inside \<open>SQ\<close> and the \<^const>\<open>NegSince\<close> need
  the left child's inside the right child's, and all four sets are \<open>{0}\<close>.

  \<open>phiC\<close> takes the OUTER interval \<open>JW1\<close>: the left bound \<open>1\<close> is what
  makes the before/after contrast at the end of this file clean, killing the degenerate
  \<open>j = i\<close> witness of the pre-campaign semantics for the whole formula class rather than
  merely on this trace.  The INNER interval of \<open>SQ\<close> stays \<open>JW\<close>.\<close>

lemma fv_demo [simp]:
  "fv_tra (Pred r [Formula.Var 0]) = [0]"
  "fv_tra (SQ q) = [0]"
  "fv_tra (phiA p q) = [0]"
  "fv_tra (phiC p q) = [0]"
  by (simp_all add: fv_tra_def sane_remdups_def sane_union_def
                    List.union_def List.insert_def)

text \<open>\<open>fv_tra_simps\<close> (Base) rewrites \<^const>\<open>fv_tra\<close> into the
  \<open>sane_union\<close>/\<open>sane_remdups\<close>/\<open>fv_trm_list\<close> vocabulary before the
  equations above can fire, so the three units of that vocabulary must compute too.\<close>

lemma fv_demo_units [simp]:
  "fv_trm_list (Formula.Var 0) = [0]"
  "sane_remdups [0 :: nat] = [0]"
  "sane_union [0 :: nat] [0] = [0]"
  by (simp_all add: fv_trm_list_def sane_remdups_def sane_union_def
                    List.union_def List.insert_def)

theorem wf_phiA: "wf_tra (phiA p q)" by (auto simp: trm.is_Var_def)
theorem wf_phiC: "wf_tra (phiC p q)" by (auto simp: trm.is_Var_def)


section \<open>The completion gates, discharged on the reachable trace\<close>

text \<open>\<^const>\<open>ooomon\<close>'s \<^const>\<open>AntiJoin\<close> clause carries
  \<open>i \<in> compl_set \<pi> \<beta>\<close> as a CONJUNCT, so there is no way to satisfy it
  degenerately.  Before the window campaign this conjunct was unsatisfiable for every trace
  whenever \<open>\<beta>\<close> was temporal.\<close>

theorem gate_phiA_4: "4 \<in> compl_set (wtr p) (phiA p q)"
  using wtr_Since_complete4 by simp

lemma compl_set_NegSince_I:
  assumes "i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta>"
      and "\<And>j. j \<le> i \<Longrightarrow> \<not> all_gaps \<pi> i j (\<lambda>d. \<not> mem d I) \<Longrightarrow>
             j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>)"
  shows "i \<in> compl_set \<pi> (NegSince \<alpha> I \<beta>)"
  using assms by simp

theorem gate_phiC_5: "5 \<in> compl_set (wtr p) (phiC p q)"
proof (rule compl_set_NegSince_I)
  show "5 \<in> compl_set (wtr p) (SQ q) \<union> compl_set (wtr p) (Pred p [Formula.Var 0])" by simp
next
  fix j assume j: "j \<le> 5" and nf: "\<not> all_gaps (wtr p) 5 j (\<lambda>d. \<not> mem d JW1)"
  have jj: "j = 4 \<or> j = 5" by (rule wtr_cand5_JW1[OF j nf])
  have a: "j \<in> compl_set (wtr p) (Pred p [Formula.Var 0])" using jj by simp
  have b: "\<forall>k \<in> {j <.. 5}. k \<in> compl_set (wtr p) (SQ q)"
  proof
    fix k assume "k \<in> {j <.. 5}"
    hence "k = 5" using jj by auto
    thus "k \<in> compl_set (wtr p) (SQ q)" using wtr_Since_complete5 by simp
  qed
  show "j \<in> compl_set (wtr p) (Pred p [Formula.Var 0])
        \<and> (\<forall>k \<in> {j <.. 5}. k \<in> compl_set (wtr p) (SQ q))"
    using a b by blast
qed


section \<open>The verdicts on the reachable trace\<close>

lemma ooomon_AntiJoin_I:
  "ooomon \<pi> v i \<alpha> \<Longrightarrow> \<not> ooomon \<pi> v i \<beta> \<Longrightarrow> i \<in> compl_set \<pi> \<beta>
   \<Longrightarrow> ooomon \<pi> v i (AntiJoin \<alpha> \<beta>)"
  by simp

theorem ooomon_phiA_4:
  assumes pq: "q \<noteq> p" and d: "v ! 0 = EInt 7"
  shows "ooomon (wtr p) v 4 (phiA p q)"
proof -
  have m: "ooomon (wtr p) v 4 (Pred p [Formula.Var 0])" using d by (simp add: wtr_gamma)
  show ?thesis by (rule ooomon_AntiJoin_I[OF m wtr_no_q_Since[OF pq] wtr_Since_complete4])
qed

theorem ooomon_phiC_5:
  assumes pq: "q \<noteq> p" and d: "v ! 0 = EInt 7"
  shows "ooomon (wtr p) v 5 (phiC p q)"
proof -
  have w: "\<forall>k \<in> {4 <.. 5}. k \<in> compl_set (wtr p) (SQ q) \<and> \<not> ooomon (wtr p) v k (SQ q)"
  proof
    fix k :: nat assume "k \<in> {4 <.. 5}"
    hence k: "k = 5" by auto
    show "k \<in> compl_set (wtr p) (SQ q) \<and> \<not> ooomon (wtr p) v k (SQ q)"
      unfolding k by (rule conjI[OF wtr_Since_complete5 wtr_no_q_Since[OF pq]])
  qed
  have m4: "ooomon (wtr p) v 4 (Pred p [Formula.Var 0])" using d by (simp add: wtr_gamma)
  have "(4 :: nat) \<le> 5" by simp
  thus ?thesis using wtr_test54_JW1 m4 w by (subst ooomon.simps) blast
qed

text \<open>\<^bold>\<open>The verdict at 5 is NOT degenerate.\<close>  The only witness the semantics can
  use is \<open>j = 4\<close>, whose window \<open>{4 <.. 5} = {5}\<close> is non-empty, so the verdict
  genuinely passes through the per-window-point completion gate.  The timestamp difference of the
  witness is \<open>31 - 30 = 1\<close>, inside \<open>JW1\<close>; a degenerate \<open>j = i\<close> witness
  would need \<open>mem 0 JW1\<close>, which the left bound \<open>1\<close> refutes outright
  (\<open>wtr_no_test55_JW1\<close>).\<close>

theorem negsince_witness_must_be_4:
  assumes j: "j \<le> 5" and it: "all_gaps (wtr p) 5 j (\<lambda>d. mem d JW1)"
      and mb: "ooomon (wtr p) v j (Pred p [Formula.Var 0])"
  shows "j = 4"
proof -
  have "\<not> all_gaps (wtr p) 5 j (\<lambda>d. \<not> mem d JW1)" using it all_gaps_neg_False by blast
  hence "j = 4 \<or> j = 5" by (rule wtr_cand5_JW1[OF j])
  moreover have "j \<noteq> 5" using mb wtr_not_p5 by blast
  ultimately show ?thesis by blast
qed

theorem negsince_window_is_nonempty: "{4 <.. 5} = {5 :: nat}" by auto

lemma verdict_of_ooomon:
  assumes m: "ooomon \<pi> v i \<phi>"
  shows "(map (nth v) (fv_tra \<phi>), i) \<in> oooverdicts \<pi> \<phi>"
  unfolding oooverdicts_def using m by blast

theorem oooverdicts_phiA_4:
  assumes pq: "q \<noteq> p" shows "([EInt 7], 4) \<in> oooverdicts (wtr p) (phiA p q)"
proof -
  let ?v = "[EInt 7]"
  have m: "ooomon (wtr p) ?v 4 (phiA p q)" by (rule ooomon_phiA_4[OF pq]) simp
  have "(map (nth ?v) (fv_tra (phiA p q)), 4) \<in> oooverdicts (wtr p) (phiA p q)"
    by (rule verdict_of_ooomon[OF m])
  thus ?thesis by simp
qed

theorem oooverdicts_phiC_5:
  assumes pq: "q \<noteq> p" shows "([EInt 7], 5) \<in> oooverdicts (wtr p) (phiC p q)"
proof -
  let ?v = "[EInt 7]"
  have m: "ooomon (wtr p) ?v 5 (phiC p q)" by (rule ooomon_phiC_5[OF pq]) simp
  have "(map (nth ?v) (fv_tra (phiC p q)), 5) \<in> oooverdicts (wtr p) (phiC p q)"
    by (rule verdict_of_ooomon[OF m])
  thus ?thesis by simp
qed


section \<open>END TO END: what the monitor built by \<^const>\<open>build\<close> emits\<close>

text \<open>Every hypothesis of \<open>monitor_correct_build\<close> is discharged: the formula is well
  formed, the token sequence is a LEGAL extension of \<^const>\<open>rempty\<close>
  (\<open>reachable\<close>), and the run is the unique value of \<^const>\<open>steps\<close>.  The output is
  CHARACTERISED, not computed: nothing here evaluates the operator network.\<close>

theorem monitor_emits_antijoin_verdict:
  assumes pq: "q \<noteq> p"
      and run: "steps (build (phiA p q)) (evsW p) = (out, M')"
  shows "oVal 4 [EInt 7] \<in> set out"
proof -
  have eq: "{(v, i). oVal i v \<in> set out} = oooverdicts (wtr p) (phiA p q)"
    by (rule monitor_correct_build[OF wf_phiA reachable run])
  have "([EInt 7], 4) \<in> {(v, i). oVal i v \<in> set out}"
    unfolding eq by (rule oooverdicts_phiA_4[OF pq])
  thus ?thesis by simp
qed

theorem monitor_emits_negsince_verdict:
  assumes pq: "q \<noteq> p"
      and run: "steps (build (phiC p q)) (evsW p) = (out, M')"
  shows "oVal 5 [EInt 7] \<in> set out"
proof -
  have eq: "{(v, i). oVal i v \<in> set out} = oooverdicts (wtr p) (phiC p q)"
    by (rule monitor_correct_build[OF wf_phiC reachable run])
  have "([EInt 7], 5) \<in> {(v, i). oVal i v \<in> set out}"
    unfolding eq by (rule oooverdicts_phiC_5[OF pq])
  thus ?thesis by simp
qed

text \<open>The same, with the run existentially closed, so the statement stands on its own.\<close>

theorem payoff_antijoin:
  assumes pq: "q \<noteq> p"
  shows "\<exists>out M'. steps (build (phiA p q)) (evsW p) = (out, M')
                  \<and> extends_list (evsW p) rempty (wtr p)
                  \<and> {(v, i). oVal i v \<in> set out} = oooverdicts (wtr p) (phiA p q)
                  \<and> oVal 4 [EInt 7] \<in> set out"
proof -
  obtain out M' where run: "steps (build (phiA p q)) (evsW p) = (out, M')" by fastforce
  have eq: "{(v, i). oVal i v \<in> set out} = oooverdicts (wtr p) (phiA p q)"
    by (rule monitor_correct_build[OF wf_phiA reachable run])
  have o: "oVal 4 [EInt 7] \<in> set out" by (rule monitor_emits_antijoin_verdict[OF pq run])
  show ?thesis using run reachable eq o by blast
qed

theorem payoff_negsince:
  assumes pq: "q \<noteq> p"
  shows "\<exists>out M'. steps (build (phiC p q)) (evsW p) = (out, M')
                  \<and> extends_list (evsW p) rempty (wtr p)
                  \<and> {(v, i). oVal i v \<in> set out} = oooverdicts (wtr p) (phiC p q)
                  \<and> oVal 5 [EInt 7] \<in> set out"
proof -
  obtain out M' where run: "steps (build (phiC p q)) (evsW p) = (out, M')" by fastforce
  have eq: "{(v, i). oVal i v \<in> set out} = oooverdicts (wtr p) (phiC p q)"
    by (rule monitor_correct_build[OF wf_phiC reachable run])
  have o: "oVal 5 [EInt 7] \<in> set out" by (rule monitor_emits_negsince_verdict[OF pq run])
  show ?thesis using run reachable eq o by blast
qed


section \<open>The counterfactual: what the SAME run would have produced before the campaign\<close>

text \<open>Not a claim about a hypothetical development: this is proved from the INSTALLED
  definitions, conditional on the temporal child's completed set being empty, which is exactly
  the pre-campaign situation.  It says the monitor emits NO verdict at all, on ANY legal token
  sequence, for an \<^const>\<open>AntiJoin\<close> whose right child is undecided everywhere.\<close>

theorem antijoin_emits_nothing_if_child_undecided:
  assumes wf: "wf_tra (AntiJoin \<alpha> \<beta>)"
      and leg: "extends_list evs rempty \<pi>"
      and run: "steps (build (AntiJoin \<alpha> \<beta>)) evs = (out, M')"
      and e: "compl_set \<pi> \<beta> = {}"
  shows "oVal i w \<notin> set out"
proof -
  have eq: "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi> (AntiJoin \<alpha> \<beta>)"
    by (rule monitor_correct_build[OF wf leg run])
  have "oooverdicts \<pi> (AntiJoin \<alpha> \<beta>) = {}" unfolding oooverdicts_def using e by simp
  hence "{(v, i). oVal i v \<in> set out} = {}" using eq by simp
  thus ?thesis by blast
qed

text \<open>And the corresponding collapse on the negated side: with an undecided
  \<open>\<alpha>\<close> the only witness a \<^const>\<open>NegSince\<close> verdict can use is the degenerate
  \<open>j = i\<close>, whose window is empty.  On the reachable trace above that witness does not
  exist (\<open>negsince_witness_must_be_4\<close>), so the verdict at \<open>5\<close> could not have been
  produced before the campaign.\<close>

theorem negsince_collapses_if_alpha_undecided:
  assumes e: "compl_set \<pi> \<alpha> = {}" and m: "ooomon \<pi> v i (NegSince \<alpha> I \<beta>)"
  shows "all_gaps \<pi> i i (\<lambda>d. mem d I) \<and> ooomon \<pi> v i \<beta>"
proof -
  from m obtain j where ji: "j \<le> i" and it: "all_gaps \<pi> i j (\<lambda>d. mem d I)" and mb: "ooomon \<pi> v j \<beta>"
    and w: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>"
    by (subst (asm) ooomon.simps) blast
  have "{j <.. i} = {}" using w e by auto
  hence "j = i" using ji by (cases "j = i") auto
  thus ?thesis using it mb by simp
qed


section \<open>A concrete completion, and the two TRACE-level capstones\<close>

text \<open>\<open>monitor_sound_wrt_trace_build\<close> and \<open>monitor_complete_wrt_trace_build\<close>
  additionally need a genuine \<^type>\<open>Formula.trace\<close> that the gapped trace embeds into.
  It has to be infinite and its timestamps unbounded, so it cannot simply be the six recorded
  slots; the two undated time-points are filled with a value the bounds already allowed, and the
  stream is continued upwards for ever.\<close>

definition ctS :: "nat \<Rightarrow> nat" where
  "ctS i = (if i \<le> 2 then 0 else if i = 3 then 20 else if i = 4 then 30 else 26 + i)"

lemma ctS_mono: "i \<le> j \<Longrightarrow> ctS i \<le> ctS j"
  by (auto simp: ctS_def)

lemma ctS_unbounded: "\<exists>i. (x :: nat) < ctS i"
proof -
  have "x < ctS (x + 6)" by (simp add: ctS_def)
  thus ?thesis by blast
qed

lemma csig_raw_ok:
  "ssorted (smap snd (smap (\<lambda>i. (if i = 4 then {(p, [EInt 7])} else {}, ctS i)) nats)) \<and>
   sincreasing (smap snd (smap (\<lambda>i. (if i = 4 then {(p, [EInt 7])} else {}, ctS i)) nats))"
proof
  have e: "smap snd (smap (\<lambda>i. (if i = 4 then {(p, [EInt 7])} else {}, ctS i)) nats) !! k = ctS k"
    for k by (simp add: stream.map_comp o_def)
  show "ssorted (smap snd (smap (\<lambda>i. (if i = 4 then {(p, [EInt 7])} else {}, ctS i)) nats))"
    by (simp add: ssorted_iff_mono e ctS_mono)
  show "sincreasing (smap snd (smap (\<lambda>i. (if i = 4 then {(p, [EInt 7])} else {}, ctS i)) nats))"
    by (rule sincreasingI) (simp add: e ctS_unbounded)
qed

lift_definition csig :: "Formula.name \<Rightarrow> (Formula.name \<times> event_data list) trace" is
  "\<lambda>p. smap (\<lambda>i. (if i = 4 then {(p, [EInt 7])} else {}, ctS i)) nats"
  by (simp add: csig_raw_ok)

lemma \<Gamma>_csig [simp]: "\<Gamma> (csig p) i = (if i = 4 then {(p, [EInt 7])} else {})"
  by transfer simp

lemma \<tau>_csig [simp]: "\<tau> (csig p) i = ctS i"
  by transfer simp

theorem rembed_csig: "rembed (wtr p) (csig p)"
  unfolding rembed_def
proof (rule allI)
  fix i :: nat
  have c: "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> 6 \<le> i" by linarith
  show "(case r\<tau> (wtr p) i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> (csig p) i) \<and>
        r\<Gamma> (wtr p) i \<subseteq> \<Gamma> (csig p) i \<and>
        (i \<in> dset (wtr p) \<longrightarrow> \<Gamma> (csig p) i \<subseteq> r\<Gamma> (wtr p) i)"
    using c by (elim disjE) (simp_all add: wtr_def B5_def ok_otrace_def ctS_def)
qed

text \<open>The satisfaction facts are proved DIRECTLY from \<^const>\<open>\<Gamma>\<close> and
  \<^const>\<open>\<tau>\<close> of \<^const>\<open>csig\<close>, not obtained from the monitor's own verdict
  through soundness.  Otherwise the completeness capstone would be circular.\<close>

theorem ooosat_csig_phiA_4:
  assumes pq: "q \<noteq> p" and d: "v ! 0 = EInt 7"
  shows "ooosat (csig p) v 4 (phiA p q)"
  unfolding ooosat_def using pq by (simp add: d)

theorem ooosat_csig_phiC_5:
  assumes pq: "q \<noteq> p" and d: "v ! 0 = EInt 7"
  shows "ooosat (csig p) v 5 (phiC p q)"
proof -
  let ?s = "Formula.sat (csig p) Map.empty v"
  let ?NQ = "Formula.Neg (Formula.Since (Formula.Pred q [Formula.Var 0]) JW
               (Formula.Pred q [Formula.Var 0]))"
  have b: "mem (\<tau> (csig p) 5 - \<tau> (csig p) 4) JW1" by (simp add: ctS_def)
  have c: "?s 4 (Formula.Pred p [Formula.Var 0])" by (simp add: d)
  have nq: "\<forall>k \<in> {4 <.. 5}. ?s k ?NQ" using pq by simp
  have "\<exists>j. j \<le> 5 \<and> mem (\<tau> (csig p) 5 - \<tau> (csig p) j) JW1 \<and>
             ?s j (Formula.Pred p [Formula.Var 0]) \<and> (\<forall>k \<in> {j <.. 5}. ?s k ?NQ)"
  proof (rule exI[of _ "4 :: nat"])
    show "(4 :: nat) \<le> 5 \<and> mem (\<tau> (csig p) 5 - \<tau> (csig p) 4) JW1 \<and>
          ?s 4 (Formula.Pred p [Formula.Var 0]) \<and> (\<forall>k \<in> {4 <.. 5}. ?s k ?NQ)"
      using b c nq by simp
  qed
  thus ?thesis unfolding ooosat_def by simp
qed

text \<open>The soundness capstone's valuation-agreement hypothesis is no longer vacuous: with
  \<open>fv_tra = [0]\<close> and the emitted tuple \<open>[EInt 7]\<close> it says exactly
  \<open>v ! 0 = EInt 7\<close>, and the conclusion holds for every valuation agreeing with the
  verdict tuple on the free variable, not for every valuation outright.\<close>

theorem monitor_sound_end_to_end_phiA:
  assumes pq: "q \<noteq> p"
      and run: "steps (build (phiA p q)) (evsW p) = (out, M')"
      and d: "v ! 0 = EInt 7"
  shows "ooosat (csig p) v (4 :: nat) (phiA p q)"
proof -
  have o: "oVal 4 [EInt 7] \<in> set out" by (rule monitor_emits_antijoin_verdict[OF pq run])
  have vv: "\<forall>k < length (fv_tra (phiA p q)). v ! (fv_tra (phiA p q) ! k) = [EInt 7] ! k"
  proof (intro allI impI)
    fix k assume "k < length (fv_tra (phiA p q))"
    hence "k = 0" by simp
    thus "v ! (fv_tra (phiA p q) ! k) = [EInt 7] ! k" by (simp add: d)
  qed
  show ?thesis
    by (rule monitor_sound_wrt_trace_build[OF wf_phiA reachable run
          rembed_csig o vv])
qed

theorem monitor_complete_end_to_end_phiA:
  assumes pq: "q \<noteq> p"
      and run: "steps (build (phiA p q)) (evsW p) = (out, M')"
      and d: "v ! 0 = EInt 7"
  shows "oVal 4 [EInt 7] \<in> set out"
proof -
  have "oVal 4 (map (\<lambda>x. v ! x) (fv_tra (phiA p q))) \<in> set out"
    by (rule monitor_complete_wrt_trace_build[OF wf_phiA reachable run
          rembed_csig gate_phiA_4 ooosat_csig_phiA_4[OF pq d]])
  thus ?thesis by (simp add: d)
qed

theorem monitor_sound_end_to_end_phiC:
  assumes pq: "q \<noteq> p"
      and run: "steps (build (phiC p q)) (evsW p) = (out, M')"
      and d: "v ! 0 = EInt 7"
  shows "ooosat (csig p) v (5 :: nat) (phiC p q)"
proof -
  have o: "oVal 5 [EInt 7] \<in> set out" by (rule monitor_emits_negsince_verdict[OF pq run])
  have vv: "\<forall>k < length (fv_tra (phiC p q)). v ! (fv_tra (phiC p q) ! k) = [EInt 7] ! k"
  proof (intro allI impI)
    fix k assume "k < length (fv_tra (phiC p q))"
    hence "k = 0" by simp
    thus "v ! (fv_tra (phiC p q) ! k) = [EInt 7] ! k" by (simp add: d)
  qed
  show ?thesis
    by (rule monitor_sound_wrt_trace_build[OF wf_phiC reachable run
          rembed_csig o vv])
qed

theorem monitor_complete_end_to_end_phiC:
  assumes pq: "q \<noteq> p"
      and run: "steps (build (phiC p q)) (evsW p) = (out, M')"
      and d: "v ! 0 = EInt 7"
  shows "oVal 5 [EInt 7] \<in> set out"
proof -
  have "oVal 5 (map (\<lambda>x. v ! x) (fv_tra (phiC p q))) \<in> set out"
    by (rule monitor_complete_wrt_trace_build[OF wf_phiC reachable run
          rembed_csig gate_phiC_5 ooosat_csig_phiC_5[OF pq d]])
  thus ?thesis by (simp add: d)
qed


section \<open>Controls that must NOT hold\<close>

text \<open>Positive proofs of the falsity of the four sanity checks, so that the negative controls
  run against this file are grounded rather than merely unproved.\<close>

theorem control_no_verdict_at_5_for_antijoin:
  "\<not> ooomon (wtr p) v 5 (phiA p q)"
  using wtr_not_p5 by simp

theorem control_undecided_dated_point_3:
  "(3 :: nat) \<notin> compl_set (wtr p) (phiA p q) \<and> r\<tau> (wtr p) 3 = Some 20"
  using compl_set_subset_dset[of "wtr p" "phiA p q"] wtr_tau(4) by auto

theorem control_same_predicate_does_not_fire:
  "\<not> ooomon (wtr p) v 4 (AntiJoin (Pred p [Formula.Var 0])
       (Since (Pred p [Formula.Var 0]) JW (Pred p [Formula.Var 0])))"
proof
  assume a: "ooomon (wtr p) v 4 (AntiJoin (Pred p [Formula.Var 0])
       (Since (Pred p [Formula.Var 0]) JW (Pred p [Formula.Var 0])))"
  hence m4: "ooomon (wtr p) v 4 (Pred p [Formula.Var 0])" by simp
  from a have "\<not> ooomon (wtr p) v 4 (Since (Pred p [Formula.Var 0]) JW (Pred p [Formula.Var 0]))"
    by simp
  moreover have "ooomon (wtr p) v 4 (Since (Pred p [Formula.Var 0]) JW (Pred p [Formula.Var 0]))"
    using wtr_test44 m4 by (subst ooomon.simps) auto
  ultimately show False by blast
qed

theorem control_degenerate_witness_is_dead:
  "\<not> all_gaps (wtr p) 5 5 (\<lambda>d. mem d JW1) \<and> \<not> all_gaps (wtr p) 4 4 (\<lambda>d. mem d JW1)"
  using wtr_no_test55_JW1 wtr_no_test44_JW1 by blast

theorem control_claim_needs_a_timestamp:
  "\<not> valid (pStl 4) (otrace B3 {})"
  by (simp add: B3_def ok_otrace_def)


section \<open>The token sequence is load-bearing, unconditionally\<close>

text \<open>The two facts a reader will suspect of being accidents of the particular proof: that the
  ORDER of the tokens matters, and that the completion claim is what decides anything.  Both are
  established here as theorems about EVERY legal run, not as failed proof attempts.\<close>

lemma extends_valid_of: "extends ev \<pi> \<pi>' \<Longrightarrow> valid ev \<pi>"
  unfolding extends_def by simp

lemma extends_r\<tau>_TS:
  "extends (pTS i t) \<pi> \<pi>' \<Longrightarrow> r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
  unfolding extends_def by simp

lemma extends_dset_TS: "extends (pTS i t) \<pi> \<pi>' \<Longrightarrow> dset \<pi>' = dset \<pi>"
  unfolding extends_def by simp

lemma extends_dset_Val: "extends (pVal r i w) \<pi> \<pi>' \<Longrightarrow> dset \<pi>' = dset \<pi>"
  unfolding extends_def by simp

text \<open>\<^const>\<open>evsW\<close> with the claims moved ahead of the timestamp they depend on: illegal for
  EVERY target trace, because a claim may only touch dated time-points.\<close>

definition evsOrderSwap :: "Formula.name \<Rightarrow> event_data pinput list" where
  "evsOrderSwap p =
     [pTS 0 0, pTS 5 31, pTS 3 20, pStl 4, pStl 5, pTS 4 30, pVal p 4 [EInt 7]]"

theorem claim_before_timestamp_is_illegal:
  "\<not> extends_list (evsOrderSwap p) rempty \<pi>"
proof
  assume "extends_list (evsOrderSwap p) rempty \<pi>"
  then obtain \<pi>\<^sub>1 \<pi>\<^sub>2 \<pi>\<^sub>3 \<pi>\<^sub>4 :: "(Formula.name \<times> event_data list) rtrace" where
        e1: "extends (pTS 0 0) rempty \<pi>\<^sub>1"
    and e2: "extends (pTS 5 31) \<pi>\<^sub>1 \<pi>\<^sub>2"
    and e3: "extends (pTS 3 20) \<pi>\<^sub>2 \<pi>\<^sub>3"
    and e4: "extends (pStl 4) \<pi>\<^sub>3 \<pi>\<^sub>4"
    unfolding evsOrderSwap_def by auto
  have "r\<tau> \<pi>\<^sub>1 4 = None" using extends_r\<tau>_TS[OF e1, of 4] by simp
  hence "r\<tau> \<pi>\<^sub>2 4 = None" using extends_r\<tau>_TS[OF e2, of 4] by simp
  hence z: "r\<tau> \<pi>\<^sub>3 4 = None" using extends_r\<tau>_TS[OF e3, of 4] by simp
  have "valid (pStl 4) \<pi>\<^sub>3" by (rule extends_valid_of[OF e4])
  hence "r\<tau> \<pi>\<^sub>3 4 \<noteq> None" by simp
  thus False using z by simp
qed

text \<open>\<^const>\<open>evsW\<close> with the claim deleted: legal, but it decides NOTHING, so it cannot
  build \<^const>\<open>wtr\<close> and every completion gate above it stays shut.\<close>

definition evsNoClaim :: "Formula.name \<Rightarrow> event_data pinput list" where
  "evsNoClaim p = [pTS 0 0, pTS 5 31, pTS 3 20, pTS 4 30, pVal p 4 [EInt 7]]"

theorem without_the_claim_nothing_is_decided:
  assumes "extends_list (evsNoClaim p) rempty \<pi>" shows "dset \<pi> = {}"
proof -
  from assms obtain \<pi>\<^sub>1 \<pi>\<^sub>2 \<pi>\<^sub>3 \<pi>\<^sub>4 where
        e1: "extends (pTS 0 0) rempty \<pi>\<^sub>1"
    and e2: "extends (pTS 5 31) \<pi>\<^sub>1 \<pi>\<^sub>2"
    and e3: "extends (pTS 3 20) \<pi>\<^sub>2 \<pi>\<^sub>3"
    and e4: "extends (pTS 4 30) \<pi>\<^sub>3 \<pi>\<^sub>4"
    and e5: "extends (pVal p 4 [EInt 7]) \<pi>\<^sub>4 \<pi>"
    unfolding evsNoClaim_def by auto
  have "dset \<pi>\<^sub>1 = {}" using extends_dset_TS[OF e1] by simp
  hence "dset \<pi>\<^sub>2 = {}" using extends_dset_TS[OF e2] by simp
  hence "dset \<pi>\<^sub>3 = {}" using extends_dset_TS[OF e3] by simp
  hence "dset \<pi>\<^sub>4 = {}" using extends_dset_TS[OF e4] by simp
  thus ?thesis using extends_dset_Val[OF e5] by simp
qed

theorem the_claim_token_is_load_bearing:
  "\<not> extends_list (evsNoClaim p) rempty (wtr p)"
  using without_the_claim_nothing_is_decided by fastforce


section \<open>The pre-campaign completion set, replayed\<close>

text \<open>The counterfactual above is conditional on \<open>compl_set \<pi> \<beta> = {}\<close>.  This section
  removes the condition by replaying the PRE-CAMPAIGN definition here and comparing.  Ten clauses
  of \<open>compl_setPRE\<close> below are character-identical to the installed
  \<^const>\<open>compl_set\<close>; the four temporal ones were \<open>{}\<close>.  The pre-campaign
  \<^const>\<open>ooomon\<close> was character-identical to the then-installed one; the later
  heard-of rework of the Equality clause postdates the campaign and is independent of the
  gated positions, so \<open>monPRE\<close> below, which replays the campaign-era clauses and
  differs from them only by reading \<open>compl_setPRE\<close> at the three gated positions,
  still reconstructs the pre-campaign semantics exactly.\<close>

primrec compl_setPRE :: "(Formula.name \<times> 'a list) rtrace \<Rightarrow> tra \<Rightarrow> nat set" where
  "compl_setPRE \<pi> (Pred _ _) = dset \<pi>"
| "compl_setPRE \<pi> (Equality _ _) = dset \<pi>"
| "compl_setPRE \<pi> (ExtendEq \<alpha> _ _) = compl_setPRE \<pi> \<alpha>"
| "compl_setPRE \<pi> (FilterEq \<alpha> _ _ _) = compl_setPRE \<pi> \<alpha>"
| "compl_setPRE \<pi> (tra.Union \<alpha> \<beta>) = compl_setPRE \<pi> \<alpha> \<inter> compl_setPRE \<pi> \<beta>"
| "compl_setPRE \<pi> (Join \<alpha> \<beta>) = compl_setPRE \<pi> \<alpha> \<inter> compl_setPRE \<pi> \<beta>"
| "compl_setPRE \<pi> (AntiJoin \<alpha> \<beta>) = compl_setPRE \<pi> \<alpha> \<inter> compl_setPRE \<pi> \<beta>"
| "compl_setPRE \<pi> (Exists \<alpha>) = compl_setPRE \<pi> \<alpha>"
| "compl_setPRE \<pi> (Prev _ \<beta>) =
     {i \<in> compl_setPRE \<pi> \<beta>. i = 0 \<or> (i - 1) \<in> compl_setPRE \<pi> \<beta>}"
| "compl_setPRE \<pi> (Next _ \<beta>) =
     {i \<in> compl_setPRE \<pi> \<beta>. Suc i \<in> compl_setPRE \<pi> \<beta>}"
| "compl_setPRE \<pi> (Since _ _ _) = {}"
| "compl_setPRE \<pi> (Until _ _ _) = {}"
| "compl_setPRE \<pi> (NegSince _ _ _) = {}"
| "compl_setPRE \<pi> (NegUntil _ _ _) = {}"

text \<open>The campaign only ever ENLARGED the completed set: nothing decided before became
  undecided.  Note that this does NOT lift to \<^const>\<open>ooomon\<close>, which is antitone in its
  \<^const>\<open>AntiJoin\<close> right child, so no blanket "everything that fired before still fires"
  claim is made here.\<close>

theorem compl_setPRE_subset: "compl_setPRE \<pi> \<phi> \<subseteq> compl_set \<pi> \<phi>"
  by (induct \<phi>) auto

primrec monPRE :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data list \<Rightarrow>
                   nat \<Rightarrow> tra \<Rightarrow> bool" where
  "monPRE \<pi> v i (Pred r ts) = ((r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i)"
| "monPRE \<pi> v i (Equality t1 t2) = (r\<tau> \<pi> i \<noteq> None \<and> Formula.eval_trm v t1 = Formula.eval_trm v t2)"
| "monPRE \<pi> v i (ExtendEq \<alpha> x t) = (monPRE \<pi> v i \<alpha> \<and> v ! x = Formula.eval_trm v t)"
| "monPRE \<pi> v i (FilterEq \<alpha> neg t1 t2) =
     (monPRE \<pi> v i \<alpha> \<and> (if neg then Not else id) (Formula.eval_trm v t1 = Formula.eval_trm v t2))"
| "monPRE \<pi> v i (tra.Union \<alpha> \<beta>) = (monPRE \<pi> v i \<alpha> \<or> monPRE \<pi> v i \<beta>)"
| "monPRE \<pi> v i (Join \<alpha> \<beta>) = (monPRE \<pi> v i \<alpha> \<and> monPRE \<pi> v i \<beta>)"
| "monPRE \<pi> v i (AntiJoin \<alpha> \<beta>) =
     (monPRE \<pi> v i \<alpha> \<and> \<not> monPRE \<pi> v i \<beta> \<and> i \<in> compl_setPRE \<pi> \<beta>)"
| "monPRE \<pi> v i (Exists \<alpha>) = (\<exists>z. monPRE \<pi> (z # v) i \<alpha>)"
| "monPRE \<pi> v i (Prev I \<beta>) = (case i of 0 \<Rightarrow> False | Suc j \<Rightarrow>
     (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)
     \<and> monPRE \<pi> v j \<beta>)"
| "monPRE \<pi> v i (Next I \<beta>) =
     ((\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
               lower \<pi> (Suc i) \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> (Suc i) \<longrightarrow> mem (t' - t) I)
      \<and> monPRE \<pi> v (Suc i) \<beta>)"
| "monPRE \<pi> v i (Since \<alpha> I \<beta>) = (\<exists>j\<le>i.
     (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)
     \<and> monPRE \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. monPRE \<pi> v k \<alpha>))"
| "monPRE \<pi> v i (Until \<alpha> I \<beta>) = (\<exists>j\<ge>i.
     (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I)
     \<and> monPRE \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. monPRE \<pi> v k \<alpha>))"
| "monPRE \<pi> v i (NegSince \<alpha> I \<beta>) = (\<exists>j\<le>i.
     (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)
     \<and> monPRE \<pi> v j \<beta>
     \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_setPRE \<pi> \<alpha> \<and> \<not> monPRE \<pi> v k \<alpha>))"
| "monPRE \<pi> v i (NegUntil \<alpha> I \<beta>) = (\<exists>j\<ge>i.
     (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I)
     \<and> monPRE \<pi> v j \<beta>
     \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_setPRE \<pi> \<alpha> \<and> \<not> monPRE \<pi> v k \<alpha>))"

definition verdictsPRE ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> (event_data list \<times> nat) set" where
  "verdictsPRE \<pi> \<alpha> =
     {(map (nth v) (fv_tra \<alpha>), i) | v i. monPRE \<pi> v i \<alpha>}"

text \<open>Under the pre-campaign clause the \<^const>\<open>AntiJoin\<close> of the demo licensed NO verdict,
  at any time-point, on any trace whatsoever.\<close>

theorem PRE_antijoin_over_Since_never_holds:
  "\<not> monPRE \<pi> v i (AntiJoin \<alpha> (Since \<beta>\<^sub>1 I \<beta>\<^sub>2))"
  by simp

theorem PRE_verdicts_phiA_empty: "verdictsPRE \<pi> (phiA p q) = {}"
  unfolding verdictsPRE_def by simp

text \<open>The \<^const>\<open>NegSince\<close> side is where the outer interval \<open>JW1\<close> earns its
  keep.  Under the pre-campaign clause the ONLY witness a \<^const>\<open>NegSince\<close> verdict
  could use was the degenerate \<open>j = i\<close> with an empty window, because the window gate
  \<open>k \<in> compl_setPRE\<close> was unsatisfiable at every window point.  That witness must pass
  \<open>mem 0 I\<close>, so a left bound of \<open>1\<close> kills it for EVERY trace, EVERY valuation
  and EVERY time-point: the old semantics is provably SILENT on the whole formula class, not
  merely short of one verdict on this trace.\<close>

theorem PRE_negsince_silent:
  assumes l: "1 \<le> left I" and e: "compl_setPRE \<pi> \<alpha> = {}"
  shows "\<not> monPRE \<pi> v i (NegSince \<alpha> I \<beta>)"
proof
  assume "monPRE \<pi> v i (NegSince \<alpha> I \<beta>)"
  then obtain j where ji: "j \<le> i"
    and it: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
               lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I"
    and w: "\<forall>k \<in> {j <.. i}. k \<in> compl_setPRE \<pi> \<alpha> \<and> \<not> monPRE \<pi> v k \<alpha>"
    by auto
  have "{j <.. i} = {}" using w e by auto
  hence j: "j = i" using ji by (cases "j = i") auto
  from it j have it': "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
      lower \<pi> i \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> i \<longrightarrow> mem (t - t') I" by simp
  have m0: "mem 0 I"
    using it'[rule_format, of "lower \<pi> i" "lower \<pi> i"] lower_le_upper[of \<pi> i] by simp
  thus False using l by simp
qed

theorem PRE_verdicts_phiC_empty: "verdictsPRE \<pi> (phiC p q) = {}"
proof -
  have "\<not> monPRE \<pi> v i (phiC p q)" for v i
    by (rule PRE_negsince_silent) simp_all
  thus ?thesis unfolding verdictsPRE_def by simp
qed

text \<open>The left bound is LOAD-BEARING, and this relic proves it: with the original outer
  interval \<open>JW\<close> the old semantics was NOT silent at this formula shape, firing at
  \<open>4\<close> through exactly the degenerate self-witness that \<open>JW1\<close> rules out.
  This is why the demo gives the outer \<^const>\<open>NegSince\<close> the interval \<open>JW1\<close>.\<close>

theorem PRE_phiC0_not_silent:
  "monPRE (wtr p) [EInt 7] 4 (NegSince (SQ q) JW (Pred p [Formula.Var 0]))"
proof -
  have m4: "monPRE (wtr p) [EInt 7] 4 (Pred p [Formula.Var 0])"
    by (simp add: wtr_gamma)
  have "\<exists>j\<le>(4::nat).
          (\<forall>t t'. lower (wtr p) 4 \<le> t \<longrightarrow> enat t \<le> upper (wtr p) 4 \<longrightarrow>
                   lower (wtr p) j \<le> t' \<longrightarrow> enat t' \<le> upper (wtr p) j \<longrightarrow> mem (t - t') JW)
          \<and> monPRE (wtr p) [EInt 7] j (Pred p [Formula.Var 0])
          \<and> (\<forall>k \<in> {j <.. 4}. k \<in> compl_setPRE (wtr p) (SQ q)
                \<and> \<not> monPRE (wtr p) [EInt 7] k (SQ q))"
  proof (rule exI[of _ "4 :: nat"])
    show "(4::nat) \<le> 4 \<and>
          (\<forall>t t'. lower (wtr p) 4 \<le> t \<longrightarrow> enat t \<le> upper (wtr p) 4 \<longrightarrow>
                   lower (wtr p) 4 \<le> t' \<longrightarrow> enat t' \<le> upper (wtr p) 4 \<longrightarrow> mem (t - t') JW)
          \<and> monPRE (wtr p) [EInt 7] 4 (Pred p [Formula.Var 0])
          \<and> (\<forall>k \<in> {4 <.. 4}. k \<in> compl_setPRE (wtr p) (SQ q)
                \<and> \<not> monPRE (wtr p) [EInt 7] k (SQ q))"
      using m4 unfolding wtr_lower4 wtr_upper4 by simp
  qed
  thus ?thesis by simp
qed


section \<open>Exactly what the monitor emits, and the before/after contrast\<close>

text \<open>Not merely "the output contains a verdict": the verdict CONTENT of the run is pinned
  exactly, so nothing spurious is being read as the payoff.\<close>

theorem oooverdicts_phiA_exact:
  assumes pq: "q \<noteq> p" shows "oooverdicts (wtr p) (phiA p q) = {([EInt 7], 4)}"
proof
  show "oooverdicts (wtr p) (phiA p q) \<subseteq> {([EInt 7], 4)}"
  proof
    fix x assume "x \<in> oooverdicts (wtr p) (phiA p q)"
    then obtain v i where x: "x = (map (nth v) (fv_tra (phiA p q)), i)"
      and m: "ooomon (wtr p) v i (phiA p q)" unfolding oooverdicts_def by blast
    have "ooomon (wtr p) v i (Pred p [Formula.Var 0])" using m by simp
    hence "i = 4 \<and> v ! 0 = EInt 7" by (rule wtr_pred_p_forces)
    thus "x \<in> {([EInt 7], 4)}" using x by simp
  qed
next
  show "{([EInt 7], 4)} \<subseteq> oooverdicts (wtr p) (phiA p q)"
    using oooverdicts_phiA_4[OF pq] by simp
qed

text \<open>The same exactness for the \<^const>\<open>NegSince\<close> demo.  The candidate analysis is the
  one the completion gate already performed: the witness must satisfy the demo predicate, which
  pins it to \<open>4\<close> and pins the valuation; the window must be decided by \<open>SQ\<close>,
  which caps the verdict point at \<open>5\<close>; and the self-witness at \<open>4\<close> is refuted
  by the \<open>JW1\<close> left bound.\<close>

theorem oooverdicts_phiC_exact:
  assumes pq: "q \<noteq> p" shows "oooverdicts (wtr p) (phiC p q) = {([EInt 7], 5)}"
proof
  show "oooverdicts (wtr p) (phiC p q) \<subseteq> {([EInt 7], 5)}"
  proof
    fix x assume "x \<in> oooverdicts (wtr p) (phiC p q)"
    then obtain v i where x: "x = (map (nth v) (fv_tra (phiC p q)), i)"
      and m: "ooomon (wtr p) v i (phiC p q)" unfolding oooverdicts_def by blast
    from m obtain j where ji: "j \<le> i" and it: "all_gaps (wtr p) i j (\<lambda>d. mem d JW1)"
      and mb: "ooomon (wtr p) v j (Pred p [Formula.Var 0])"
      and w: "\<forall>k \<in> {j <.. i}. k \<in> compl_set (wtr p) (SQ q) \<and> \<not> ooomon (wtr p) v k (SQ q)"
      unfolding ooomon.simps(13) by blast
    have j4: "j = 4" and dv: "v ! 0 = EInt 7"
      using wtr_pred_p_forces[OF mb] by simp_all
    have wsub: "{4 <.. i} \<subseteq> {4, 5}"
    proof
      fix k assume k: "k \<in> {4 <.. i}"
      hence "k \<in> {j <.. i}" using j4 by simp
      hence "k \<in> compl_set (wtr p) (SQ q) \<and> \<not> ooomon (wtr p) v k (SQ q)"
        using w by blast
      hence "k \<in> compl_set (wtr p) (SQ q)" by (rule conjunct1)
      thus "k \<in> {4, 5}" using compl_set_subset_dset[of "wtr p" "SQ q"] by auto
    qed
    have i5: "i \<le> 5"
    proof (rule ccontr)
      assume "\<not> i \<le> 5"
      hence "(6 :: nat) \<in> {4 <.. i}" by simp
      hence "(6 :: nat) \<in> {4, 5}" using wsub by (rule rev_subsetD)
      thus False by simp
    qed
    have i4: "4 \<le> i" using ji j4 by simp
    have "i \<noteq> 4"
    proof
      assume "i = 4"
      hence "all_gaps (wtr p) 4 4 (\<lambda>d. mem d JW1)" using it j4 by simp
      thus False using wtr_no_test44_JW1 by simp
    qed
    hence i5': "i = 5" using i4 i5 by simp
    show "x \<in> {([EInt 7], 5)}" unfolding x i5' using dv by simp
  qed
next
  show "{([EInt 7], 5)} \<subseteq> oooverdicts (wtr p) (phiC p q)"
    using oooverdicts_phiC_5[OF pq] by simp
qed

theorem monitor_output_is_exactly_one_verdict:
  assumes pq: "q \<noteq> p"
      and run: "steps (build (phiA p q)) (evsW p) = (out, M')"
  shows "{(v, i). oVal i v \<in> set out} = {([EInt 7], 4)}"
proof -
  have "{(v, i). oVal i v \<in> set out} = oooverdicts (wtr p) (phiA p q)"
    by (rule monitor_correct_build[OF wf_phiA reachable run])
  thus ?thesis using oooverdicts_phiA_exact[OF pq] by simp
qed

theorem monitor_output_is_exactly_one_verdict_negsince:
  assumes pq: "q \<noteq> p"
      and run: "steps (build (phiC p q)) (evsW p) = (out, M')"
  shows "{(v, i). oVal i v \<in> set out} = {([EInt 7], 5)}"
proof -
  have "{(v, i). oVal i v \<in> set out} = oooverdicts (wtr p) (phiC p q)"
    by (rule monitor_correct_build[OF wf_phiC reachable run])
  thus ?thesis using oooverdicts_phiC_exact[OF pq] by simp
qed

text \<open>Two payload controls, in the positive-falsity style of the controls section: a verdict
  with the WRONG data value is provably absent from the run's output, for both formulas.\<close>

theorem control_wrong_data_value_antijoin:
  assumes pq: "q \<noteq> p"
      and run: "steps (build (phiA p q)) (evsW p) = (out, M')"
  shows "oVal 4 [EInt 8] \<notin> set out"
proof
  assume "oVal 4 [EInt 8] \<in> set out"
  hence "([EInt 8], 4) \<in> {(v, i). oVal i v \<in> set out}" by simp
  hence "([EInt 8], 4) \<in> {([EInt 7], 4)}"
    using monitor_output_is_exactly_one_verdict[OF pq run] by simp
  thus False by simp
qed

theorem control_wrong_data_value_negsince:
  assumes pq: "q \<noteq> p"
      and run: "steps (build (phiC p q)) (evsW p) = (out, M')"
  shows "oVal 5 [EInt 8] \<notin> set out"
proof
  assume "oVal 5 [EInt 8] \<in> set out"
  hence "([EInt 8], 5) \<in> {(v, i). oVal i v \<in> set out}" by simp
  hence "([EInt 8], 5) \<in> {([EInt 7], 5)}"
    using monitor_output_is_exactly_one_verdict_negsince[OF pq run] by simp
  thus False by simp
qed

text \<open>\<^bold>\<open>The two headline statements.\<close>  Each pairs what the REAL monitor emits on the
  legal token sequence \<^const>\<open>evsW\<close> -- the EXACT verdict set, data value included -- with
  the silence of the PRE-CAMPAIGN semantics at the same formula on EVERY trace whatsoever.\<close>

theorem payoff_contrast_antijoin:
  assumes pq: "q \<noteq> p"
      and run: "steps (build (phiA p q)) (evsW p) = (out, M')"
  shows "{(v, i). oVal i v \<in> set out} = {([EInt 7], 4)}
         \<and> (\<forall>\<pi>. verdictsPRE \<pi> (phiA p q) = {})"
  using monitor_output_is_exactly_one_verdict[OF pq run] PRE_verdicts_phiA_empty by blast

theorem payoff_contrast_negsince:
  assumes pq: "q \<noteq> p"
      and run: "steps (build (phiC p q)) (evsW p) = (out, M')"
  shows "{(v, i). oVal i v \<in> set out} = {([EInt 7], 5)}
         \<and> (\<forall>\<pi>. verdictsPRE \<pi> (phiC p q) = {})"
  using monitor_output_is_exactly_one_verdict_negsince[OF pq run] PRE_verdicts_phiC_empty
  by blast

section \<open>Executability\<close>

text \<open>Code setup so that \<^const>\<open>steps\<close> over \<^const>\<open>build\<close> actually
  runs.  Three obstacles stand between the development and the code generator, and each gets
  exactly one repair here, none of which touches a definition.  First, \<^typ>\<open>tpset\<close>
  is a typedef over sorted distinct lists with no code setup; it becomes an abstract datatype,
  its constructors get abstract equations, its consumers plain ones.  Second,
  \<^const>\<open>tp_fails\<close> quantifies over two unbounded timestamps; the quantifier is
  equivalent to endpoint arithmetic on the two boxes, which is \<open>box_fails_iff\<close>, and
  on top of it \<^const>\<open>since_ok\<close>'s window is bounded by its anchor,
  \<^const>\<open>since_set\<close> is filtered through its finite superset, and the bounded
  quantifier hiding in \<^const>\<open>newly_special\<close> is rewritten over an explicit enumeration.
  Third, \<^const>\<open>until_ok\<close>'s window quantifier ranges over an INFINITE set of
  future candidates; it is closed at the observation horizon: beyond the largest
  \<^const>\<open>obs_end\<close> every time-point shares one covering piece, so a single test
  decides the whole tail, a failing tail bounds the scan and a passing one refutes the
  candidate outright, since a finite channel cannot serve infinitely many obligations.
  \<^const>\<open>wm_until_op\<close> finds its least witness by the same horizon scan, and the
  band computations, whose comprehensions hide under binders, get explicit filter
  equations.  The \<open>eval\<close> lemmas
  below EXECUTE the monitor on the witness sequence and check the emitted verdicts against the
  ones characterised above.\<close>

declare Rep_tpset_inverse [code abstype]
declare tps_empty.rep_eq [code abstract]
declare tps_insert.rep_eq [code abstract]
declare set_of.rep_eq [code]
declare tps_min_uncovered.rep_eq [code]

text \<open>Scalability refinements (2026-08-13): [code]-equation replacements
  from the audit in SCALABILITY_AUDIT.md.  Each is proved against the UNCHANGED
  definition; no operator proof is touched.  (F4) membership on the sorted carrier
  instead of an RBT rebuild; (F5a) the overlap of two ranges in four comparisons; helpers for
  (F2) dead-anchor short-circuiting and (F5b) endpoint-seeking band scans.  (The former F9,
  range insertion as one sorted merge, went with the range claims.)\<close>

declare covered_def [code del]

lemma covered_code [code]:
  "covered t i \<longleftrightarrow> List.member (Rep_tpset t) i"
  by (simp add: covered_def set_of.rep_eq member_def)

declare overlapping_def [code del]

lemma overlapping_code [code]:
  "overlapping l r = (case (l, r) of
       (Ranges.Range ll lr, Ranges.Range rl rr) \<Rightarrow>
          (if max ll rl \<le> min lr rr
           then Ranges.Range (max ll rl) (min lr rr) else Ranges.Empty)
     | (_, Ranges.Empty) \<Rightarrow> Ranges.Empty
     | (Ranges.Empty, _) \<Rightarrow> Ranges.Empty)"
proof (cases l)
  case Empty thus ?thesis by (cases r) (simp_all add: overlapping_def)
next
  case (Range ll lr)
  note L = this
  show ?thesis
  proof (cases r)
    case Empty thus ?thesis using L by (simp add: overlapping_def)
  next
    case (Range rl rr)
    have inter: "{ll..lr} \<inter> {rl..rr} = {max ll rl..min lr rr}"
      by (simp add: Int_atLeastAtMost)
    have MinI: "\<And>u v :: nat. u \<le> v \<Longrightarrow> Min {u..v} = u"
      by (intro Min_eqI) auto
    have MaxI: "\<And>u v :: nat. u \<le> v \<Longrightarrow> Max {u..v} = v"
      by (intro Max_eqI) auto
    show ?thesis using L Range
      by (auto simp: overlapping_def inter is_empty_def Let_def not_le MinI MaxI)
  qed
qed

lemma dead_anchor_tp_fails:
  assumes dead: "snd (approximate_ts j obs) + right I < enat (fst (approximate_ts i obs))"
  shows "tp_fails I obs j i"
proof -
  have "\<forall>t t'. fst (approximate_ts i obs) \<le> t \<longrightarrow> enat t \<le> snd (approximate_ts i obs) \<longrightarrow>
        fst (approximate_ts j obs) \<le> t' \<longrightarrow> enat t' \<le> snd (approximate_ts j obs) \<longrightarrow>
        \<not> mem (t - t') I"
  proof (intro allI impI)
    fix t t'
    assume a1: "fst (approximate_ts i obs) \<le> t"
      and a4: "enat t' \<le> snd (approximate_ts j obs)"
    have "enat t' + right I \<le> snd (approximate_ts j obs) + right I"
      by (rule add_right_mono[OF a4])
    also have "\<dots> < enat (fst (approximate_ts i obs))" by (rule dead)
    also have "\<dots> \<le> enat t" using a1 by simp
    finally have lt: "enat t' + right I < enat t" .
    show "\<not> mem (t - t') I"
    proof
      assume "mem (t - t') I"
      hence "enat (t - t') \<le> right I" by simp
      hence "enat t' + enat (t - t') \<le> enat t' + right I" by (rule add_left_mono)
      hence "enat (t' + (t - t')) \<le> enat t' + right I" by simp
      moreover have "t \<le> t' + (t - t')" by arith
      ultimately have "enat t \<le> enat t' + right I" by (metis enat_ord_simps(1) order_trans)
      thus False using lt by simp
    qed
  qed
  thus ?thesis unfolding tp_fails_def by blast
qed

lemma find_upt_SomeD:
  assumes "List.find P [a ..< b] = Some x"
  shows "x \<in> {i \<in> {a..<b}. P i}" and "x = Min {i \<in> {a..<b}. P i}"
proof -
  from assms obtain n where n: "n < length [a ..< b]" "P ([a ..< b] ! n)"
      "x = [a ..< b] ! n" "\<forall>m < n. \<not> P ([a ..< b] ! m)"
    unfolding find_Some_iff by blast
  have xn: "x = a + n" using n(1) n(3) by simp
  show mem: "x \<in> {i \<in> {a..<b}. P i}" using n(1) n(2) n(3) by auto
  show "x = Min {i \<in> {a..<b}. P i}"
  proof (rule sym, rule Min_eqI)
    show "finite {i \<in> {a..<b}. P i}" by simp
  next
    fix y assume y: "y \<in> {i \<in> {a..<b}. P i}"
    show "x \<le> y"
    proof (rule ccontr)
      assume "\<not> x \<le> y"
      hence yx: "y < x" by simp
      have ya: "a \<le> y" using y by simp
      have "y - a < n" using yx xn ya by simp
      moreover have "[a ..< b] ! (y - a) = y" using y by auto
      ultimately show False using n(4) y by auto
    qed
  next
    show "x \<in> {i \<in> {a..<b}. P i}" by (rule mem)
  qed
qed

lemma find_upt_NoneD:
  assumes "List.find P [a ..< b] = None"
  shows "{i \<in> {a..<b}. P i} = {}"
  using assms unfolding find_None_iff by (auto simp: in_set_conv_nth)

lemma find_rev_upt_SomeD:
  assumes "List.find P (rev [a ..< b]) = Some x"
  shows "x \<in> {i \<in> {a..<b}. P i}" and "x = Max {i \<in> {a..<b}. P i}"
proof -
  from assms obtain n where n: "n < length (rev [a ..< b])" "P (rev [a ..< b] ! n)"
      "x = rev [a ..< b] ! n" "\<forall>m < n. \<not> P (rev [a ..< b] ! m)"
    unfolding find_Some_iff by blast
  have len: "length (rev [a ..< b]) = b - a" by simp
  have idx: "\<And>m. m < b - a \<Longrightarrow> rev [a ..< b] ! m = b - Suc m"
    by (simp add: rev_nth)
  have xn: "x = b - Suc n" using n(1) n(3) idx len by simp
  have ab: "a < b" using n(1) by simp
  have xr: "x \<in> {a..<b}" using xn n(1) len ab by auto
  show mem: "x \<in> {i \<in> {a..<b}. P i}" using xr n(2) n(3) by auto
  show "x = Max {i \<in> {a..<b}. P i}"
  proof (rule sym, rule Max_eqI)
    show "finite {i \<in> {a..<b}. P i}" by simp
  next
    fix y assume y: "y \<in> {i \<in> {a..<b}. P i}"
    show "y \<le> x"
    proof (rule ccontr)
      assume "\<not> y \<le> x"
      hence xy: "x < y" by simp
      have yb: "y < b" using y by simp
      define m where "m = b - Suc y"
      have m: "m < b - a" using yb y m_def by auto
      have my: "rev [a ..< b] ! m = y" using idx[OF m] m_def yb by simp
      have "m < n" using xy xn yb m_def n(1) len by simp
      thus False using n(4) my y by auto
    qed
  next
    show "x \<in> {i \<in> {a..<b}. P i}" by (rule mem)
  qed
qed

lemma box_fails_iff:
  fixes li lj :: nat and ui uj :: enat and I :: \<I>
  shows "(\<forall>t t'. li \<le> t \<longrightarrow> enat t \<le> ui \<longrightarrow> lj \<le> t' \<longrightarrow> enat t' \<le> uj \<longrightarrow>
            \<not> mem (t - t') I)
     \<longleftrightarrow> (ui < enat li \<or> uj < enat lj \<or> ui - enat lj < enat (left I)
          \<or> (case uj of \<infinity> \<Rightarrow> False | enat u \<Rightarrow> right I < enat (li - u)))"
  (is "?F \<longleftrightarrow> ?C")
proof
  assume C: ?C
  show ?F
  proof (intro allI impI)
    fix t t'
    assume ht1: "li \<le> t" and ht2: "enat t \<le> ui"
       and hs1: "lj \<le> t'" and hs2: "enat t' \<le> uj"
    have ub1: "enat li \<le> ui"
      using ht1 ht2 by (metis enat_ord_simps(1) order_trans)
    have ub2: "enat lj \<le> uj"
      using hs1 hs2 by (metis enat_ord_simps(1) order_trans)
    show "\<not> mem (t - t') I"
    proof
      assume M: "mem (t - t') I"
      hence Ml: "left I \<le> t - t'" and Mr: "enat (t - t') \<le> right I" by auto
      from C show False
      proof (elim disjE)
        assume "ui < enat li" thus False using ub1 by simp
      next
        assume "uj < enat lj" thus False using ub2 by simp
      next
        assume lt: "ui - enat lj < enat (left I)"
        have s1: "t - t' \<le> t - lj" using hs1 by (rule diff_le_mono2)
        have s2: "enat (t - lj) \<le> ui - enat lj"
        proof (cases ui)
          case (enat ub)
          hence "t \<le> ub" using ht2 by simp
          hence "t - lj \<le> ub - lj" by (rule diff_le_mono)
          thus ?thesis using enat by simp
        qed simp
        have "enat (t - t') \<le> ui - enat lj"
          using s1 s2 by (metis enat_ord_simps(1) order_trans)
        hence "enat (t - t') < enat (left I)" using lt by (rule le_less_trans)
        hence "t - t' < left I" by simp
        thus False using Ml by simp
      next
        assume D: "case uj of \<infinity> \<Rightarrow> False | enat u \<Rightarrow> right I < enat (li - u)"
        show False
        proof (cases uj)
          case infinity thus False using D by simp
        next
          case (enat u)
          hence r: "right I < enat (li - u)" using D by simp
          have tu: "t' \<le> u" using hs2 enat by simp
          have "li - u \<le> t - u" using ht1 by (rule diff_le_mono)
          also have "\<dots> \<le> t - t'" using tu by (rule diff_le_mono2)
          finally have "enat (li - u) \<le> enat (t - t')" by simp
          with r have "right I < enat (t - t')" by (rule less_le_trans)
          thus False using Mr by simp
        qed
      qed
    qed
  qed
next
  assume F: ?F
  show ?C
  proof (rule ccontr)
    assume nC: "\<not> ?C"
    hence nc1: "enat li \<le> ui" and nc2: "enat lj \<le> uj"
      and nc3: "enat (left I) \<le> ui - enat lj"
      and nc4: "case uj of \<infinity> \<Rightarrow> True | enat u \<Rightarrow> enat (li - u) \<le> right I"
      by (auto simp: not_less split: enat.splits)
    define dmin where "dmin = (case uj of \<infinity> \<Rightarrow> 0 | enat u \<Rightarrow> li - u)"
    define d where "d = max (left I) dmin"
    have dl: "left I \<le> d" unfolding d_def by simp
    have dmin_r: "enat dmin \<le> right I"
    proof (cases uj)
      case infinity thus ?thesis
        unfolding dmin_def by (simp add: zero_enat_def[symmetric])
    next
      case (enat u) thus ?thesis using nc4 unfolding dmin_def by simp
    qed
    have dr: "enat d \<le> right I"
      using left_right dmin_r unfolding d_def
      by (auto simp: max_def)
    have dmin_max: "enat dmin \<le> ui - enat lj"
    proof (cases uj)
      case infinity thus ?thesis
        unfolding dmin_def by (simp add: zero_enat_def[symmetric])
    next
      case (enat u)
      hence uju: "uj = enat u" .
      have lju: "lj \<le> u" using nc2 uju by simp
      show ?thesis
      proof (cases ui)
        case infinity thus ?thesis by simp
      next
        case (enat ub)
        hence uiub: "ui = enat ub" .
        have liub: "li \<le> ub" using nc1 uiub by simp
        have "li - u \<le> li - lj" using lju by (rule diff_le_mono2)
        also have "\<dots> \<le> ub - lj" using liub by (rule diff_le_mono)
        finally show ?thesis unfolding dmin_def uju uiub by simp
      qed
    qed
    have dmax: "enat d \<le> ui - enat lj"
      using nc3 dmin_max unfolding d_def by (auto simp: max_def)
    have exwit: "\<exists>t t'. li \<le> t \<and> enat t \<le> ui \<and> lj \<le> t' \<and> enat t' \<le> uj \<and> t - t' = d"
    proof (cases "d = 0")
      case True
      have liuj: "enat li \<le> uj"
      proof (cases uj)
        case infinity thus ?thesis by simp
      next
        case (enat u)
        have "dmin = 0" using True unfolding d_def by (simp add: max_def split: if_splits)
        hence "li - u = 0" unfolding dmin_def enat by simp
        hence "li \<le> u" by simp
        thus ?thesis using enat by simp
      qed
      have b2: "enat (max li lj) \<le> uj" using liuj nc2 by (simp add: max_def)
      have b5: "li - max li lj = 0" by (simp add: max_def)
      show ?thesis
        by (intro exI[of _ li] exI[of _ "max li lj"])
           (simp add: nc1 b2 b5 True)
    next
      case False
      hence dpos: "0 < d" by simp
      define s where "s = max lj (li - d)"
      have h1: "lj \<le> s" unfolding s_def by simp
      have h2: "enat s \<le> uj"
      proof (cases uj)
        case infinity thus ?thesis by simp
      next
        case (enat u)
        hence uju: "uj = enat u" .
        have "dmin = li - u" unfolding dmin_def uju by simp
        moreover have "dmin \<le> d" unfolding d_def by simp
        ultimately have "li - u \<le> d" by simp
        hence lidu: "li - d \<le> u" by arith
        have lju: "lj \<le> u" using nc2 uju by simp
        show ?thesis unfolding s_def uju using lidu lju by (simp add: max_def)
      qed
      have h3: "li \<le> s + d" unfolding s_def by arith
      have h4: "enat (s + d) \<le> ui"
      proof (cases ui)
        case infinity thus ?thesis by simp
      next
        case (enat ub)
        hence uiub: "ui = enat ub" .
        have dub: "d \<le> ub - lj" using dmax uiub by simp
        have liub: "li \<le> ub" using nc1 uiub by simp
        have ljub: "lj \<le> ub" using dpos dub by arith
        have "s + d \<le> ub" unfolding s_def using dub liub ljub dpos by arith
        thus ?thesis unfolding uiub by simp
      qed
      have h5: "(s + d) - s = d" by simp
      show ?thesis using h1 h2 h3 h4 h5 by blast
    qed
    obtain t t' where w1: "li \<le> t" and w2: "enat t \<le> ui" and w3: "lj \<le> t'"
      and w4: "enat t' \<le> uj" and w5: "t - t' = d"
      using exwit by blast
    have "\<not> mem (t - t') I" using F w1 w2 w3 w4 by blast
    moreover have "mem (t - t') I" unfolding w5 using dl dr by simp
    ultimately show False by simp
  qed
qed

lemma tp_fails_code [code]:
  "tp_fails I obs j i =
     ((i = j \<and> \<not> mem 0 I) \<or>
      (case approximate_ts i obs of (li, ui) \<Rightarrow>
       case approximate_ts j obs of (lj, uj) \<Rightarrow>
         ui < enat li \<or> uj < enat lj \<or> ui - enat lj < enat (left I)
         \<or> (case uj of \<infinity> \<Rightarrow> False | enat u \<Rightarrow> right I < enat (li - u))))"
proof -
  obtain li ui where AI: "approximate_ts i obs = (li, ui)"
    by (cases "approximate_ts i obs") auto
  obtain lj uj where AJ: "approximate_ts j obs = (lj, uj)"
    by (cases "approximate_ts j obs") auto
  show ?thesis
    unfolding AI AJ tp_fails_def fst_conv snd_conv prod.case
    by (simp only: box_fails_iff)
qed

lemma since_ok_code [code]:
  "since_ok dn obs I i \<longleftrightarrow>
     (covered (dn 1) i \<or> covered (dn 2) i) \<and>
     (let li = fst (approximate_ts i obs) in
      (\<forall>j \<in> set [0 ..< Suc i].
         snd (approximate_ts j obs) + right I < enat li \<or>
         (\<not> tp_fails I obs j i \<longrightarrow>
            covered (dn 2) j \<and> (\<forall>k \<in> set [Suc j ..< Suc i]. covered (dn 1) k))))"
proof -
  have a: "set [0 ..< Suc i] = {..i}" by auto
  have b: "\<And>j. set [Suc j ..< Suc i] = {j <.. i}" by auto
  have per: "\<And>j. (snd (approximate_ts j obs) + right I < enat (fst (approximate_ts i obs)) \<or>
       (\<not> tp_fails I obs j i \<longrightarrow> covered (dn 2) j \<and> (\<forall>k \<in> {j <.. i}. covered (dn 1) k)))
     \<longleftrightarrow> (\<not> tp_fails I obs j i \<longrightarrow> covered (dn 2) j \<and> (\<forall>k \<in> {j <.. i}. covered (dn 1) k))"
    using dead_anchor_tp_fails by blast
  show ?thesis unfolding Let_def a b per since_ok_def by (simp add: Ball_def)
qed

lemma since_set_code [code]:
  "since_set dn obs I = Set.filter (since_ok dn obs I) (set_of (dn 1) \<union> set_of (dn 2))"
  using since_set_subset[of dn obs I]
  unfolding since_set_def by auto

lemma newly_since_code [code]:
  "newly_since dn obs dn' obs' I =
     Set.filter (\<lambda>i. since_ok dn' obs' I i \<and> \<not> since_ok dn obs I i)
       (set_of (dn' 1) \<union> set_of (dn' 2))"
  using since_set_subset[of dn' obs' I]
  unfolding newly_since_def since_set_def by auto

lemma approximate_ts_beyond:
  assumes j: "\<forall>ob \<in> set obs. obs_end ob < j"
      and j': "\<forall>ob \<in> set obs. obs_end ob < j'"
  shows "approximate_ts j obs = approximate_ts j' obs"
proof -
  have F: "List.find (\<lambda>ob. inside_tp j ob) obs = List.find (\<lambda>ob. inside_tp j' ob) obs"
  proof (rule find_cong[OF refl])
    fix ob assume o: "ob \<in> set obs"
    have e1: "obs_end ob < j" and e2: "obs_end ob < j'" using j j' o by auto
    show "inside_tp j ob = inside_tp j' ob"
      by (cases ob) (use e1 e2 in auto)
  qed
  show ?thesis
    unfolding approximate_ts_def
    by (rule arg_cong[where f = "\<lambda>x. to_ts_range (the x)", OF F])
qed

lemma tp_fails_beyond:
  assumes j: "\<forall>ob \<in> set obs. obs_end ob < j"
      and j': "\<forall>ob \<in> set obs. obs_end ob < j'"
      and ij: "i < j" and ij': "i < j'"
  shows "tp_fails I obs i j = tp_fails I obs i j'"
  using ij ij' unfolding tp_fails_def approximate_ts_beyond[OF j j'] by auto

lemma obs_end_below_horizon:
  assumes "ob \<in> set obs"
  shows "obs_end ob < Suc (fold max (map obs_end obs) i)"
proof -
  have "obs_end ob \<in> set (map obs_end obs)" using assms by simp
  hence "obs_end ob \<le> fold max (map obs_end obs) i"
    using fold_max_le_iff[of "map obs_end obs" i] by blast
  thus ?thesis by simp
qed

lemma seed_below_horizon: "i < Suc (fold max (map obs_end obs) i)"
proof -
  have "i \<le> fold max (map obs_end obs) i"
    using fold_max_le_iff[of "map obs_end obs" i] by blast
  thus ?thesis by simp
qed

lemma until_ok_code [code]:
  "until_ok dn obs I i =
     (let J0 = Suc (fold max (map obs_end obs) i)
      in if tp_fails I obs i J0
         then (covered (dn 1) i \<or> covered (dn 2) i) \<and>
              (\<forall>j \<in> set [i ..< J0]. \<not> tp_fails I obs i j \<longrightarrow>
                 covered (dn 2) j \<and> (\<forall>k \<in> set [i ..< j]. covered (dn 1) k))
         else False)"
proof -
  define J0 where "J0 = Suc (fold max (map obs_end obs) i)"
  have ends: "\<forall>ob \<in> set obs. obs_end ob < J0"
    unfolding J0_def using obs_end_below_horizon by blast
  have iJ0: "i < J0" unfolding J0_def by (rule seed_below_horizon)
  have uni: "tp_fails I obs i j = tp_fails I obs i J0" if Jj: "J0 \<le> j" for j
  proof -
    have endsj: "\<forall>ob \<in> set obs. obs_end ob < j" using ends Jj by fastforce
    have ij: "i < j" using iJ0 Jj by simp
    show ?thesis by (rule tp_fails_beyond[OF endsj ends ij iJ0])
  qed
  show ?thesis
  proof (cases "tp_fails I obs i J0")
    case True
    note TF = this
    have W: "(\<forall>j\<ge>i. \<not> tp_fails I obs i j \<longrightarrow>
                covered (dn 2) j \<and> (\<forall>k \<in> {i ..< j}. covered (dn 1) k))
           \<longleftrightarrow> (\<forall>j \<in> set [i ..< J0]. \<not> tp_fails I obs i j \<longrightarrow>
                covered (dn 2) j \<and> (\<forall>k \<in> set [i ..< j]. covered (dn 1) k))"
    proof
      assume L: "\<forall>j\<ge>i. \<not> tp_fails I obs i j \<longrightarrow>
                covered (dn 2) j \<and> (\<forall>k \<in> {i ..< j}. covered (dn 1) k)"
      show "\<forall>j \<in> set [i ..< J0]. \<not> tp_fails I obs i j \<longrightarrow>
                covered (dn 2) j \<and> (\<forall>k \<in> set [i ..< j]. covered (dn 1) k)"
      proof (intro ballI impI)
        fix j assume jm: "j \<in> set [i ..< J0]" and nf: "\<not> tp_fails I obs i j"
        have ij: "i \<le> j" using jm by auto
        have "covered (dn 2) j \<and> (\<forall>k \<in> {i ..< j}. covered (dn 1) k)"
          using L ij nf by blast
        thus "covered (dn 2) j \<and> (\<forall>k \<in> set [i ..< j]. covered (dn 1) k)" by auto
      qed
    next
      assume R: "\<forall>j \<in> set [i ..< J0]. \<not> tp_fails I obs i j \<longrightarrow>
                covered (dn 2) j \<and> (\<forall>k \<in> set [i ..< j]. covered (dn 1) k)"
      show "\<forall>j\<ge>i. \<not> tp_fails I obs i j \<longrightarrow>
                covered (dn 2) j \<and> (\<forall>k \<in> {i ..< j}. covered (dn 1) k)"
      proof (intro allI impI)
        fix j assume ij: "i \<le> j" and nf: "\<not> tp_fails I obs i j"
        have "j < J0"
        proof (rule ccontr)
          assume "\<not> j < J0"
          hence "tp_fails I obs i j" using uni TF by simp
          thus False using nf by simp
        qed
        hence "j \<in> set [i ..< J0]" using ij by auto
        thus "covered (dn 2) j \<and> (\<forall>k \<in> {i ..< j}. covered (dn 1) k)"
          using R nf by auto
      qed
    qed
    have "until_ok dn obs I i \<longleftrightarrow>
            (covered (dn 1) i \<or> covered (dn 2) i) \<and>
            (\<forall>j \<in> set [i ..< J0]. \<not> tp_fails I obs i j \<longrightarrow>
               covered (dn 2) j \<and> (\<forall>k \<in> set [i ..< j]. covered (dn 1) k))"
      unfolding until_ok_def using W by blast
    thus ?thesis using TF by (simp add: Let_def J0_def)
  next
    case False
    note NTF = this
    define w where "w = max J0 (Suc (tps_top (dn 2)))"
    have wJ: "J0 \<le> w" and wt: "Suc (tps_top (dn 2)) \<le> w" unfolding w_def by auto
    have wi: "i \<le> w" using iJ0 wJ by simp
    have wnf: "\<not> tp_fails I obs i w" using uni[OF wJ] NTF by simp
    have wnc: "\<not> covered (dn 2) w"
    proof
      assume "covered (dn 2) w"
      hence "w \<in> set_of (dn 2)" unfolding covered_def .
      hence "w \<le> tps_top (dn 2)" by (rule tps_top_ge)
      thus False using wt by simp
    qed
    have "\<not> until_ok dn obs I i"
      unfolding until_ok_def using wi wnf wnc by blast
    thus ?thesis using NTF by (simp add: Let_def J0_def)
  qed
qed

text \<open>With \<^const>\<open>until_ok\<close> executable, the abort fence on
  \<^const>\<open>until_set\<close> is replaced by the same anchor filter the Past twin uses.\<close>

lemma until_set_code [code]:
  "until_set dn obs I = Set.filter (until_ok dn obs I) (set_of (dn 1) \<union> set_of (dn 2))"
  using until_set_subset[of dn obs I]
  unfolding until_set_def by auto

text \<open>\<^bold>\<open>The closed-pair liveness, executed.\<close>  \<^const>\<open>live_pt\<close> and
  \<^const>\<open>keep_wit\<close> quantify over all pairs.  Beyond a bound \<open>B\<close> above every settled
  time-point, every breaker and every observed piece, all time-points look alike: they are
  unsettled, no breaker, and share one covering piece.  An open pair reaching beyond \<open>B\<close>
  can therefore be pulled back to one ending at \<open>B\<close> or just above it, so the search is
  bounded.\<close>

definition liv_bound :: "obs_seq \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "liv_bound obs xs p = Suc (fold max (map obs_end obs) (fold max xs p))"

lemma liv_bound_gt:
  shows "p < liv_bound obs xs p"
    and "x \<in> set xs \<Longrightarrow> x < liv_bound obs xs p"
    and "liv_bound obs xs p \<le> k \<Longrightarrow> \<forall>ob \<in> set obs. obs_end ob < k"
proof -
  have a: "fold max xs p \<le> fold max (map obs_end obs) (fold max xs p)"
    using fold_max_le_iff[of "map obs_end obs" "fold max xs p"] by blast
  have b: "p \<le> fold max xs p \<and> (\<forall>x\<in>set xs. x \<le> fold max xs p)"
    using fold_max_le_iff[of xs p "fold max xs p"] by simp
  have c: "\<forall>ob \<in> set obs. obs_end ob \<le> fold max (map obs_end obs) (fold max xs p)"
    using fold_max_le_iff[of "map obs_end obs" "fold max xs p" "fold max (map obs_end obs) (fold max xs p)"] by simp
  show "p < liv_bound obs xs p" using a b unfolding liv_bound_def by simp
  show "x \<in> set xs \<Longrightarrow> x < liv_bound obs xs p" using a b unfolding liv_bound_def by fastforce
  show "liv_bound obs xs p \<le> k \<Longrightarrow> \<forall>ob \<in> set obs. obs_end ob < k" using c unfolding liv_bound_def by fastforce
qed

lemma tp_fails_same_boxes:
  assumes "approximate_ts i obs = approximate_ts i' obs" and "approximate_ts j obs = approximate_ts j' obs"
      and "i = j \<longleftrightarrow> i' = j'"
  shows "tp_fails I obs j i = tp_fails I obs j' i'"
  using assms unfolding tp_fails_def by simp

lemma pair_chain_code [code]:
  "pair_chain mode j i = set (if mode = Temporal.Past then [Suc j ..< Suc i] else [i ..< j])"
  unfolding pair_chain_def by auto

text \<open>A pair beyond the bound is no harder to keep open than the one ending at the bound, or
  just above it: the chain only shrinks, the endpoint stays unsettled, and the interval test sees
  the same covering pieces.\<close>

lemma pair_open_clamp:
  assumes op: "pair_open mode I obs S1 S2 Bk j i"
      and ch: "pair_chain mode j' i' \<subseteq> pair_chain mode j i"
      and cand: "pair_cand mode I obs j i \<Longrightarrow> pair_cand mode I obs j' i'"
      and open': "(if mode = Temporal.Past then i' else j') \<notin> S1 \<union> S2"
  shows "pair_open mode I obs S1 S2 Bk j' i'"
proof -
  have "pair_chain mode j' i' \<inter> Bk = {}" using op ch unfolding pair_open_def by blast
  moreover have "\<not> pair_closed mode S1 S2 j' i'"
    using open' unfolding pair_closed_def by (cases mode) auto
  ultimately show ?thesis using op cand unfolding pair_open_def by blast
qed

lemma live_pt_bounded:
  "live_pt mode I obs (set xs) (set ys) (set zs) p =
     (let B = liv_bound obs (xs @ ys @ zs) p in
      if mode = Temporal.Past
      then (\<exists>j \<in> set [0 ..< p]. \<exists>i \<in> set [p ..< Suc B].
              pair_open mode I obs (set xs) (set ys) (set zs) j i)
      else (\<exists>i \<in> set [0 ..< Suc p]. \<exists>j \<in> set [Suc p ..< Suc B].
              pair_open mode I obs (set xs) (set ys) (set zs) j i))"
proof -
  define B where "B = liv_bound obs (xs @ ys @ zs) p"
  have pB: "p < B" using liv_bound_gt(1) unfolding B_def .
  have sB: "x < B" if "x \<in> set xs \<union> set ys \<union> set zs" for x
    using liv_bound_gt(2)[of x "xs @ ys @ zs" obs p] that unfolding B_def by auto
  have far: "approximate_ts k obs = approximate_ts k' obs" if "B \<le> k" "B \<le> k'" for k k'
    by (rule approximate_ts_beyond[OF liv_bound_gt(3) liv_bound_gt(3)])
       (use that in \<open>simp_all add: B_def\<close>)
  have unset: "B \<notin> set xs \<union> set ys" using sB by blast
  let ?op = "pair_open mode I obs (set xs) (set ys) (set zs)"
  show ?thesis
  proof (cases mode)
    case Past
    have "live_pt mode I obs (set xs) (set ys) (set zs) p
        \<longleftrightarrow> (\<exists>j \<in> set [0 ..< p]. \<exists>i \<in> set [p ..< Suc B]. ?op j i)"
    proof
      assume "live_pt mode I obs (set xs) (set ys) (set zs) p"
      then obtain j i where pc: "p \<in> pair_chain mode j i" and op: "?op j i"
        unfolding live_pt_def by blast
      have jp: "j < p" and pi: "p \<le> i" using pc Past unfolding pair_chain_def by auto
      obtain i' where i': "i' \<in> set [p ..< Suc B]" and op': "?op j i'"
      proof (cases "i \<le> B")
        case True
        have "i \<in> set [p ..< Suc B]" using pi True by (simp; linarith)
        thus thesis using that op by blast
      next
        case False
        have tf: "tp_fails I obs j B = tp_fails I obs j i"
          by (rule tp_fails_same_boxes) (use far[of B i] False jp pB in auto)
        have "?op j B"
        proof (rule pair_open_clamp[OF op])
          show "pair_chain mode j B \<subseteq> pair_chain mode j i" using Past False unfolding pair_chain_def by auto
          show "pair_cand mode I obs j i \<Longrightarrow> pair_cand mode I obs j B"
            using Past tf jp pB unfolding pair_cand_def by auto
          show "(if mode = Temporal.Past then B else j) \<notin> set xs \<union> set ys" using Past unset by simp
        qed
        thus thesis using that[of B] pB by auto
      qed
      have "j \<in> set [0 ..< p]" using jp by simp
      thus "\<exists>j \<in> set [0 ..< p]. \<exists>i \<in> set [p ..< Suc B]. ?op j i" using i' op' by blast
    next
      assume "\<exists>j \<in> set [0 ..< p]. \<exists>i \<in> set [p ..< Suc B]. ?op j i"
      then obtain j i where "j < p" "p \<le> i" "?op j i" by auto
      moreover have "p \<in> pair_chain mode j i" using calculation Past unfolding pair_chain_def by simp
      ultimately show "live_pt mode I obs (set xs) (set ys) (set zs) p" unfolding live_pt_def by blast
    qed
    thus ?thesis using Past by (simp add: Let_def B_def)
  next
    case Future
    have "live_pt mode I obs (set xs) (set ys) (set zs) p
        \<longleftrightarrow> (\<exists>i \<in> set [0 ..< Suc p]. \<exists>j \<in> set [Suc p ..< Suc B]. ?op j i)"
    proof
      assume "live_pt mode I obs (set xs) (set ys) (set zs) p"
      then obtain j i where pc: "p \<in> pair_chain mode j i" and op: "?op j i"
        unfolding live_pt_def by blast
      have ip: "i \<le> p" and pj: "p < j" using pc Future unfolding pair_chain_def by auto
      obtain j' where j': "j' \<in> set [Suc p ..< Suc B]" and op': "?op j' i"
      proof (cases "j \<le> B")
        case True
        have "j \<in> set [Suc p ..< Suc B]" using pj True by (simp; linarith)
        thus thesis using that op by blast
      next
        case False
        have tf: "tp_fails I obs i B = tp_fails I obs i j"
          by (rule tp_fails_same_boxes) (use far[of B j] False ip pB in auto)
        have "?op B i"
        proof (rule pair_open_clamp[OF op])
          show "pair_chain mode B i \<subseteq> pair_chain mode j i" using Future False unfolding pair_chain_def by auto
          show "pair_cand mode I obs j i \<Longrightarrow> pair_cand mode I obs B i"
            using Future tf ip pB unfolding pair_cand_def by auto
          show "(if mode = Temporal.Past then i else B) \<notin> set xs \<union> set ys" using Future unset by simp
        qed
        thus thesis using that[of B] pB by auto
      qed
      have "i \<in> set [0 ..< Suc p]" using ip by (simp; linarith)
      thus "\<exists>i \<in> set [0 ..< Suc p]. \<exists>j \<in> set [Suc p ..< Suc B]. ?op j i" using j' op' by blast
    next
      assume "\<exists>i \<in> set [0 ..< Suc p]. \<exists>j \<in> set [Suc p ..< Suc B]. ?op j i"
      then obtain i j where m: "i \<in> set [0 ..< Suc p]" "j \<in> set [Suc p ..< Suc B]" and o: "?op j i" by blast
      have "i \<le> p" using m(1) by (simp; linarith)
      moreover have "p < j" using m(2) by (simp; linarith)
      ultimately have "i \<le> p" "p < j" by simp_all
      note calculation = this o
      moreover have "p \<in> pair_chain mode j i" using calculation Future unfolding pair_chain_def by simp
      ultimately show "live_pt mode I obs (set xs) (set ys) (set zs) p" unfolding live_pt_def by blast
    qed
    thus ?thesis using Future by (simp add: Let_def B_def)
  qed
qed

lemma keep_wit_bounded:
  "keep_wit mode I obs (set xs) (set ys) (set zs) j =
     (let B = liv_bound obs (xs @ ys @ zs) j in
      if mode = Temporal.Past
      then (\<exists>i \<in> set [j ..< Suc (Suc B)]. pair_cand mode I obs j i \<and>
              (\<exists>j' \<in> set [0 ..< Suc i]. pair_open mode I obs (set xs) (set ys) (set zs) j' i))
      else (\<exists>i \<in> set [0 ..< Suc j]. pair_cand mode I obs j i \<and>
              (\<exists>j' \<in> set [i ..< Suc B]. pair_open mode I obs (set xs) (set ys) (set zs) j' i)))"
proof -
  define B where "B = liv_bound obs (xs @ ys @ zs) j"
  have jB: "j < B" using liv_bound_gt(1) unfolding B_def .
  have sB: "x < B" if "x \<in> set xs \<union> set ys \<union> set zs" for x
    using liv_bound_gt(2)[of x "xs @ ys @ zs" obs j] that unfolding B_def by auto
  have far: "approximate_ts k obs = approximate_ts k' obs" if "B \<le> k" "B \<le> k'" for k k'
    by (rule approximate_ts_beyond[OF liv_bound_gt(3) liv_bound_gt(3)])
       (use that in \<open>simp_all add: B_def\<close>)
  have unset: "k \<notin> set xs \<union> set ys" "k \<notin> set zs" if "B \<le> k" for k
    using sB that by fastforce+
  let ?op = "pair_open mode I obs (set xs) (set ys) (set zs)"
  have ko: "keep_wit mode I obs (set xs) (set ys) (set zs) j \<longleftrightarrow>
      (\<exists>i. pair_cand mode I obs j i \<and> (\<exists>j'. ?op j' i))"
    unfolding keep_wit_def live_out_def ..
  show ?thesis
  proof (cases mode)
    case Past
    have "(\<exists>i. pair_cand mode I obs j i \<and> (\<exists>j'. ?op j' i))
        \<longleftrightarrow> (\<exists>i \<in> set [j ..< Suc (Suc B)]. pair_cand mode I obs j i \<and> (\<exists>j' \<in> set [0 ..< Suc i]. ?op j' i))"
    proof
      assume "\<exists>i. pair_cand mode I obs j i \<and> (\<exists>j'. ?op j' i)"
      then obtain i j' where cd: "pair_cand mode I obs j i" and op: "?op j' i" by blast
      have ji: "j \<le> i" using cd Past unfolding pair_cand_def by simp
      have j'i: "j' \<le> i" using op Past unfolding pair_open_def pair_cand_def by simp
      show "\<exists>i \<in> set [j ..< Suc (Suc B)]. pair_cand mode I obs j i \<and> (\<exists>j' \<in> set [0 ..< Suc i]. ?op j' i)"
      proof (cases "i \<le> Suc B")
        case True
        have "i \<in> set [j ..< Suc (Suc B)]" "j' \<in> set [0 ..< Suc i]" using ji j'i True by (simp_all; linarith)+
        thus ?thesis using cd op by blast
      next
        case False
        let ?i = "Suc B"
        have cd': "pair_cand mode I obs j ?i"
        proof -
          have "tp_fails I obs j ?i = tp_fails I obs j i"
            by (rule tp_fails_same_boxes) (use far[of ?i i] False jB in auto)
          thus ?thesis using cd Past jB unfolding pair_cand_def by auto
        qed
        obtain j'' where j'': "j'' \<le> ?i" and op': "?op j'' ?i"
        proof (cases "j' \<le> B")
          case True
          have tf: "tp_fails I obs j' ?i = tp_fails I obs j' i"
            by (rule tp_fails_same_boxes) (use far[of ?i i] False True in auto)
          have "?op j' ?i"
          proof (rule pair_open_clamp[OF op])
            show "pair_chain mode j' ?i \<subseteq> pair_chain mode j' i" using Past False unfolding pair_chain_def by auto
            show "pair_cand mode I obs j' i \<Longrightarrow> pair_cand mode I obs j' ?i"
              using Past tf True unfolding pair_cand_def by auto
            show "(if mode = Temporal.Past then ?i else j') \<notin> set xs \<union> set ys" using Past unset(1)[of ?i] by simp
          qed
          thus thesis by (rule that[rotated]) (use True in simp)
        next
          case j'B: False
          show thesis
          proof (cases "j' = i")
            case True
            have tf: "tp_fails I obs ?i ?i = tp_fails I obs i i"
              by (rule tp_fails_same_boxes) (use far[of ?i i] False in auto)
            have "?op ?i ?i"
            proof (rule pair_open_clamp[OF op])
              show "pair_chain mode ?i ?i \<subseteq> pair_chain mode j' i" using Past unfolding pair_chain_def by auto
              show "pair_cand mode I obs j' i \<Longrightarrow> pair_cand mode I obs ?i ?i"
                using Past tf True unfolding pair_cand_def by auto
              show "(if mode = Temporal.Past then ?i else ?i) \<notin> set xs \<union> set ys" using unset(1)[of ?i] by simp
            qed
            thus thesis by (rule that[rotated]) simp
          next
            case False
            have tf: "tp_fails I obs B ?i = tp_fails I obs j' i"
              by (rule tp_fails_same_boxes) (use far[of ?i i] far[of B j'] \<open>\<not> i \<le> Suc B\<close> j'B False in auto)
            have "?op B ?i"
              unfolding pair_open_def
            proof (intro conjI)
              show "pair_cand mode I obs B ?i"
                using op Past tf unfolding pair_open_def pair_cand_def by auto
              show "pair_chain mode B ?i \<inter> set zs = {}" using Past sB unfolding pair_chain_def by fastforce
              show "\<not> pair_closed mode (set xs) (set ys) B ?i" using unset(1)[of ?i] unfolding pair_closed_def by auto
            qed
            thus thesis by (rule that[rotated]) simp
          qed
        qed
        have "?i \<in> set [j ..< Suc (Suc B)]" "j'' \<in> set [0 ..< Suc ?i]" using jB j'' by (simp_all; linarith)+
        thus ?thesis using cd' op' by blast
      qed
    next
      assume "\<exists>i \<in> set [j ..< Suc (Suc B)]. pair_cand mode I obs j i \<and> (\<exists>j' \<in> set [0 ..< Suc i]. ?op j' i)"
      thus "\<exists>i. pair_cand mode I obs j i \<and> (\<exists>j'. ?op j' i)" by blast
    qed
    thus ?thesis unfolding ko using Past by (simp add: Let_def B_def)
  next
    case Future
    have "(\<exists>i. pair_cand mode I obs j i \<and> (\<exists>j'. ?op j' i))
        \<longleftrightarrow> (\<exists>i \<in> set [0 ..< Suc j]. pair_cand mode I obs j i \<and> (\<exists>j' \<in> set [i ..< Suc B]. ?op j' i))"
    proof
      assume "\<exists>i. pair_cand mode I obs j i \<and> (\<exists>j'. ?op j' i)"
      then obtain i j' where cd: "pair_cand mode I obs j i" and op: "?op j' i" by blast
      have ij: "i \<le> j" using cd Future unfolding pair_cand_def by simp
      have ij': "i \<le> j'" using op Future unfolding pair_open_def pair_cand_def by simp
      obtain j'' where j'': "j'' \<in> set [i ..< Suc B]" and op': "?op j'' i"
      proof (cases "j' \<le> B")
        case True
        have "j' \<in> set [i ..< Suc B]" using ij' True by (simp; linarith)
        thus thesis using that op by blast
      next
        case False
        have tf: "tp_fails I obs i B = tp_fails I obs i j'"
          by (rule tp_fails_same_boxes) (use far[of B j'] False ij jB in auto)
        have "?op B i"
        proof (rule pair_open_clamp[OF op])
          show "pair_chain mode B i \<subseteq> pair_chain mode j' i" using Future False unfolding pair_chain_def by auto
          show "pair_cand mode I obs j' i \<Longrightarrow> pair_cand mode I obs B i"
            using Future tf ij jB unfolding pair_cand_def by auto
          show "(if mode = Temporal.Past then i else B) \<notin> set xs \<union> set ys" using Future unset(1)[of B] by simp
        qed
        moreover have "B \<in> set [i ..< Suc B]" using ij jB by (simp; linarith)
        ultimately show thesis using that by blast
      qed
      have "i \<in> set [0 ..< Suc j]" using ij by (simp; linarith)
      thus "\<exists>i \<in> set [0 ..< Suc j]. pair_cand mode I obs j i \<and> (\<exists>j' \<in> set [i ..< Suc B]. ?op j' i)"
        using cd j'' op' by blast
    next
      assume "\<exists>i \<in> set [0 ..< Suc j]. pair_cand mode I obs j i \<and> (\<exists>j' \<in> set [i ..< Suc B]. ?op j' i)"
      thus "\<exists>i. pair_cand mode I obs j i \<and> (\<exists>j'. ?op j' i)" by blast
    qed
    thus ?thesis unfolding ko using Future by (simp add: Let_def B_def)
  qed
qed

text \<open>The sets are given as lists, which is how the operators hold them: a completed set, its
  stored alpha verdicts, and the breakers formed from the two.\<close>

definition live_pt_l :: "Temporal \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> tp \<Rightarrow> bool" where
  "live_pt_l mode I obs xs ys zs = live_pt mode I obs (set xs) (set ys) (set zs)"

definition keep_wit_l :: "Temporal \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> tp \<Rightarrow> bool" where
  "keep_wit_l mode I obs xs ys zs = keep_wit mode I obs (set xs) (set ys) (set zs)"

lemma live_pt_l_code [code]:
  "live_pt_l mode I obs xs ys zs p =
     (let B = liv_bound obs (xs @ ys @ zs) p in
      if mode = Temporal.Past
      then (\<exists>j \<in> set [0 ..< p]. \<exists>i \<in> set [p ..< Suc B].
              pair_open mode I obs (set xs) (set ys) (set zs) j i)
      else (\<exists>i \<in> set [0 ..< Suc p]. \<exists>j \<in> set [Suc p ..< Suc B].
              pair_open mode I obs (set xs) (set ys) (set zs) j i))"
  unfolding live_pt_l_def by (rule live_pt_bounded)

lemma keep_wit_l_code [code]:
  "keep_wit_l mode I obs xs ys zs j =
     (let B = liv_bound obs (xs @ ys @ zs) j in
      if mode = Temporal.Past
      then (\<exists>i \<in> set [j ..< Suc (Suc B)]. pair_cand mode I obs j i \<and>
              (\<exists>j' \<in> set [0 ..< Suc i]. pair_open mode I obs (set xs) (set ys) (set zs) j' i))
      else (\<exists>i \<in> set [0 ..< Suc j]. pair_cand mode I obs j i \<and>
              (\<exists>j' \<in> set [i ..< Suc B]. pair_open mode I obs (set xs) (set ys) (set zs) j' i)))"
  unfolding keep_wit_l_def by (rule keep_wit_bounded)

lemma op_LA_code [code]:
  "op_LA I dn obs sats a = live_pt_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2))
     (filter (\<lambda>k. k \<notin> stored_alphas sats a) (tps_list (dn 1)))"
  unfolding op_LA_def live_pt_l_def set_tps_list set_filter by (simp add: set_diff_eq)

lemma op_LB_code [code]:
  "op_LB I dn obs sats a = keep_wit_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2))
     (filter (\<lambda>k. k \<notin> stored_alphas sats a) (tps_list (dn 1)))"
  unfolding op_LB_def keep_wit_l_def set_tps_list set_filter by (simp add: set_diff_eq)

lemma op_LA_fut_code [code]:
  "op_LA_fut I dn obs sats a = live_pt_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2))
     (filter (\<lambda>k. k \<notin> stored_alphas sats a) (tps_list (dn 1)))"
  unfolding op_LA_fut_def live_pt_l_def set_tps_list set_filter by (simp add: set_diff_eq)

lemma op_LB_fut_code [code]:
  "op_LB_fut I dn obs sats a = keep_wit_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2))
     (filter (\<lambda>k. k \<notin> stored_alphas sats a) (tps_list (dn 1)))"
  unfolding op_LB_fut_def keep_wit_l_def set_tps_list set_filter by (simp add: set_diff_eq)

lemma op_LB_neg_code [code]:
  "op_LB_neg mode I dn obs sats a = keep_wit_l mode I obs (tps_list (dn 1)) (tps_list (dn 2))
     (filter (\<lambda>k. k \<in> stored_alphas sats a) (tps_list (dn 1)))"
  unfolding op_LB_neg_def keep_wit_l_def set_tps_list set_filter by (simp add: Int_def)

lemma neg_LP_code [code]:
  "neg_LP mode I dn obs p = live_pt_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) [] p"
  unfolding neg_LP_def live_pt_l_def set_tps_list by simp

lemma neg_run_code [code]:
  "neg_run mode I dn obs P t = filter (\<lambda>k. k \<notin> set P \<and>
     live_pt_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) (filter (\<lambda>k. k \<in> set P) (tps_list (dn 1))) k)
     (tps_list t)"
  unfolding neg_run_def live_pt_l_def set_tps_list set_filter by (simp add: Int_def)

text \<open>The band computations hide their comprehensions under a case and a let, out of reach
  of the preprocessor's comprehension translation, so both get explicit filter equations.\<close>

lemma qual_band_code [code]:
  "qual_band I obs j r = (case r of Ranges.Empty \<Rightarrow> Ranges.Empty
     | Ranges.Range a b \<Rightarrow>
        (case List.find (\<lambda>i. tp_qualifies I obs j i) [max a j ..< Suc b] of
           None \<Rightarrow> Ranges.Empty
         | Some lo \<Rightarrow>
            Ranges.Range lo
              (the (List.find (\<lambda>i. tp_qualifies I obs j i) (rev [max a j ..< Suc b])))))"
proof (cases r)
  case Empty thus ?thesis by (simp add: qual_band_def)
next
  case (Range a b)
  let ?P = "\<lambda>i. tp_qualifies I obs j i"
  let ?Q = "{i \<in> {max a j..b}. ?P i}"
  have seteq: "{i \<in> {max a j..<Suc b}. ?P i} = ?Q" by auto
  show ?thesis
  proof (cases "List.find ?P [max a j ..< Suc b]")
    case None
    hence "?Q = {}" using find_upt_NoneD[of ?P "max a j" "Suc b"] seteq by simp
    thus ?thesis using Range None by (simp add: qual_band_def Let_def)
  next
    case (Some lo)
    have loQ: "lo \<in> ?Q" and lomin: "lo = Min ?Q"
      using find_upt_SomeD[OF Some] seteq by simp_all
    have Qne: "?Q \<noteq> {}" using loQ by auto
    have lobnd: "max a j \<le> lo" "lo \<le> b" using loQ by auto
    have "List.find ?P (rev [max a j ..< Suc b]) \<noteq> None"
    proof
      assume N: "List.find ?P (rev [max a j ..< Suc b]) = None"
      have "lo \<in> set (rev [max a j ..< Suc b])" using lobnd by auto
      hence "\<not> ?P lo" using N unfolding find_None_iff by blast
      thus False using loQ by auto
    qed
    then obtain hi where revf: "List.find ?P (rev [max a j ..< Suc b]) = Some hi"
      by (cases "List.find ?P (rev [max a j ..< Suc b])") auto
    have himax: "hi = Max ?Q"
      using find_rev_upt_SomeD[OF revf] seteq by simp
    show ?thesis using Range Some revf lomin himax Qne lobnd
      by (auto simp add: qual_band_def Let_def)
  qed
qed

lemma qual_band_fut_code [code]:
  "qual_band_fut I obs j r = (case r of Ranges.Empty \<Rightarrow> Ranges.Empty
     | Ranges.Range a b \<Rightarrow>
        (case List.find (\<lambda>i. tp_qualifies I obs i j) [a ..< Suc (min b j)] of
           None \<Rightarrow> Ranges.Empty
         | Some lo \<Rightarrow>
            Ranges.Range lo
              (the (List.find (\<lambda>i. tp_qualifies I obs i j) (rev [a ..< Suc (min b j)])))))"
proof (cases r)
  case Empty thus ?thesis by (simp add: qual_band_fut_def)
next
  case (Range a b)
  let ?P = "\<lambda>i. tp_qualifies I obs i j"
  let ?Q = "{i \<in> {a..min b j}. ?P i}"
  have seteq: "{i \<in> {a..<Suc (min b j)}. ?P i} = ?Q" by auto
  show ?thesis
  proof (cases "List.find ?P [a ..< Suc (min b j)]")
    case None
    hence "?Q = {}" using find_upt_NoneD[of ?P a "Suc (min b j)"] seteq by simp
    thus ?thesis using Range None by (simp add: qual_band_fut_def Let_def)
  next
    case (Some lo)
    have loQ: "lo \<in> ?Q" and lomin: "lo = Min ?Q"
      using find_upt_SomeD[OF Some] seteq
      by (auto simp: less_Suc_eq_le min.bounded_iff)
    have Qne: "?Q \<noteq> {}" using loQ by auto
    have lobnd: "a \<le> lo" "lo \<le> b" "lo \<le> j" using loQ by auto
    have "List.find ?P (rev [a ..< Suc (min b j)]) \<noteq> None"
    proof
      assume N: "List.find ?P (rev [a ..< Suc (min b j)]) = None"
      have "lo \<in> set (rev [a ..< Suc (min b j)])" using lobnd by auto
      hence "\<not> ?P lo" using N unfolding find_None_iff by blast
      thus False using loQ by auto
    qed
    then obtain hi where revf: "List.find ?P (rev [a ..< Suc (min b j)]) = Some hi"
      by (cases "List.find ?P (rev [a ..< Suc (min b j)])") auto
    have himax: "hi = Max ?Q"
      using find_rev_upt_SomeD[OF revf] seteq by simp
    show ?thesis using Range Some revf lomin himax Qne lobnd
      by (auto simp add: qual_band_fut_def Let_def)
  qed
qed

text \<open>\<^const>\<open>wm_until_op\<close> is an Inf over a comprehension.  Its least witness is found
  by scanning up to the horizon, below which a well-formed observation sequence always has one,
  since the trailing piece has an infinite upper bound and satisfies the test outright.  The
  scan bound does not enter the correctness of a found witness, only the reachability of the
  fallback, which aborts.\<close>

lemma wm_until_op_code [code]:
  "wm_until_op I obs m_in =
     (case List.find
        (\<lambda>i. \<forall>l \<in> set [0 ..< m_in].
           enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I)
        [0 ..< Suc (Suc (fold max (map obs_end obs) 0))] of
        Some i \<Rightarrow> i
      | None \<Rightarrow> Code.abort (STR ''wm_until_op: no witness below the horizon'')
                  (\<lambda>_. wm_until_op I obs m_in))"
proof -
  define Pb where
    "Pb = (\<lambda>i. \<forall>l \<in> set [0 ..< m_in].
       enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I)"
  define B where "B = Suc (Suc (fold max (map obs_end obs) 0))"
  have PP: "\<And>i. Pb i \<longleftrightarrow>
      (\<forall>l < m_in. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I)"
    unfolding Pb_def by auto
  show ?thesis
  proof (cases "List.find Pb [0 ..< B]")
    case (Some i)
    then obtain k where k: "k < length [0 ..< B]" and pk: "Pb ([0 ..< B] ! k)"
        and ik: "i = [0 ..< B] ! k" and mink: "\<forall>j < k. \<not> Pb ([0 ..< B] ! j)"
      unfolding find_Some_iff by blast
    have iB: "i = k" using k ik by simp
    have pi: "Pb i" using pk ik by simp
    have mini: "\<And>j. j < i \<Longrightarrow> \<not> Pb j"
    proof -
      fix j assume ji: "j < i"
      hence "j < k" using iB by simp
      thus "\<not> Pb j" using mink k by (metis add_lessD1 diff_zero length_upt nth_upt
        order_less_trans plus_nat.add_0)
    qed
    have "Inf {x. Pb x} = i"
      unfolding Inf_nat_def
    proof (rule Least_equality)
      show "i \<in> {x. Pb x}" using pi by simp
    next
      fix y assume "y \<in> {x. Pb x}"
      thus "i \<le> y" using mini by (metis CollectD linorder_not_le)
    qed
    thus ?thesis
      unfolding wm_until_op_def using Some
      by (simp add: PP[symmetric] Pb_def B_def)
  next
    case None
    thus ?thesis by (simp add: Pb_def B_def)
  qed
qed

lemma newly_special_code [code]:
  "newly_special past c t =
     Set.filter (\<lambda>i. special_ok past (tps_insert c t) i \<and> \<not> special_ok past t i)
       (set [c - 1 ..< Suc (Suc c)])"
  using newly_special_bound[of past c t]
  unfolding newly_special_def by (auto simp: atLeastLessThanSuc_atLeastAtMost)

section \<open>The monitor, executed\<close>

definition payoff_out_A :: "event_data output list" where
  "payoff_out_A = fst (steps (build (phiA (STR ''p'') (STR ''q''))) (evsW (STR ''p'')))"

definition payoff_out_C :: "event_data output list" where
  "payoff_out_C = fst (steps (build (phiC (STR ''p'') (STR ''q''))) (evsW (STR ''p'')))"

value "payoff_out_A"
value "payoff_out_C"

lemma payoff_executes_antijoin: "oVal 4 [EInt 7] \<in> set payoff_out_A"
  by eval

lemma payoff_executes_negsince: "oVal 5 [EInt 7] \<in> set payoff_out_C"
  by eval

definition payoff_out_C_unb :: "event_data output list" where
  "payoff_out_C_unb =
     fst (steps (build (NegSince (SQ (STR ''q'')) (interval 1 \<infinity>)
                          (Pred (STR ''p'') [Formula.Var 0])))
            (evsW (STR ''p'')))"

value "payoff_out_C_unb"

section \<open>Experiments\<close>

definition simple_since_overlap :: "tra" where
  "simple_since_overlap = Since (Pred STR ''a'' [Formula.Var 0] ) (interval 0 5) (Pred STR ''b'' [Formula.Var 0, Formula.Var 1])"
value "fst (steps (build simple_since_overlap)
[
 pinput.pTS 0 0,
 pinput.pTS 1 1,
 pinput.pTS 2 2,
 pinput.pTS 3 3,
 pinput.pTS 4 4,
 pinput.pVal STR ''a'' 2 (map EInt [4]),
 pinput.pVal STR ''a'' 0 (map EInt [4]),
 pinput.pVal STR ''a'' 1 (map EInt [4]),
 pinput.pVal STR ''b'' 1 (map EInt [4,5]),
 pinput.pVal STR ''a'' 3 (map EInt [4]),
 pinput.pVal STR ''b'' 0 (map EInt [4,5])
])"

end
