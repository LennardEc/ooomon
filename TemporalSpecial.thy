theory TemporalSpecial
imports
  Temporal
begin

text \<open>Prev/Next: SINGLETON temporal operators, bespoke (no Sats/band machinery).  A \<beta>-verdict at
  tp certifies exactly ONE candidate verdict at the adjacent target (Past/Prev: tp+1; Future/Next:
  tp-1), gated by CERTAIN interval membership of the adjacent timestamp pair \<dash> the
  \<forall>-refinements reading of \<open>ooomon (Prev/Next)\<close>, operationally @{const tp_qualifies} on the
  pair (k, k+1) where k = min(anchor, target).  Emission is EAGER and OUT-OF-ORDER: the Val branch
  emits immediately when current knowledge suffices; otherwise the anchor PARKS and every TS
  refinement re-checks all parked anchors (a TS at any tp can tighten the neighbours' bounds).
  Certainly-violated anchors simply stay parked (output-equivalent to dropping) until GC.  The
  watermark is used ONLY for GC + the Adv pass-through: below the emitted watermark timestamps are
  exact, so parked anchors with a sub-watermark target are already decided and can be dropped
  (Prev emits Adv f' = wm \<beta> pass-through; Next emits Adv (f'-1), monus guard for the nat edge).
  Future tp = 0 has no target (verdict tp-1 does not exist) and is ignored.\<close>

definition special_target :: "Temporal \<Rightarrow> tp \<Rightarrow> tp" where
  "special_target mode tp = (if mode = Temporal.Past then tp + 1 else tp - 1)"

definition special_certain :: "Temporal \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> bool" where
  "special_certain mode I obs tp =
     (if mode = Temporal.Past then tp_qualifies I obs tp (tp + 1) else tp_qualifies I obs (tp - 1) tp)"

primcorec special_op :: "Temporal \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) list \<Rightarrow> 'a unary_operator" where
  "special_op mode f I obs pend = Op (\<lambda>i. case i of
     input.Val k tp v \<Rightarrow>
       (if mode = Temporal.Future \<and> tp = 0 then ([], special_op mode f I obs pend)
        else if special_certain mode I obs tp
        then ([output.Val (special_target mode tp) v], special_op mode f I obs pend)
        else ([], special_op mode f I obs (pend @ [(v, tp)])))
   | input.TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs;
            (fired, pend') = List.partition (\<lambda>(v, tp). special_certain mode I obs' tp) pend
        in (map (\<lambda>(v, tp). output.Val (special_target mode tp) v) fired, special_op mode f I obs' pend'))
   | input.Adv k i \<Rightarrow>
       (let f' = i;
            pend' = filter (\<lambda>(v, tp). \<not> special_target mode tp < (if mode = Temporal.Past then f' else f' - 1)) pend
        in ((if mode = Temporal.Past
             then (if f < f' then [output.Adv f'] else [])
             else (if f - 1 < f' - 1 then [output.Adv (f' - 1)] else [])), special_op mode f' I obs pend')))"

abbreviation prev_op :: "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) list \<Rightarrow> 'a unary_operator" where
  "prev_op \<equiv> special_op Temporal.Past"

abbreviation next_op :: "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) list \<Rightarrow> 'a unary_operator" where
  "next_op \<equiv> special_op Temporal.Future"


text \<open>=== Invariant / spec layer for the singleton operators ===\<close>

lemma fv_tra_Prev[simp]: "fv_tra (Prev I \<beta>) = fv_tra \<beta>"
  by (simp add: fv_tra_def)

lemma fv_tra_Next[simp]: "fv_tra (Next I \<beta>) = fv_tra \<beta>"
  by (simp add: fv_tra_def)

definition special_W :: "Temporal \<Rightarrow> nat \<Rightarrow> nat" where
  "special_W mode wmi = (if mode = Temporal.Past then wmi else wmi - 1)"

definition special_emitted :: "Temporal \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "special_emitted mode I obs A =
     {(w, special_target mode j) | w j. (w, j) \<in> A \<and> special_certain mode I obs j \<and> \<not> (mode = Temporal.Future \<and> j = 0)}"

lemma special_emitted_Un:
  "special_emitted mode I obs (A \<union> B) = special_emitted mode I obs A \<union> special_emitted mode I obs B"
  by (auto simp: special_emitted_def)

lemma special_emitted_insert:
  "special_emitted mode I obs (insert (w, j) A)
   = (if special_certain mode I obs j \<and> \<not> (mode = Temporal.Future \<and> j = 0)
      then insert (w, special_target mode j) (special_emitted mode I obs A)
      else special_emitted mode I obs A)"
  by (auto simp: special_emitted_def)

lemma special_target_inj:
  "special_target mode j = special_target mode j' \<Longrightarrow> \<not> (mode = Temporal.Future \<and> j = 0) \<Longrightarrow> \<not> (mode = Temporal.Future \<and> j' = 0) \<Longrightarrow> j = j'"
  by (cases mode) (auto simp: special_target_def)

lemma special_certain_obs_mono:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and c:      "special_certain mode I obs j"
  shows "special_certain mode I (insert_into_obsseq tp ts obs) j"
  using c approximation_obs_mono[OF wfobs notlit tslo tshi]
  by (auto simp: special_certain_def split: if_splits)

lemma special_certain_insert_det:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and ex:     "\<And>p. p < b \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
      and jb:     "(if mode = Temporal.Past then j + 1 else j) < b"
  shows "special_certain mode I (insert_into_obsseq tp ts obs) j = special_certain mode I obs j"
proof (cases "mode = Temporal.Past")
  case True
  have e1: "approximate_ts j (insert_into_obsseq tp ts obs) = approximate_ts j obs"
    using approximate_ts_insert_exact[OF wfobs notlit tslo tshi ex[of j]] jb True by auto
  have e2: "approximate_ts (j + 1) (insert_into_obsseq tp ts obs) = approximate_ts (j + 1) obs"
    using approximate_ts_insert_exact[OF wfobs notlit tslo tshi ex[of "j + 1"]] jb True by auto
  show ?thesis using True e1 e2 special_certain_def tp_qualifies_def by presburger
next
  case False
  have e1: "approximate_ts (j - 1) (insert_into_obsseq tp ts obs) = approximate_ts (j - 1) obs"
    using approximate_ts_insert_exact[OF wfobs notlit tslo tshi ex[of "j - 1"]] jb False by auto
  have e2: "approximate_ts j (insert_into_obsseq tp ts obs) = approximate_ts j obs"
    using approximate_ts_insert_exact[OF wfobs notlit tslo tshi ex[of j]] jb False by auto
  show ?thesis using False e1 e2 special_certain_def tp_qualifies_def by presburger
qed

text \<open>The spec bridges: under \<open>obs_reflects_trace\<close> the Prev/Next verdict sets are exactly the
  emitted-image of the subformula verdicts through the certainty gate.\<close>

lemma oooverdicts_Prev_qualifies:
  assumes refl: "obs_reflects_trace \<pi> obs"
  shows "oooverdicts \<pi> (Prev I \<beta>) = special_emitted Temporal.Past I obs (oooverdicts \<pi> \<beta>)"
proof -
  have win: "\<And>j. tp_qualifies I obs j (Suc j) \<longleftrightarrow>
     (\<forall>\<tau> \<tau>'. ooolower \<pi> (Suc j) \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> (Suc j) \<longrightarrow>
             ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I)"
    by (rule tp_qualifies_window[OF refl])
  show ?thesis
  proof (rule set_eqI, clarify)
    fix w i
    show "((w, i) \<in> oooverdicts \<pi> (Prev I \<beta>)) = ((w, i) \<in> special_emitted Temporal.Past I obs (oooverdicts \<pi> \<beta>))"
    proof
      assume "(w, i) \<in> oooverdicts \<pi> (Prev I \<beta>)"
      then obtain v where wv: "w = map (the o v) (fv_tra \<beta>)" and dm: "FV_tra \<beta> \<subseteq> dom v"
        and mon: "ooomon \<pi> v i (Prev I \<beta>)"
        by (auto simp: oooverdicts_def)
      obtain j where ij: "i = Suc j" using mon by (cases i) auto
      have monj: "ooomon \<pi> v j \<beta>"
        and tw: "(\<forall>\<tau> \<tau>'. ooolower \<pi> (Suc j) \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> (Suc j) \<longrightarrow>
             ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I)"
        using mon ij by auto
      have b: "(w, j) \<in> oooverdicts \<pi> \<beta>" using wv dm monj by (auto simp: oooverdicts_def)
      have c: "special_certain Temporal.Past I obs j"
        using tw win[of j] by (simp add: special_certain_def)
      show "(w, i) \<in> special_emitted Temporal.Past I obs (oooverdicts \<pi> \<beta>)"
        unfolding special_emitted_def special_target_def using b c ij
        by (auto intro!: exI[of _ w] exI[of _ j])
    next
      assume "(w, i) \<in> special_emitted Temporal.Past I obs (oooverdicts \<pi> \<beta>)"
      then obtain j where wj: "(w, j) \<in> oooverdicts \<pi> \<beta>" and c: "special_certain Temporal.Past I obs j"
        and ij: "i = j + 1"
        by (auto simp: special_emitted_def special_target_def)
      from wj obtain v where wv: "w = map (the o v) (fv_tra \<beta>)" and dm: "FV_tra \<beta> \<subseteq> dom v"
        and mon: "ooomon \<pi> v j \<beta>" by (auto simp: oooverdicts_def)
      have tw: "(\<forall>\<tau> \<tau>'. ooolower \<pi> (Suc j) \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> (Suc j) \<longrightarrow>
             ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I)"
        using c win[of j] by (simp add: special_certain_def)
      have "ooomon \<pi> v i (Prev I \<beta>)" using mon tw ij by simp
      thus "(w, i) \<in> oooverdicts \<pi> (Prev I \<beta>)"
        using wv dm by (auto simp: oooverdicts_def)
    qed
  qed
qed

lemma oooverdicts_Next_qualifies:
  assumes refl: "obs_reflects_trace \<pi> obs"
  shows "oooverdicts \<pi> (Next I \<beta>) = special_emitted Temporal.Future I obs (oooverdicts \<pi> \<beta>)"
proof -
  have win: "\<And>i. tp_qualifies I obs i (Suc i) \<longleftrightarrow>
     (\<forall>\<tau> \<tau>'. ooolower \<pi> (Suc i) \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> (Suc i) \<longrightarrow>
             ooolower \<pi> i \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> i \<longrightarrow> mem (\<tau> - \<tau>') I)"
    by (rule tp_qualifies_window[OF refl])
  have swap: "\<And>i. (\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow>
             ooolower \<pi> (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> (Suc i) \<longrightarrow> mem (\<tau>' - \<tau>) I)
     \<longleftrightarrow> (\<forall>\<tau> \<tau>'. ooolower \<pi> (Suc i) \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> (Suc i) \<longrightarrow>
             ooolower \<pi> i \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> i \<longrightarrow> mem (\<tau> - \<tau>') I)"
    by blast
  show ?thesis
  proof (rule set_eqI, clarify)
    fix w i
    show "((w, i) \<in> oooverdicts \<pi> (Next I \<beta>)) = ((w, i) \<in> special_emitted Temporal.Future I obs (oooverdicts \<pi> \<beta>))"
    proof
      assume "(w, i) \<in> oooverdicts \<pi> (Next I \<beta>)"
      then obtain v where wv: "w = map (the o v) (fv_tra \<beta>)" and dm: "FV_tra \<beta> \<subseteq> dom v"
        and mon: "ooomon \<pi> v (Suc i) \<beta>"
        and tw: "(\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow>
             ooolower \<pi> (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> (Suc i) \<longrightarrow> mem (\<tau>' - \<tau>) I)"
        by (auto simp: oooverdicts_def)
      have b: "(w, Suc i) \<in> oooverdicts \<pi> \<beta>" using wv dm mon by (auto simp: oooverdicts_def)
      have c: "special_certain Temporal.Future I obs (Suc i)"
        using tw win[of i] swap[of i] by (simp add: special_certain_def)
      show "(w, i) \<in> special_emitted Temporal.Future I obs (oooverdicts \<pi> \<beta>)"
        unfolding special_emitted_def special_target_def using b c
        by (auto intro!: exI[of _ w] exI[of _ "Suc i"])
    next
      assume "(w, i) \<in> special_emitted Temporal.Future I obs (oooverdicts \<pi> \<beta>)"
      then obtain j where wj: "(w, j) \<in> oooverdicts \<pi> \<beta>" and c: "special_certain Temporal.Future I obs j"
        and j0: "j \<noteq> 0" and ij: "i = j - 1"
        by (auto simp: special_emitted_def special_target_def)
      obtain i' where ji: "j = Suc i'" using j0 by (cases j) auto
      have ii: "i = i'" using ij ji by simp
      from wj obtain v where wv: "w = map (the o v) (fv_tra \<beta>)" and dm: "FV_tra \<beta> \<subseteq> dom v"
        and mon: "ooomon \<pi> v j \<beta>" by (auto simp: oooverdicts_def)
      have tw: "(\<forall>\<tau> \<tau>'. ooolower \<pi> i' \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i' \<longrightarrow>
             ooolower \<pi> (Suc i') \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> (Suc i') \<longrightarrow> mem (\<tau>' - \<tau>) I)"
        using c ji win[of i'] swap[of i'] by (simp add: special_certain_def)
      have "ooomon \<pi> v i (Next I \<beta>)" using mon tw ji ii by simp
      thus "(w, i) \<in> oooverdicts \<pi> (Next I \<beta>)"
        using wv dm by (auto simp: oooverdicts_def)
    qed
  qed
qed

text \<open>Instant-level invariant: the pend buffer holds exactly the received-but-undecided anchors
  whose target has not been finalized; trace-level ties the operator state to the prefix.\<close>

definition wf_speciali :: "Temporal \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) list \<Rightarrow> bool" where
  "wf_speciali mode wmi ooov I obs pend \<longleftrightarrow>
     wf_obs_seq obs \<and>
     set pend = {(w, j). (w, j) \<in> ooov \<and> \<not> special_certain mode I obs j \<and>
                         \<not> (mode = Temporal.Future \<and> j = 0) \<and> special_W mode wmi \<le> special_target mode j}"

definition wf_special :: "(Formula.name \<times> event_data list) oootrace \<Rightarrow> Temporal \<Rightarrow> tra \<Rightarrow> Interval.\<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> (event_data list \<times> tp) list \<Rightarrow> bool" where
  "wf_special \<pi> mode \<beta> I f obs pend \<longleftrightarrow>
     f = wm \<pi> \<beta> \<and>
     (\<forall>k t. ooo\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t)) \<and>
     (\<forall>k t. find (inside_tp k) obs = Some (Literal k t) \<longrightarrow> ooo\<tau> \<pi> k = Some t) \<and>
     (\<forall>k. approximate_ts k obs = oooTsInterval \<pi> k) \<and>
     wf_speciali mode (wm \<pi> \<beta>) (oooverdicts \<pi> \<beta>) I obs pend"

lemma wf_special_imp_obs_reflects:
  "wf_special \<pi> mode \<beta> I f obs pend \<Longrightarrow> obs_reflects_trace \<pi> obs"
  unfolding wf_special_def obs_reflects_trace_def by blast

lemma wf_special_init:
  "wf_special oooempty mode \<beta> I 0 [InfInterval 0 0] []"
proof -
  have wfobs0: "wf_obs_seq [InfInterval 0 0]" by simp
  have len0: "ooolength oooempty = 0" by transfer simp
  have low0: "ooolower oooempty k = 0" for k
  proof -
    have "ooo\<tau> oooempty ` {x. x \<le> k} = {None}" by (auto simp: image_iff)
    hence e: "Option.these (ooo\<tau> oooempty ` {x. x \<le> k}) = {}" by (auto simp: Option.these_def)
    show ?thesis unfolding ooolower_def e by simp
  qed
  have up0: "oooupper oooempty k = \<infinity>" for k
    by (auto simp: oooupper_def len0 Option.these_def)
  have tsint: "approximate_ts k [InfInterval 0 0] = oooTsInterval oooempty k" for k
    by (simp add: approximate_ts_def oooTsInterval_def low0 up0)
  show ?thesis
    unfolding wf_special_def wf_speciali_def
    by (auto simp: wfobs0 tsint)
qed

text \<open>Generic unary composition step (keeps the TS-prefix contribution — the special operators are
  TS-stateful, unlike exists/filtereq).\<close>

lemma step_comp_op_1_gen:
  "step (comp_op (\<lambda>k::1. N) P) input =
   (let (vsi, P') = steps P (ii input);
        (vs', P'') = steps P' (map (oi 0) (fst (step N input)))
    in (vsi @ vs', comp_op (\<lambda>k. snd (step N input)) P''))"
  by (cases input) (simp_all add: fun_upd_1 enum_1 steps_Cons Let_def split_beta)

text \<open>=== Per-input step lemmas + the child-output feed lemma ===\<close>

lemma special_W_mono: "wmi \<le> wmi' \<Longrightarrow> special_W mode wmi \<le> special_W mode wmi'"
  by (simp add: special_W_def diff_le_mono)

lemma finite_Advs: "finite {i. output.Adv i \<in> set (outs :: 'a output list)}"
  by (rule finite_subset[of _ "output.tp_of ` set outs"]) force+

lemma valid_Adv_compose:
  assumes A: "valid_Adv A m' m''" and mm: "m \<le> m'" and mm': "m' \<le> m''"
      and B: "B = (if m < m' then {m'} else {})"
  shows "valid_Adv (B \<union> A) m m''"
  using A mm mm' unfolding valid_Adv_def B by (cases "m < m'") auto

lemma special_op_step_Val:
  assumes wf: "wf_speciali mode wmi ooov I obs pend"
      and le: "wmi \<le> j"
      and step: "step (special_op mode wmi I obs pend) (input.Val k j w) = (out, M)"
  shows "\<exists>pend'. M = special_op mode wmi I obs pend' \<and>
     wf_speciali mode wmi (insert (w, j) ooov) I obs pend' \<and>
     out = (if special_certain mode I obs j \<and> \<not> (mode = Temporal.Future \<and> j = 0)
            then [output.Val (special_target mode j) w] else [])"
proof (cases "mode = Temporal.Future \<and> j = 0")
  case True
  have om: "out = []" "M = special_op mode wmi I obs pend" using step True by auto
  have wf': "wf_speciali mode wmi (insert (w, j) ooov) I obs pend"
    using wf True unfolding wf_speciali_def by auto
  show ?thesis using om wf' True by auto
next
  case ntz: False
  show ?thesis
  proof (cases "special_certain mode I obs j")
    case True
    have om: "out = [output.Val (special_target mode j) w]" "M = special_op mode wmi I obs pend"
      using step ntz True by auto
    have wf': "wf_speciali mode wmi (insert (w, j) ooov) I obs pend"
      using wf True unfolding wf_speciali_def by auto
    show ?thesis using om wf' ntz True by auto
  next
    case nc: False
    have om: "out = []" "M = special_op mode wmi I obs (pend @ [(w, j)])"
      using step ntz nc by auto
    have Wt: "special_W mode wmi \<le> special_target mode j"
      using le by (cases mode) (auto simp: special_W_def special_target_def diff_le_mono)
    have wf': "wf_speciali mode wmi (insert (w, j) ooov) I obs (pend @ [(w, j)])"
      using wf nc ntz Wt unfolding wf_speciali_def by auto
    show ?thesis using om wf' nc by auto
  qed
qed

lemma special_op_step_Adv:
  assumes wf: "wf_speciali mode wmi ooov I obs pend"
      and lt: "wmi < i"
      and step: "step (special_op mode wmi I obs pend) (input.Adv k i) = (out, M)"
  shows "\<exists>pend'. M = special_op mode i I obs pend' \<and>
     wf_speciali mode i ooov I obs pend' \<and>
     out = (if special_W mode wmi < special_W mode i then [output.Adv (special_W mode i)] else [])"
proof -
  define pend' where "pend' = filter (\<lambda>(v, tp). \<not> special_target mode tp < (if mode = Temporal.Past then i else i - 1)) pend"
  have om: "M = special_op mode i I obs pend'"
    and oo: "out = (if mode = Temporal.Past
             then (if wmi < i then [output.Adv i] else [])
             else (if wmi - 1 < i - 1 then [output.Adv (i - 1)] else []))"
    using step by (auto simp: Let_def pend'_def)
  have oo': "out = (if special_W mode wmi < special_W mode i then [output.Adv (special_W mode i)] else [])"
    using oo lt by (cases mode) (auto simp: special_W_def)
  have WW: "special_W mode wmi \<le> special_W mode i" by (rule special_W_mono[OF less_imp_le[OF lt]])
  have wf': "wf_speciali mode i ooov I obs pend'"
    using wf WW unfolding wf_speciali_def pend'_def
    by (auto simp: special_W_def)
  show ?thesis using om oo' wf' by auto
qed

lemma special_op_step_TS:
  assumes wf: "wf_speciali mode wmi ooov I obs pend"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
      and tshi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and ex: "\<And>p. p < wmi \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
      and step: "step (special_op mode wmi I obs pend) (input.TS tp t) = (out, M)"
  shows "\<exists>pend'. M = special_op mode wmi I (insert_into_obsseq tp t obs) pend' \<and>
     wf_speciali mode wmi ooov I (insert_into_obsseq tp t obs) pend' \<and>
     {(w, i). output.Val i w \<in> set out} = special_emitted mode I (insert_into_obsseq tp t obs) ooov - special_emitted mode I obs ooov \<and>
     (\<forall>x \<in> set out. \<exists>i w. x = output.Val i w) \<and>
     (\<forall>i w. output.Val i w \<in> set out \<longrightarrow> special_W mode wmi \<le> i \<and> (\<exists>j. (w, j) \<in> ooov))"
proof -
  let ?obs' = "insert_into_obsseq tp t obs"
  have wfobs: "wf_obs_seq obs" using wf by (simp add: wf_speciali_def)
  have wfobs': "wf_obs_seq ?obs'" by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  define fired where "fired = fst (List.partition (\<lambda>(v, tp'). special_certain mode I ?obs' tp') pend)"
  define pend' where "pend' = snd (List.partition (\<lambda>(v, tp'). special_certain mode I ?obs' tp') pend)"
  have om: "M = special_op mode wmi I ?obs' pend'"
    and oo: "out = map (\<lambda>(v, tp'). output.Val (special_target mode tp') v) fired"
    using step by (auto simp: Let_def split_beta fired_def pend'_def)
  have fset: "set fired = {x \<in> set pend. (\<lambda>(v, tp'). special_certain mode I ?obs' tp') x}"
    and pset'': "set pend' = {x \<in> set pend. \<not> (\<lambda>(v, tp'). special_certain mode I ?obs' tp') x}"
    by (auto simp: fired_def pend'_def o_def)
  have pset: "set pend = {(w, j). (w, j) \<in> ooov \<and> \<not> special_certain mode I obs j \<and>
                         \<not> (mode = Temporal.Future \<and> j = 0) \<and> special_W mode wmi \<le> special_target mode j}"
    using wf by (simp add: wf_speciali_def)
  have mono: "\<And>j. special_certain mode I obs j \<Longrightarrow> special_certain mode I ?obs' j"
    by (rule special_certain_obs_mono[OF wfobs notlit tslo tshi])
  have wf': "wf_speciali mode wmi ooov I ?obs' pend'"
    unfolding wf_speciali_def
  proof (intro conjI)
    show "wf_obs_seq ?obs'" by (rule wfobs')
    show "set pend' = {(w, j). (w, j) \<in> ooov \<and> \<not> special_certain mode I ?obs' j \<and>
                         \<not> (mode = Temporal.Future \<and> j = 0) \<and> special_W mode wmi \<le> special_target mode j}"
      unfolding pset'' using pset mono by auto
  qed
  have dec: "\<And>j. \<not> special_W mode wmi \<le> special_target mode j \<Longrightarrow> \<not> (mode = Temporal.Future \<and> j = 0) \<Longrightarrow>
              special_certain mode I ?obs' j = special_certain mode I obs j"
  proof -
    fix j assume low: "\<not> special_W mode wmi \<le> special_target mode j" and ntz: "\<not> (mode = Temporal.Future \<and> j = 0)"
    have jb: "(if mode = Temporal.Past then j + 1 else j) < wmi"
    proof (cases "mode = Temporal.Past")
      case True thus ?thesis using low by (simp add: special_W_def special_target_def)
    next
      case False
      have "j - 1 < wmi - 1" using low False by (simp add: special_W_def special_target_def)
      hence "j < wmi" using ntz False by (cases j) auto
      thus ?thesis using False by simp
    qed
    show "special_certain mode I ?obs' j = special_certain mode I obs j"
      by (rule special_certain_insert_det[OF wfobs notlit tslo tshi ex jb])
  qed
  have vout: "{(w, i). output.Val i w \<in> set out}
      = special_emitted mode I ?obs' ooov - special_emitted mode I obs ooov"
  proof (rule set_eqI, clarify)
    fix w i
    show "((w, i) \<in> {(w, i). output.Val i w \<in> set out}) =
          ((w, i) \<in> special_emitted mode I ?obs' ooov - special_emitted mode I obs ooov)"
    proof
      assume "(w, i) \<in> {(w, i). output.Val i w \<in> set out}"
      then obtain j where fj: "(w, j) \<in> set fired" and ij: "i = special_target mode j"
        using oo by auto
      have inp: "(w, j) \<in> set pend" and c': "special_certain mode I ?obs' j"
        using fj unfolding fset by auto
      have inv: "(w, j) \<in> ooov" and nc: "\<not> special_certain mode I obs j"
        and ntz: "\<not> (mode = Temporal.Future \<and> j = 0)"
        using inp pset by auto
      have inE': "(w, i) \<in> special_emitted mode I ?obs' ooov"
        unfolding special_emitted_def ij using inv c' ntz by blast
      have ninE: "(w, i) \<notin> special_emitted mode I obs ooov"
      proof
        assume "(w, i) \<in> special_emitted mode I obs ooov"
        then obtain j' where "(w, j') \<in> ooov" and cj': "special_certain mode I obs j'"
          and ntz': "\<not> (mode = Temporal.Future \<and> j' = 0)" and ij': "i = special_target mode j'"
          by (auto simp: special_emitted_def)
        have "j' = j" using special_target_inj ij ij' ntz ntz' by auto
        thus False using cj' nc by simp
      qed
      show "(w, i) \<in> special_emitted mode I ?obs' ooov - special_emitted mode I obs ooov"
        using inE' ninE by blast
    next
      assume "(w, i) \<in> special_emitted mode I ?obs' ooov - special_emitted mode I obs ooov"
      then obtain j where inv: "(w, j) \<in> ooov" and c': "special_certain mode I ?obs' j"
        and ntz: "\<not> (mode = Temporal.Future \<and> j = 0)" and ij: "i = special_target mode j"
        and ninE: "(w, i) \<notin> special_emitted mode I obs ooov"
        by (auto simp: special_emitted_def)
      have nc: "\<not> special_certain mode I obs j"
      proof
        assume "special_certain mode I obs j"
        hence "(w, i) \<in> special_emitted mode I obs ooov"
          unfolding special_emitted_def ij using inv ntz by blast
        thus False using ninE by simp
      qed
      have alive: "special_W mode wmi \<le> special_target mode j"
        using dec[OF _ ntz] c' nc by force
      have "(w, j) \<in> set pend" using pset inv nc ntz alive by auto
      hence "(w, j) \<in> set fired" unfolding fset using c' by auto
      thus "(w, i) \<in> {(w, i). output.Val i w \<in> set out}" using oo ij by force
    qed
  qed
  have shape: "\<forall>x \<in> set out. \<exists>i w. x = output.Val i w" using oo by auto
  have bounds: "\<forall>i w. output.Val i w \<in> set out \<longrightarrow> special_W mode wmi \<le> i \<and> (\<exists>j. (w, j) \<in> ooov)"
  proof (intro allI impI)
    fix i w assume "output.Val i w \<in> set out"
    then obtain j where fj: "(w, j) \<in> set fired" and ij: "i = special_target mode j" using oo by auto
    have "(w, j) \<in> set pend" using fj unfolding fset by auto
    thus "special_W mode wmi \<le> i \<and> (\<exists>j. (w, j) \<in> ooov)" using pset ij by auto
  qed
  show ?thesis using om wf' vout shape bounds by blast
qed

lemma special_op_steps:
  "wf_speciali mode wmi ooov I obs pend \<Longrightarrow>
   valid_outputs wmi n outs \<Longrightarrow>
   steps (special_op mode wmi I obs pend) (map (oi k0) outs) = (out, M) \<Longrightarrow>
   valid_outputs (special_W mode wmi) n out \<and>
   (\<exists>pend'. M = special_op mode (Max (insert wmi {i. output.Adv i \<in> set outs})) I obs pend' \<and>
      wf_speciali mode (Max (insert wmi {i. output.Adv i \<in> set outs})) (ooov \<union> {(w, i). output.Val i w \<in> set outs}) I obs pend') \<and>
   {(w, i). output.Val i w \<in> set out} \<union> special_emitted mode I obs ooov
     = special_emitted mode I obs (ooov \<union> {(w, i). output.Val i w \<in> set outs}) \<and>
   {(w, i). output.Val i w \<in> set out} \<subseteq> special_emitted mode I obs {(w, i). output.Val i w \<in> set outs} \<and>
   valid_Adv {i. output.Adv i \<in> set out} (special_W mode wmi) (special_W mode (Max (insert wmi {i. output.Adv i \<in> set outs})))"
proof (induct outs arbitrary: wmi ooov pend out M)
  case Nil
  then show ?case by (auto simp: special_emitted_def)
next
  case (Cons x outs')
  obtain o1 P1 where s1: "step (special_op mode wmi I obs pend) (oi k0 x) = (o1, P1)" by fastforce
  obtain o2 M2 where s20: "steps P1 (map (oi k0) outs') = (o2, M2)" by fastforce
  have outsplit: "out = o1 @ o2" and MM: "M2 = M"
    using Cons.prems(3) s1 s20 by (auto simp: steps_Cons split_beta)
  have s2: "steps P1 (map (oi k0) outs') = (o2, M)" using s20 MM by simp
  show ?case
  proof (cases x)
    case (Val j w)
    have le: "wmi \<le> j" and len: "length w = n" and vout': "valid_outputs wmi n outs'"
      using Cons.prems(2) Val by auto
    from special_op_step_Val[OF Cons.prems(1) le, of k0 w o1 P1] s1 Val
    obtain pend1 where P1eq: "P1 = special_op mode wmi I obs pend1"
      and wf1: "wf_speciali mode wmi (insert (w, j) ooov) I obs pend1"
      and o1eq: "o1 = (if special_certain mode I obs j \<and> \<not> (mode = Temporal.Future \<and> j = 0)
            then [output.Val (special_target mode j) w] else [])"
      by auto
    note IH = Cons.hyps[OF wf1 vout' s2[unfolded P1eq]]
    have advseq: "{i. output.Adv i \<in> set (x # outs')} = {i. output.Adv i \<in> set outs'}"
      using Val by auto
    have valseq: "{(w', i). output.Val i w' \<in> set (x # outs')} = insert (w, j) {(w', i). output.Val i w' \<in> set outs'}"
      using Val by auto
    have o1pairs: "{(w', i). output.Val i w' \<in> set o1} = special_emitted mode I obs {(w, j)}"
      unfolding o1eq by (auto simp: special_emitted_def)
    have vo: "valid_outputs (special_W mode wmi) n out"
    proof -
      have t: "special_W mode wmi \<le> special_target mode j"
        using le by (cases mode) (auto simp: special_W_def special_target_def diff_le_mono)
      show ?thesis using IH o1eq len t unfolding outsplit by (auto split: if_splits)
    qed
    have un: "{(w', i). output.Val i w' \<in> set out} \<union> special_emitted mode I obs ooov
      = special_emitted mode I obs (ooov \<union> {(w', i). output.Val i w' \<in> set (x # outs')})"
    proof -
      have outpairs: "{(w', i). output.Val i w' \<in> set out}
          = {(w', i). output.Val i w' \<in> set o1} \<union> {(w', i). output.Val i w' \<in> set o2}"
        unfolding outsplit by auto
      have ins: "special_emitted mode I obs (insert (w, j) ooov)
          = special_emitted mode I obs {(w, j)} \<union> special_emitted mode I obs ooov"
        by (auto simp: special_emitted_def)
      have IHun: "{(w', i). output.Val i w' \<in> set o2} \<union> special_emitted mode I obs (insert (w, j) ooov)
          = special_emitted mode I obs (insert (w, j) ooov \<union> {(w', i). output.Val i w' \<in> set outs'})"
        using IH by blast
      have tgt: "special_emitted mode I obs (ooov \<union> {(w', i). output.Val i w' \<in> set (x # outs')})
          = special_emitted mode I obs (insert (w, j) ooov \<union> {(w', i). output.Val i w' \<in> set outs'})"
        unfolding valseq by (rule arg_cong[where f = "special_emitted mode I obs"]) auto
      have "{(w', i). output.Val i w' \<in> set out} \<union> special_emitted mode I obs ooov
          = {(w', i). output.Val i w' \<in> set o2} \<union> (special_emitted mode I obs {(w, j)} \<union> special_emitted mode I obs ooov)"
        unfolding outpairs o1pairs by auto
      also have "\<dots> = {(w', i). output.Val i w' \<in> set o2} \<union> special_emitted mode I obs (insert (w, j) ooov)"
        unfolding ins by simp
      also have "\<dots> = special_emitted mode I obs (insert (w, j) ooov \<union> {(w', i). output.Val i w' \<in> set outs'})"
        by (rule IHun)
      finally show ?thesis unfolding tgt by simp
    qed
    have sub: "{(w', i). output.Val i w' \<in> set out} \<subseteq> special_emitted mode I obs {(w', i). output.Val i w' \<in> set (x # outs')}"
    proof -
      have "{(w', i). output.Val i w' \<in> set o2} \<subseteq> special_emitted mode I obs {(w', i). output.Val i w' \<in> set outs'}"
        using IH by blast
      thus ?thesis unfolding outsplit valseq using o1pairs by (auto simp: special_emitted_def) blast+
    qed
    have adv: "valid_Adv {i. output.Adv i \<in> set out} (special_W mode wmi)
        (special_W mode (Max (insert wmi {i. output.Adv i \<in> set (x # outs')})))"
      using IH o1eq unfolding outsplit advseq by (auto split: if_splits)
    have Mwf: "(\<exists>pend'. M = special_op mode (Max (insert wmi {i. output.Adv i \<in> set (x # outs')})) I obs pend' \<and>
      wf_speciali mode (Max (insert wmi {i. output.Adv i \<in> set (x # outs')})) (ooov \<union> {(w', i). output.Val i w' \<in> set (x # outs')}) I obs pend')"
      using IH unfolding advseq valseq by auto
    show ?thesis using vo Mwf un sub adv by blast
  next
    case (Adv i)
    have lt: "wmi < i" and vout': "valid_outputs i n outs'"
      using Cons.prems(2) Adv by auto
    from special_op_step_Adv[OF Cons.prems(1) lt, of k0 o1 P1] s1 Adv
    obtain pend1 where P1eq: "P1 = special_op mode i I obs pend1"
      and wf1: "wf_speciali mode i ooov I obs pend1"
      and o1eq: "o1 = (if special_W mode wmi < special_W mode i then [output.Adv (special_W mode i)] else [])"
      by auto
    note IH = Cons.hyps[OF wf1 vout' s2[unfolded P1eq]]
    have advseq: "{i'. output.Adv i' \<in> set (x # outs')} = insert i {i'. output.Adv i' \<in> set outs'}"
      using Adv by auto
    have valseq: "{(w', i'). output.Val i' w' \<in> set (x # outs')} = {(w', i'). output.Val i' w' \<in> set outs'}"
      using Adv by auto
    have finA: "finite {i'. output.Adv i' \<in> set outs'}" by (rule finite_Advs)
    have Maxeq: "Max (insert wmi {i'. output.Adv i' \<in> set (x # outs')}) = Max (insert i {i'. output.Adv i' \<in> set outs'})"
    proof -
      have "wmi \<le> Max (insert i {i'. output.Adv i' \<in> set outs'})"
        using lt finA by (meson Max_ge finite.insertI insertI1 less_imp_le order_trans)
      thus ?thesis unfolding advseq using finA by simp
    qed
    have WW: "special_W mode wmi \<le> special_W mode i" by (rule special_W_mono[OF less_imp_le[OF lt]])
    have WM: "special_W mode i \<le> special_W mode (Max (insert i {i'. output.Adv i' \<in> set outs'}))"
      using finA by (intro special_W_mono) (meson Max_ge finite.insertI insertI1)
    have vo: "valid_outputs (special_W mode wmi) n out"
      using IH o1eq WW unfolding outsplit by (auto split: if_splits)
    have adv: "valid_Adv {i'. output.Adv i' \<in> set out} (special_W mode wmi)
        (special_W mode (Max (insert wmi {i'. output.Adv i' \<in> set (x # outs')})))"
    proof -
      have o1A: "{i'. output.Adv i' \<in> set o1} = (if special_W mode wmi < special_W mode i then {special_W mode i} else {})"
        unfolding o1eq by auto
      have outA: "{i'. output.Adv i' \<in> set out} = {i'. output.Adv i' \<in> set o1} \<union> {i'. output.Adv i' \<in> set o2}"
        unfolding outsplit by auto
      have IHadv: "valid_Adv {i'. output.Adv i' \<in> set o2} (special_W mode i)
          (special_W mode (Max (insert i {i'. output.Adv i' \<in> set outs'})))"
        using IH by blast
      show ?thesis
        unfolding outA Maxeq o1A
        by (rule valid_Adv_compose[OF IHadv WW WM refl])
    qed
    have un: "{(w', i'). output.Val i' w' \<in> set out} \<union> special_emitted mode I obs ooov
      = special_emitted mode I obs (ooov \<union> {(w', i'). output.Val i' w' \<in> set (x # outs')})"
      using IH o1eq unfolding outsplit valseq by (auto split: if_splits)
    have sub: "{(w', i'). output.Val i' w' \<in> set out} \<subseteq> special_emitted mode I obs {(w', i'). output.Val i' w' \<in> set (x # outs')}"
      using IH o1eq unfolding outsplit valseq by (auto split: if_splits)
    have Mwf: "(\<exists>pend'. M = special_op mode (Max (insert wmi {i'. output.Adv i' \<in> set (x # outs')})) I obs pend' \<and>
      wf_speciali mode (Max (insert wmi {i'. output.Adv i' \<in> set (x # outs')})) (ooov \<union> {(w', i'). output.Val i' w' \<in> set (x # outs')}) I obs pend')"
      using IH unfolding Maxeq valseq by blast
    show ?thesis using vo Mwf un sub adv by blast
  qed
qed

text \<open>=== Glue layer for the composite proofs ===\<close>

definition special_form :: "Temporal \<Rightarrow> Interval.\<I> \<Rightarrow> tra \<Rightarrow> tra" where
  "special_form mode I \<beta> = (if mode = Temporal.Past then Prev I \<beta> else Next I \<beta>)"

lemma special_form_Past[simp]: "special_form Temporal.Past I \<beta> = Prev I \<beta>"
  and special_form_Future[simp]: "special_form Temporal.Future I \<beta> = Next I \<beta>"
  by (simp_all add: special_form_def)

lemma wm_special_form: "wm \<pi> (special_form mode I \<beta>) = special_W mode (wm \<pi> \<beta>)"
  by (cases mode) (simp_all add: special_form_def special_W_def)

lemma fv_special_form[simp]: "fv_tra (special_form mode I \<beta>) = fv_tra \<beta>"
  by (cases mode) simp_all

lemma oooverdicts_special_qualifies:
  assumes refl: "obs_reflects_trace \<pi> obs"
  shows "oooverdicts \<pi> (special_form mode I \<beta>) = special_emitted mode I obs (oooverdicts \<pi> \<beta>)"
  by (cases mode)
     (simp_all add: oooverdicts_Prev_qualifies[OF refl] oooverdicts_Next_qualifies[OF refl])

lemma oooverdicts_length: "(w, j) \<in> oooverdicts \<pi> \<beta> \<Longrightarrow> length w = length (fv_tra \<beta>)"
  by (auto simp: oooverdicts_def)

lemma valid_outputs_Val_prefix:
  "(\<forall>x \<in> set p. \<exists>i w. x = output.Val i w \<and> j \<le> i \<and> length w = n) \<Longrightarrow> valid_outputs j n q \<Longrightarrow> valid_outputs j n (p @ q)"
  by (induct p) auto

lemma special_emitted_mono: "A \<subseteq> B \<Longrightarrow> special_emitted mode I obs A \<subseteq> special_emitted mode I obs B"
  by (auto simp: special_emitted_def)

lemma special_emitted_obs_mono:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "special_emitted mode I obs A \<subseteq> special_emitted mode I (insert_into_obsseq tp ts obs) A"
  using special_certain_obs_mono[OF assms] unfolding special_emitted_def by blast

lemma special_emitted_disjoint:
  assumes "A \<inter> B = {}"
  shows "special_emitted mode I obs1 A \<inter> special_emitted mode I obs2 B = {}"
proof (rule ccontr)
  assume "special_emitted mode I obs1 A \<inter> special_emitted mode I obs2 B \<noteq> {}"
  then obtain w i where "(w, i) \<in> special_emitted mode I obs1 A" "(w, i) \<in> special_emitted mode I obs2 B" by auto
  then obtain j j' where jA: "(w, j) \<in> A" and jB: "(w, j') \<in> B"
    and t1: "i = special_target mode j" and t2: "i = special_target mode j'"
    and n1: "\<not> (mode = Temporal.Future \<and> j = 0)" and n2: "\<not> (mode = Temporal.Future \<and> j' = 0)"
    by (auto simp: special_emitted_def)
  have "j = j'" using special_target_inj t1 t2 n1 n2 by auto
  thus False using jA jB assms by auto
qed

end
