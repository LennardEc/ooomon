theory PAdmit
  imports PFacts PTStore
begin

section \<open>Admission (wave W1, step 5; decisions D29, D45, C10)\<close>

text \<open>A verified total function in front of the monitor.  It reads untrusted raw tokens and emits
  tokens that always extend the admitted trace legally.  A legal token passes unchanged (a claim
  only up to semantic emptiness); an illegal fact or timestamp is rejected and reported; a claim is
  CLIPPED to its fresh part, never dropped: after it, the admitted settled set is the old one
  united with the whole raw claim.  The state is bounded in the sense of D45: the settled facts,
  the present facts at not-yet-settled pairs, and the maximal dated runs with their end stamps.
  Raw tokens are concrete (a claim carries the list fact diagram the parser built), because an
  abstract claim cannot be unpacked into a representation.

  End of stream is a distinct token with two modes (decision W1-Q3).  PREFIX (the default for
  comparisons with prefix-reading monitors) claims every fact at every time-point below the
  admitted length, so windows reaching past the data stay pending.  FINAL claims every fact
  everywhere (decision D43, finite-trace closure).  Both are processed as claims.\<close>

datatype emode = EPrefix | EFinal

datatype rawtok = RVal Formula.name nat "event_data list" | RAdv "event_data fcdd" | RTS nat nat | REnd emode

primrec end_fcdd :: "emode \<Rightarrow> nat \<Rightarrow> event_data fcdd" where
  "end_fcdd EPrefix n = ([], ([], CLeaf (runs_ins 0 n runs_empty)))"
| "end_fcdd EFinal n = ([], ([], CLeaf (runs_tail 0 runs_empty)))"

lemma fsem_end_fcdd:
  "fsem (end_fcdd EPrefix n) = {((p, w), i). i < n}" "fsem (end_fcdd EFinal n) = UNIV"
  by (auto simp: fsem_def frestrict_def flook_def alook_def)

text \<open>The claim a raw token makes, given the admitted length, and the protocol token it denotes.\<close>

primrec claim_of :: "nat \<Rightarrow> rawtok \<Rightarrow> event_data fcdd option" where
  "claim_of n (RVal p i v) = None"
| "claim_of n (RAdv F) = Some F"
| "claim_of n (RTS i t) = None"
| "claim_of n (REnd m) = Some (end_fcdd m n)"

primrec rin :: "nat \<Rightarrow> rawtok \<Rightarrow> event_data ppin" where
  "rin n (RVal p i v) = PVal p i v"
| "rin n (RAdv F) = PAdv (FCl F)"
| "rin n (RTS i t) = PTS i t"
| "rin n (REnd m) = PAdv (FCl (end_fcdd m n))"

text \<open>A re-stamp of a dated time-point is illegal and rejected.  The report says, from the run
  store alone, whether it agrees with the recorded stamp, disagrees, or cannot be told (the stamps
  inside a run are not kept).\<close>

datatype dclass = DConsistent | DConflicting | DUnknown

text \<open>Claim reports: @{text AAccepted} when the claim provably does not overlap the settled set
  (it is emitted as it came), @{text AEmpty} when its fresh part is provably empty (nothing is
  emitted and the state is unchanged), @{text AMaybeClipped} otherwise (the emptiness tests are
  syntactic and sound, not complete, so an overlap is possible but not certain).\<close>

datatype areport = AAccepted | AMaybeClipped | AEmpty | ASettledFact | ADuplicate | ADated dclass | AOutOfBox

text \<open>State: settled facts, present facts at unsettled pairs, the run store, the admitted length.\<close>

type_synonym astate = "etfcdd \<times> etfcdd \<times> trun list \<times> nat"

definition adm_init :: astate where
  "adm_init = (etf_empty, etf_empty, [], 0)"

definition ts_dclass :: "trun list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> dclass" where
  "ts_dclass R i t = (case find (\<lambda>r. fst r \<le> i \<and> i < fst (snd r)) R of
      None \<Rightarrow> DUnknown
    | Some (l, h, a, b) \<Rightarrow>
        if (i = l \<and> a = t) \<or> (i = h - 1 \<and> b = t) \<or> (a = t \<and> b = t) then DConsistent
        else if t < a \<or> b < t \<or> (i = l \<and> a \<noteq> t) \<or> (i = h - 1 \<and> b \<noteq> t) then DConflicting
        else DUnknown)"

definition adm_claim :: "astate \<Rightarrow> event_data fcdd \<Rightarrow> event_data ppin list \<times> areport \<times> astate" where
  "adm_claim s F = (case s of (S, P, R, n) \<Rightarrow>
     (let X = etfof F in
      if etf_isE (etfcomb RInter X S) then
        (if etf_isE X then ([], AEmpty, s)
         else ([PAdv (FCl F)], AAccepted, (etfcomb RUnion S X, etfcomb RMinus P X, R, n)))
      else (let fresh = etfcomb RMinus X S in
        if etf_isE fresh then ([], AEmpty, s)
        else ([PAdv (FCl (fcdd_of_et fresh))], AMaybeClipped, (etfcomb RUnion S X, etfcomb RMinus P X, R, n)))))"

definition adm_step :: "astate \<Rightarrow> rawtok \<Rightarrow> event_data ppin list \<times> areport \<times> astate" where
  "adm_step s x = (case s of (S, P, R, n) \<Rightarrow> (case x of
      RVal p i v \<Rightarrow>
        if etfmem S p v i then ([], ASettledFact, s)
        else if etfmem P p v i then ([], ADuplicate, s)
        else ([PVal p i v], AAccepted, (S, etfcomb RUnion P (etf_single p v i), R, max n (Suc i)))
    | RAdv F \<Rightarrow> adm_claim s F
    | RTS i t \<Rightarrow>
        if ts_dated R i then ([], ADated (ts_dclass R i t), s)
        else if ts_lo R i \<le> t \<and> enat t \<le> ts_hi R i
        then ([PTS i t], AAccepted, (S, P, ts_ins R i t, max n (Suc i)))
        else ([], AOutOfBox, s)
    | REnd m \<Rightarrow> adm_claim s (end_fcdd m n)))"

text \<open>The coupling with the admitted trace.\<close>

definition adm_inv :: "(Formula.name \<times> event_data list) ptrace \<Rightarrow> astate \<Rightarrow> bool" where
  "adm_inv \<pi> s = (case s of (S, P, R, n) \<Rightarrow>
      etfsem S = psettled \<pi> \<and>
      etfsem P = {((p, v), i). (p, v) \<in> p\<Gamma> \<pi> i} - psettled \<pi> \<and>
      tscoh R (p\<tau> \<pi>) \<and> n = plength \<pi>)"

lemma adm_inv_init: "adm_inv pempty adm_init"
  by (simp add: adm_inv_def adm_init_def psettled.rep_eq p\<Gamma>.rep_eq pempty.rep_eq p\<tau>_pempty tscoh_empty
      plength.rep_eq)

lemma plength_pext_Val: "pext (PVal p i v) \<pi> = Some \<pi>' \<Longrightarrow> plength \<pi>' = max (plength \<pi>) (Suc i)"
proof -
  assume ext: "pext (PVal p i v) \<pi> = Some \<pi>'"
  obtain tps st where rep: "Rep_ptrace \<pi> = (tps, st)" by fastforce
  have "Rep_ptrace \<pi>' = (safe_list_update tps i (map_prod (insert (p, v)) id), st)"
    by (rule pext_Val_rep[OF ext rep])
  thus ?thesis using rep by (simp add: plength.rep_eq safe_list_update_def)
qed

lemma plength_pext_TS: "pext (PTS i t) \<pi> = Some \<pi>' \<Longrightarrow> plength \<pi>' = max (plength \<pi>) (Suc i)"
proof -
  assume ext: "pext (PTS i t) \<pi> = Some \<pi>'"
  obtain tps st where rep: "Rep_ptrace \<pi> = (tps, st)" by fastforce
  have "Rep_ptrace \<pi>' = (safe_list_update tps i (map_prod id (case_option (Some t) Some)), st)"
    by (rule pext_TS_rep[OF ext rep])
  thus ?thesis using rep by (simp add: plength.rep_eq safe_list_update_def)
qed

lemma pexts_append:
  "pexts (xs @ ys) \<pi> = (case pexts xs \<pi> of None \<Rightarrow> None | Some \<pi>1 \<Rightarrow> pexts ys \<pi>1)"
  by (induct xs arbitrary: \<pi>) (auto split: option.splits)

subsection \<open>One step\<close>

text \<open>The effect a raw token is meant to have on the admitted trace.\<close>

definition adm_effect :: "rawtok \<Rightarrow> (Formula.name \<times> event_data list) ptrace \<Rightarrow>
    (Formula.name \<times> event_data list) ptrace \<Rightarrow> bool" where
  "adm_effect x \<pi> \<pi>' = (case claim_of (plength \<pi>) x of
      Some F \<Rightarrow> psettled \<pi>' = psettled \<pi> \<union> fsem F \<and> p\<Gamma> \<pi>' = p\<Gamma> \<pi> \<and> p\<tau> \<pi>' = p\<tau> \<pi> \<and>
                plength \<pi>' = plength \<pi>
    | None \<Rightarrow> pext (rin (plength \<pi>) x) \<pi> = Some \<pi>' \<or> (\<pi>' = \<pi> \<and> \<not> pvalid_pin (rin (plength \<pi>) x) \<pi>))"

lemma adm_step_Val:
  assumes inv: "adm_inv \<pi> (S, P, R, n)" and st: "adm_step (S, P, R, n) (RVal p i v) = (outs, rep, s')"
  shows "\<exists>\<pi>'. pexts outs \<pi> = Some \<pi>' \<and> adm_inv \<pi>' s' \<and> adm_effect (RVal p i v) \<pi> \<pi>' \<and>
           (pvalid_pin (PVal p i v) \<pi> \<longleftrightarrow> outs = [PVal p i v])"
proof -
  have iS: "etfsem S = psettled \<pi>" and iP: "etfsem P = {((p, v), i). (p, v) \<in> p\<Gamma> \<pi> i} - psettled \<pi>"
    and iR: "tscoh R (p\<tau> \<pi>)" and iN: "n = plength \<pi>" using inv by (simp_all add: adm_inv_def)
  have mS: "etfmem S p v i \<longleftrightarrow> ((p, v), i) \<in> psettled \<pi>" using iS etfsem_mem by blast
  have mP: "etfmem P p v i \<longleftrightarrow> (p, v) \<in> p\<Gamma> \<pi> i \<and> ((p, v), i) \<notin> psettled \<pi>"
    using iP etfsem_mem[of p v i P] by auto
  show ?thesis
  proof (cases "etfmem S p v i")
    case True
    have "outs = []" "s' = (S, P, R, n)" using st True by (auto simp: adm_step_def)
    thus ?thesis using inv True mS by (simp add: adm_effect_def)
  next
    case nS: False
    show ?thesis
    proof (cases "etfmem P p v i")
      case True
      have "outs = []" "s' = (S, P, R, n)" using st nS True by (auto simp: adm_step_def)
      thus ?thesis using inv True mP by (simp add: adm_effect_def)
    next
      case nP: False
      have out: "outs = [PVal p i v]" and s': "s' = (S, etfcomb RUnion P (etf_single p v i), R, max n (Suc i))"
        using st nS nP by (auto simp: adm_step_def)
      have valid: "pvalid_pin (PVal p i v) \<pi>" using nS nP mS mP by auto
      obtain \<pi>' where ext: "pext (PVal p i v) \<pi> = Some \<pi>'" using pext_valid_Some[OF valid] by blast
      have g: "p\<Gamma> \<pi>' j = (if j = i then insert (p, v) (p\<Gamma> \<pi> j) else p\<Gamma> \<pi> j)" for j
        by (rule pext_Val_facts(1)[OF ext])
      have t: "p\<tau> \<pi>' = p\<tau> \<pi>" and sd: "psettled \<pi>' = psettled \<pi>" using pext_Val_facts(2,3)[OF ext] by simp_all
      have len: "plength \<pi>' = max n (Suc i)" using plength_pext_Val[OF ext] iN by simp
      have newP: "etfsem (etfcomb RUnion P (etf_single p v i)) =
          {((q, w), j). (q, w) \<in> p\<Gamma> \<pi>' j} - psettled \<pi>'"
        using iP nS mS g sd by (auto simp: etfsem_union etfsem_single split: if_splits)
      have "adm_inv \<pi>' s'" using s' iS sd newP iR t len by (simp add: adm_inv_def)
      thus ?thesis using ext out valid by (auto simp: adm_effect_def)
    qed
  qed
qed

lemma adm_step_TS:
  assumes inv: "adm_inv \<pi> (S, P, R, n)" and st: "adm_step (S, P, R, n) (RTS i t) = (outs, rep, s')"
  shows "\<exists>\<pi>'. pexts outs \<pi> = Some \<pi>' \<and> adm_inv \<pi>' s' \<and> adm_effect (RTS i t) \<pi> \<pi>' \<and>
           (pvalid_pin (PTS i t) \<pi> \<longleftrightarrow> outs = [PTS i t])"
proof -
  have iR: "tscoh R (p\<tau> \<pi>)" and iN: "n = plength \<pi>" using inv by (simp_all add: adm_inv_def)
  have val: "pvalid_pin (PTS i t) \<pi> \<longleftrightarrow> \<not> ts_dated R i \<and> ts_lo R i \<le> t \<and> enat t \<le> ts_hi R i"
    by (rule ts_valid_TS[OF iR])
  show ?thesis
  proof (cases "\<not> ts_dated R i \<and> ts_lo R i \<le> t \<and> enat t \<le> ts_hi R i")
    case True
    have out: "outs = [PTS i t]" and s': "s' = (S, P, ts_ins R i t, max n (Suc i))"
      using st True by (auto simp: adm_step_def)
    obtain \<pi>' where ext: "pext (PTS i t) \<pi> = Some \<pi>'" using pext_valid_Some val True by blast
    have g: "p\<Gamma> \<pi>' = p\<Gamma> \<pi>" and sd: "psettled \<pi>' = psettled \<pi>" using pext_TS_facts(2,3)[OF ext] by simp_all
    have len: "plength \<pi>' = max n (Suc i)" using plength_pext_TS[OF ext] iN by simp
    have "adm_inv \<pi>' s'" using inv s' g sd ts_pext_TS[OF iR ext] len by (simp add: adm_inv_def)
    thus ?thesis using ext out val True by (auto simp: adm_effect_def)
  next
    case False
    have "outs = []" "s' = (S, P, R, n)" using st False by (auto simp: adm_step_def split: if_splits)
    thus ?thesis using inv False val by (simp add: adm_effect_def)
  qed
qed

text \<open>One claim, for raw claims and both end modes alike.\<close>

lemma adm_claim_ok:
  assumes inv: "adm_inv \<pi> (S, P, R, n)" and st: "adm_claim (S, P, R, n) F = (outs, rep, s')"
  shows "\<exists>\<pi>'. pexts outs \<pi> = Some \<pi>' \<and> adm_inv \<pi>' s' \<and>
           psettled \<pi>' = psettled \<pi> \<union> fsem F \<and> p\<Gamma> \<pi>' = p\<Gamma> \<pi> \<and> p\<tau> \<pi>' = p\<tau> \<pi> \<and> plength \<pi>' = plength \<pi> \<and>
           (pvalid_pin (PAdv (FCl F)) \<pi> \<longrightarrow> outs = [PAdv (FCl F)] \<or> (outs = [] \<and> fsem F = {})) \<and>
           (rep = AAccepted \<longrightarrow> pvalid_pin (PAdv (FCl F)) \<pi>) \<and>
           (rep = AEmpty \<longrightarrow> fsem F \<subseteq> psettled \<pi>) \<and>
           (rep = AAccepted \<or> rep = AEmpty \<or> rep = AMaybeClipped)"
proof -
  have iS: "etfsem S = psettled \<pi>" and iP: "etfsem P = {((p, v), i). (p, v) \<in> p\<Gamma> \<pi> i} - psettled \<pi>"
    and iR: "tscoh R (p\<tau> \<pi>)" and iN: "n = plength \<pi>" using inv by (simp_all add: adm_inv_def)
  let ?X = "etfof F"
  let ?I = "etfcomb RInter ?X S"
  let ?fr = "etfcomb RMinus ?X S"
  let ?s1 = "(etfcomb RUnion S ?X, etfcomb RMinus P ?X, R, n)"
  let ?eff = "\<lambda>\<pi>'. psettled \<pi>' = psettled \<pi> \<union> fsem F \<and> p\<Gamma> \<pi>' = p\<Gamma> \<pi> \<and> p\<tau> \<pi>' = p\<tau> \<pi> \<and> plength \<pi>' = plength \<pi>"
  have sX: "etfsem ?X = fsem F" by (rule etfsem_etfof)
  have sI: "etfsem ?I = fsem F \<inter> psettled \<pi>" by (simp add: etfsem_inter sX iS)
  have sfr: "etfsem ?fr = fsem F - psettled \<pi>" by (simp add: etfsem_minus sX iS)
  have newS: "etfsem (etfcomb RUnion S ?X) = psettled \<pi> \<union> fsem F" by (simp add: etfsem_union iS sX)
  have newP: "etfsem (etfcomb RMinus P ?X) = {((p, v), i). (p, v) \<in> p\<Gamma> \<pi> i} - (psettled \<pi> \<union> fsem F)"
    by (auto simp: etfsem_minus iP sX)
  have valid_iff: "pvalid_pin (PAdv (FCl F)) \<pi> \<longleftrightarrow> fsem F \<inter> psettled \<pi> = {}" by (simp add: FCl.rep_eq)
  \<comment> \<open>nothing emitted, state kept: the claim was already settled\<close>
  have keep: "\<exists>\<pi>'. pexts [] \<pi> = Some \<pi>' \<and> adm_inv \<pi>' (S, P, R, n) \<and> ?eff \<pi>'"
    if sub: "fsem F \<subseteq> psettled \<pi>"
    using inv sub by auto
  \<comment> \<open>one claim emitted whose set is the fresh part\<close>
  have emit: "\<exists>\<pi>'. pexts [PAdv C] \<pi> = Some \<pi>' \<and> adm_inv \<pi>' ?s1 \<and> ?eff \<pi>'"
    if cs: "fcset C = fsem F - psettled \<pi>" for C
  proof -
    have valid: "pvalid_pin (PAdv C) \<pi>" using cs by auto
    obtain \<pi>' where ext: "pext (PAdv C) \<pi> = Some \<pi>'" using pext_valid_Some[OF valid] by blast
    have f: "p\<Gamma> \<pi>' = p\<Gamma> \<pi>" "p\<tau> \<pi>' = p\<tau> \<pi>" "plength \<pi>' = plength \<pi>"
      "psettled \<pi>' = psettled \<pi> \<union> fcset C"
      using pext_Adv_facts[OF ext] by simp_all
    have sd: "psettled \<pi>' = psettled \<pi> \<union> fsem F" using f(4) cs by blast
    have "adm_inv \<pi>' ?s1" using newS newP iR iN f(1,2,3) sd by (simp add: adm_inv_def)
    thus ?thesis using ext f(1,2,3) sd by auto
  qed
  show ?thesis
  proof (cases "etf_isE ?I")
    case noov: True
    have disj: "fsem F \<inter> psettled \<pi> = {}" using etf_isE_sound[OF noov] sI by simp
    show ?thesis
    proof (cases "etf_isE ?X")
      case True
      have o: "outs = []" "rep = AEmpty" "s' = (S, P, R, n)" using st noov True by (simp_all add: adm_claim_def Let_def)
      have e: "fsem F = {}" using etf_isE_sound[OF True] sX by simp
      show ?thesis using keep e o by auto
    next
      case False
      have o: "outs = [PAdv (FCl F)]" "rep = AAccepted" "s' = ?s1"
        using st noov False by (simp_all add: adm_claim_def Let_def)
      have "fcset (FCl F) = fsem F - psettled \<pi>" using disj by (auto simp: FCl.rep_eq)
      thus ?thesis using emit[of "FCl F"] o valid_iff disj by auto
    qed
  next
    case ov: False
    show ?thesis
    proof (cases "etf_isE ?fr")
      case True
      have o: "outs = []" "rep = AEmpty" "s' = (S, P, R, n)" using st ov True by (simp_all add: adm_claim_def Let_def)
      have sub: "fsem F \<subseteq> psettled \<pi>" using etf_isE_sound[OF True] sfr by blast
      have "pvalid_pin (PAdv (FCl F)) \<pi> \<longrightarrow> fsem F = {}" using sub valid_iff by blast
      thus ?thesis using keep[OF sub] o sub by auto
    next
      case False
      have o: "outs = [PAdv (FCl (fcdd_of_et ?fr))]" "rep = AMaybeClipped" "s' = ?s1"
        using st ov False by (simp_all add: adm_claim_def Let_def)
      have cs: "fcset (FCl (fcdd_of_et ?fr)) = fsem F - psettled \<pi>" by (simp add: FCl.rep_eq fsem_fcdd_of_et sfr)
      have "pvalid_pin (PAdv (FCl F)) \<pi> \<longrightarrow> FCl (fcdd_of_et ?fr) = FCl F"
        using cs valid_iff by (auto simp: fcset_inject[symmetric] FCl.rep_eq)
      thus ?thesis using emit[OF cs] o by auto
    qed
  qed
qed

lemma adm_step_claim:
  assumes inv: "adm_inv \<pi> (S, P, R, n)" and c: "claim_of n x = Some F"
  shows "adm_step (S, P, R, n) x = adm_claim (S, P, R, n) F"
  using c by (cases x) (auto simp: adm_step_def)

theorem adm_step_ok:
  assumes inv: "adm_inv \<pi> s" and st: "adm_step s x = (outs, rep, s')"
  shows "\<exists>\<pi>'. pexts outs \<pi> = Some \<pi>' \<and> adm_inv \<pi>' s' \<and> adm_effect x \<pi> \<pi>'"
proof -
  obtain S P R n where s: "s = (S, P, R, n)" by (cases s) auto
  have iN: "n = plength \<pi>" using inv s by (simp add: adm_inv_def)
  show ?thesis
  proof (cases "claim_of n x")
    case (Some F)
    have "adm_claim (S, P, R, n) F = (outs, rep, s')" using adm_step_claim[OF _ Some] inv st s by simp
    thus ?thesis using adm_claim_ok[of \<pi> S P R n F outs rep s'] inv s Some iN by (auto simp: adm_effect_def)
  next
    case None
    show ?thesis
    proof (cases x)
      case (RVal p i v) thus ?thesis using adm_step_Val[of \<pi> S P R n p i v outs rep s'] inv st s by blast
    next
      case (RTS i t) thus ?thesis using adm_step_TS[of \<pi> S P R n i t outs rep s'] inv st s by blast
    next
      case (RAdv F) thus ?thesis using None by simp
    next
      case (REnd m) thus ?thesis using None by simp
    qed
  qed
qed

text \<open>The two end modes, concretely.\<close>

corollary adm_end_prefix:
  assumes "adm_inv \<pi> s" and "adm_step s (REnd EPrefix) = (outs, rep, s')"
  shows "\<exists>\<pi>'. pexts outs \<pi> = Some \<pi>' \<and> adm_inv \<pi>' s' \<and> plength \<pi>' = plength \<pi> \<and>
           psettled \<pi>' = psettled \<pi> \<union> {((p, w), i). i < plength \<pi>}"
  using adm_step_ok[OF assms] by (auto simp: adm_effect_def fsem_end_fcdd simp del: end_fcdd.simps)

corollary adm_end_final:
  assumes "adm_inv \<pi> s" and "adm_step s (REnd EFinal) = (outs, rep, s')"
  shows "\<exists>\<pi>'. pexts outs \<pi> = Some \<pi>' \<and> adm_inv \<pi>' s' \<and> plength \<pi>' = plength \<pi> \<and> psettled \<pi>' = UNIV"
  using adm_step_ok[OF assms] by (auto simp: adm_effect_def fsem_end_fcdd simp del: end_fcdd.simps)

text \<open>Legal input passes unchanged; a claim may be dropped only when it is semantically empty.\<close>

theorem adm_step_legal_identity:
  assumes inv: "adm_inv \<pi> s" and st: "adm_step s x = (outs, rep, s')"
    and valid: "pvalid_pin (rin (plength \<pi>) x) \<pi>"
  shows "outs = [rin (plength \<pi>) x] \<or> (outs = [] \<and> (\<exists>F. claim_of (plength \<pi>) x = Some F \<and> fsem F = {}))"
proof -
  obtain S P R n where s: "s = (S, P, R, n)" by (cases s) auto
  have iN: "n = plength \<pi>" using inv s by (simp add: adm_inv_def)
  show ?thesis
  proof (cases x)
    case (RVal p i v) thus ?thesis using adm_step_Val[of \<pi> S P R n p i v outs rep s'] inv st s valid by auto
  next
    case (RTS i t) thus ?thesis using adm_step_TS[of \<pi> S P R n i t outs rep s'] inv st s valid by auto
  next
    case (RAdv F)
    have "adm_claim (S, P, R, n) F = (outs, rep, s')" using st s RAdv by (simp add: adm_step_def)
    thus ?thesis using adm_claim_ok[of \<pi> S P R n F outs rep s'] inv s valid RAdv by auto
  next
    case (REnd m)
    have "adm_claim (S, P, R, n) (end_fcdd m n) = (outs, rep, s')" using st s REnd by (simp add: adm_step_def)
    thus ?thesis using adm_claim_ok[of \<pi> S P R n "end_fcdd m n" outs rep s'] inv s valid REnd iN by auto
  qed
qed

subsection \<open>Streams\<close>

fun adm_run :: "astate \<Rightarrow> rawtok list \<Rightarrow> event_data ppin list \<times> areport list \<times> astate" where
  "adm_run s [] = ([], [], s)"
| "adm_run s (x # xs) = (case adm_step s x of (o1, r1, s1) \<Rightarrow>
     (case adm_run s1 xs of (os, rs, s2) \<Rightarrow> (o1 @ os, r1 # rs, s2)))"

theorem adm_run_ok:
  "adm_inv \<pi> s \<Longrightarrow> adm_run s xs = (outs, reps, s') \<Longrightarrow> \<exists>\<pi>'. pexts outs \<pi> = Some \<pi>' \<and> adm_inv \<pi>' s'"
proof (induct xs arbitrary: \<pi> s outs reps s')
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain o1 r1 s1 where st: "adm_step s x = (o1, r1, s1)" by (cases "adm_step s x") auto
  obtain os rs s2 where rn: "adm_run s1 xs = (os, rs, s2)" by (cases "adm_run s1 xs") auto
  have eq: "outs = o1 @ os" "s' = s2" using Cons.prems(2) st rn by auto
  obtain \<pi>1 where e1: "pexts o1 \<pi> = Some \<pi>1" and i1: "adm_inv \<pi>1 s1"
    using adm_step_ok[OF Cons.prems(1) st] by blast
  obtain \<pi>2 where e2: "pexts os \<pi>1 = Some \<pi>2" and i2: "adm_inv \<pi>2 s2"
    using Cons.hyps[OF i1 rn] by blast
  show ?case using e1 e2 i2 eq by (auto simp: pexts_append)
qed

corollary adm_run_legal: "adm_run adm_init xs = (outs, reps, s') \<Longrightarrow> \<exists>\<pi>'. pexts outs pempty = Some \<pi>'"
  using adm_run_ok[OF adm_inv_init] by blast

subsection \<open>The re-stamp report is sound where it is definite\<close>

lemma ts_dclass_sound:
  assumes coh: "tscoh R st" and mono: "tsmono st"
  shows "ts_dclass R i t = DConsistent \<Longrightarrow> st i = Some t"
    and "ts_dclass R i t = DConflicting \<Longrightarrow> st i \<noteq> Some t"
proof -
  have both: "(ts_dclass R i t = DConsistent \<longrightarrow> st i = Some t) \<and> (ts_dclass R i t = DConflicting \<longrightarrow> st i \<noteq> Some t)"
  proof (cases "find (\<lambda>r. fst r \<le> i \<and> i < fst (snd r)) R")
    case None thus ?thesis by (simp add: ts_dclass_def)
  next
    case (Some r)
    obtain l h a b where r: "r = (l, h, a, b)" by (cases r)
    have m: "r \<in> set R" "l \<le> i" "i < h" using find_SomeD'[OF Some] r by auto
    have run: "l < h" "st l = Some a" "st (h - 1) = Some b" using tscoh_run[OF coh, of l h a b] m(1) r by auto
    have "tscov R i" unfolding tscov_def using m r by (intro bexI[of _ r]) auto
    then obtain s where si: "st i = Some s" using tscoh_cov[OF coh, of i] by auto
    have as: "a \<le> s" using mono run(2) si m(2) by (auto simp: tsmono_def)
    have sb: "s \<le> b" using mono run(3) si m(3) by (auto simp: tsmono_def)
    show ?thesis using Some r si as sb run by (auto simp: ts_dclass_def split: if_splits)
  qed
  thus "ts_dclass R i t = DConsistent \<Longrightarrow> st i = Some t" "ts_dclass R i t = DConflicting \<Longrightarrow> st i \<noteq> Some t"
    by blast+
qed

subsection \<open>Every report is sound\<close>

theorem adm_step_report_sound:
  assumes inv: "adm_inv \<pi> s" and st: "adm_step s x = (outs, rep, s')"
  shows "rep = AAccepted \<Longrightarrow> pvalid_pin (rin (plength \<pi>) x) \<pi>"
    and "rep = ASettledFact \<Longrightarrow> \<exists>p i v. x = RVal p i v \<and> ((p, v), i) \<in> psettled \<pi>"
    and "rep = ADuplicate \<Longrightarrow> \<exists>p i v. x = RVal p i v \<and> (p, v) \<in> p\<Gamma> \<pi> i \<and> ((p, v), i) \<notin> psettled \<pi>"
    and "rep = ADated c \<Longrightarrow> \<exists>i t. x = RTS i t \<and> p\<tau> \<pi> i \<noteq> None \<and>
           (c = DConsistent \<longrightarrow> p\<tau> \<pi> i = Some t) \<and> (c = DConflicting \<longrightarrow> p\<tau> \<pi> i \<noteq> Some t)"
    and "rep = AOutOfBox \<Longrightarrow> \<exists>i t. x = RTS i t \<and> p\<tau> \<pi> i = None \<and>
           \<not> (plower \<pi> i \<le> t \<and> enat t \<le> pupper \<pi> i)"
    and "rep = AEmpty \<Longrightarrow> \<exists>F. claim_of (plength \<pi>) x = Some F \<and> fsem F \<subseteq> psettled \<pi>"
    and "rep = AMaybeClipped \<Longrightarrow> \<exists>F. claim_of (plength \<pi>) x = Some F"
proof -
  obtain S P R n where sd: "s = (S, P, R, n)" by (cases s) auto
  have iS: "etfsem S = psettled \<pi>" and iP: "etfsem P = {((p, v), i). (p, v) \<in> p\<Gamma> \<pi> i} - psettled \<pi>"
    and iR: "tscoh R (p\<tau> \<pi>)" and iN: "n = plength \<pi>" using inv sd by (simp_all add: adm_inv_def)
  have all: "(rep = AAccepted \<longrightarrow> pvalid_pin (rin (plength \<pi>) x) \<pi>) \<and>
    (rep = ASettledFact \<longrightarrow> (\<exists>p i v. x = RVal p i v \<and> ((p, v), i) \<in> psettled \<pi>)) \<and>
    (rep = ADuplicate \<longrightarrow> (\<exists>p i v. x = RVal p i v \<and> (p, v) \<in> p\<Gamma> \<pi> i \<and> ((p, v), i) \<notin> psettled \<pi>)) \<and>
    (rep = ADated c \<longrightarrow> (\<exists>i t. x = RTS i t \<and> p\<tau> \<pi> i \<noteq> None \<and>
           (c = DConsistent \<longrightarrow> p\<tau> \<pi> i = Some t) \<and> (c = DConflicting \<longrightarrow> p\<tau> \<pi> i \<noteq> Some t))) \<and>
    (rep = AOutOfBox \<longrightarrow> (\<exists>i t. x = RTS i t \<and> p\<tau> \<pi> i = None \<and>
           \<not> (plower \<pi> i \<le> t \<and> enat t \<le> pupper \<pi> i))) \<and>
    (rep = AEmpty \<longrightarrow> (\<exists>F. claim_of (plength \<pi>) x = Some F \<and> fsem F \<subseteq> psettled \<pi>)) \<and>
    (rep = AMaybeClipped \<longrightarrow> (\<exists>F. claim_of (plength \<pi>) x = Some F))"
  proof (cases "claim_of n x")
    case (Some F)
    have "adm_claim (S, P, R, n) F = (outs, rep, s')" using adm_step_claim[OF _ Some] inv st sd by simp
    hence h: "(pvalid_pin (PAdv (FCl F)) \<pi> \<longrightarrow> True) \<and> (rep = AAccepted \<longrightarrow> pvalid_pin (PAdv (FCl F)) \<pi>) \<and>
        (rep = AEmpty \<longrightarrow> fsem F \<subseteq> psettled \<pi>) \<and> (rep = AAccepted \<or> rep = AEmpty \<or> rep = AMaybeClipped)"
      using adm_claim_ok[of \<pi> S P R n F outs rep s'] inv sd by blast
    have rx: "rin (plength \<pi>) x = PAdv (FCl F)" using Some iN by (cases x) auto
    show ?thesis
    proof (intro conjI impI)
      assume "rep = AAccepted" thus "pvalid_pin (rin (plength \<pi>) x) \<pi>" using h rx by simp
    next
      assume "rep = ASettledFact" thus "\<exists>p i v. x = RVal p i v \<and> ((p, v), i) \<in> psettled \<pi>" using h by simp
    next
      assume "rep = ADuplicate"
      thus "\<exists>p i v. x = RVal p i v \<and> (p, v) \<in> p\<Gamma> \<pi> i \<and> ((p, v), i) \<notin> psettled \<pi>" using h by simp
    next
      assume "rep = ADated c"
      thus "\<exists>i t. x = RTS i t \<and> p\<tau> \<pi> i \<noteq> None \<and>
           (c = DConsistent \<longrightarrow> p\<tau> \<pi> i = Some t) \<and> (c = DConflicting \<longrightarrow> p\<tau> \<pi> i \<noteq> Some t)"
        using h by simp
    next
      assume "rep = AOutOfBox"
      thus "\<exists>i t. x = RTS i t \<and> p\<tau> \<pi> i = None \<and> \<not> (plower \<pi> i \<le> t \<and> enat t \<le> pupper \<pi> i)"
        using h by simp
    next
      assume "rep = AEmpty" thus "\<exists>F. claim_of (plength \<pi>) x = Some F \<and> fsem F \<subseteq> psettled \<pi>"
        using h Some iN by blast
    next
      assume "rep = AMaybeClipped" thus "\<exists>F. claim_of (plength \<pi>) x = Some F" using Some iN by blast
    qed
  next
    case None
    show ?thesis
    proof (cases x)
      case (RVal p i v)
      have mS: "etfmem S p v i \<longleftrightarrow> ((p, v), i) \<in> psettled \<pi>" using iS etfsem_mem by blast
      have mP: "etfmem P p v i \<longleftrightarrow> (p, v) \<in> p\<Gamma> \<pi> i \<and> ((p, v), i) \<notin> psettled \<pi>"
        using iP etfsem_mem[of p v i P] by auto
      show ?thesis using st sd RVal mS mP by (auto simp: adm_step_def split: if_splits)
    next
      case (RTS i t)
      have val: "pvalid_pin (PTS i t) \<pi> \<longleftrightarrow> \<not> ts_dated R i \<and> ts_lo R i \<le> t \<and> enat t \<le> ts_hi R i"
        by (rule ts_valid_TS[OF iR])
      have dt: "ts_dated R i \<longleftrightarrow> p\<tau> \<pi> i \<noteq> None" using tscoh_cov[OF iR, of i] by (simp add: ts_dated_tscov)
      have cls: "ts_dclass R i t = DConsistent \<Longrightarrow> p\<tau> \<pi> i = Some t"
        "ts_dclass R i t = DConflicting \<Longrightarrow> p\<tau> \<pi> i \<noteq> Some t"
        using ts_dclass_sound[OF iR tsmono_p\<tau>] by blast+
      have box: "\<not> ts_dated R i \<Longrightarrow> ts_lo R i = plower \<pi> i \<and> ts_hi R i = pupper \<pi> i"
        using ts_lo_plower[OF iR] ts_hi_pupper[OF iR] dt by simp
      show ?thesis using st sd RTS val dt cls box by (auto simp: adm_step_def split: if_splits)
    next
      case (RAdv F) thus ?thesis using None by simp
    next
      case (REnd m) thus ?thesis using None by simp
    qed
  qed
  thus "rep = AAccepted \<Longrightarrow> pvalid_pin (rin (plength \<pi>) x) \<pi>"
    and "rep = ASettledFact \<Longrightarrow> \<exists>p i v. x = RVal p i v \<and> ((p, v), i) \<in> psettled \<pi>"
    and "rep = ADuplicate \<Longrightarrow> \<exists>p i v. x = RVal p i v \<and> (p, v) \<in> p\<Gamma> \<pi> i \<and> ((p, v), i) \<notin> psettled \<pi>"
    and "rep = ADated c \<Longrightarrow> \<exists>i t. x = RTS i t \<and> p\<tau> \<pi> i \<noteq> None \<and>
           (c = DConsistent \<longrightarrow> p\<tau> \<pi> i = Some t) \<and> (c = DConflicting \<longrightarrow> p\<tau> \<pi> i \<noteq> Some t)"
    and "rep = AOutOfBox \<Longrightarrow> \<exists>i t. x = RTS i t \<and> p\<tau> \<pi> i = None \<and>
           \<not> (plower \<pi> i \<le> t \<and> enat t \<le> pupper \<pi> i)"
    and "rep = AEmpty \<Longrightarrow> \<exists>F. claim_of (plength \<pi>) x = Some F \<and> fsem F \<subseteq> psettled \<pi>"
    and "rep = AMaybeClipped \<Longrightarrow> \<exists>F. claim_of (plength \<pi>) x = Some F"
    by blast+
qed

end
