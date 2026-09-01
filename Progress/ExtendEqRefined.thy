theory ExtendEqRefined
  imports BaseRefined
begin

section \<open>Pure extend-tuple combinatorics (decoupled copy from the frozen ExtendEq theory)\<close>

definition "ext_tuple attrs out_attrs x t w =
  map (the \<circ> ((Map.empty(attrs [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(attrs [\<mapsto>] w)) t))) out_attrs"

definition "ext_ok attrs x t w =
  (x \<notin> set attrs \<or> (Map.empty(attrs [\<mapsto>] w)) x = Some (eval_trm (Map.empty(attrs [\<mapsto>] w)) t))"


definition "EXTEND out_attrs attrs x t A =
  (\<lambda>(w, i). (ext_tuple attrs out_attrs x t w, i)) ` {(w, i) \<in> A. ext_ok attrs x t w}"

lemma EXTEND_Un: "EXTEND out_attrs attrs x t (A \<union> B) = EXTEND out_attrs attrs x t A \<union> EXTEND out_attrs attrs x t B"
  unfolding EXTEND_def by auto

lemma ext_tuple_recover:
  assumes ok: "ext_ok attrs x t w" and lw: "length w = length attrs"
    and d: "distinct attrs" and sub: "set attrs \<subseteq> set out_attrs"
  shows "perm_tuple out_attrs attrs (ext_tuple attrs out_attrs x t w) = w"
proof -
  have "perm_tuple out_attrs attrs (ext_tuple attrs out_attrs x t w)
      = map (the \<circ> ((Map.empty(attrs [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(attrs [\<mapsto>] w)) t))) attrs"
    unfolding ext_tuple_def by (rule perm_tuple_restrict[OF sub])
  also have "\<dots> = map (the \<circ> (Map.empty(attrs [\<mapsto>] w))) attrs"
  proof (intro list.map_cong0)
    fix a assume a: "a \<in> set attrs"
    show "(the \<circ> ((Map.empty(attrs [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(attrs [\<mapsto>] w)) t))) a
        = (the \<circ> (Map.empty(attrs [\<mapsto>] w))) a"
    proof (cases "a = x")
      case True
      with ok a have "(Map.empty(attrs [\<mapsto>] w)) x = Some (eval_trm (Map.empty(attrs [\<mapsto>] w)) t)"
        by (auto simp: ext_ok_def)
      then show ?thesis using True by simp
    next
      case False then show ?thesis by simp
    qed
  qed
  also have "\<dots> = w" using lw d by (simp add: map_upds_map_same)
  finally show ?thesis .
qed

lemma ext_tuple_inj:
  assumes e: "ext_tuple attrs out_attrs x t w = ext_tuple attrs out_attrs x t w'"
    and ok: "ext_ok attrs x t w" and ok': "ext_ok attrs x t w'"
    and lw: "length w = length attrs" and lw': "length w' = length attrs"
    and d: "distinct attrs" and sub: "set attrs \<subseteq> set out_attrs"
  shows "w = w'"
proof -
  have "w = perm_tuple out_attrs attrs (ext_tuple attrs out_attrs x t w)"
    by (rule ext_tuple_recover[OF ok lw d sub, symmetric])
  also have "\<dots> = perm_tuple out_attrs attrs (ext_tuple attrs out_attrs x t w')" using e by simp
  also have "\<dots> = w'" by (rule ext_tuple_recover[OF ok' lw' d sub])
  finally show ?thesis .
qed

lemma EXTEND_Diff:
  assumes A: "\<And>w i. (w, i) \<in> A \<Longrightarrow> length w = length attrs"
    and B: "\<And>w i. (w, i) \<in> B \<Longrightarrow> length w = length attrs"
    and d: "distinct attrs" and sub: "set attrs \<subseteq> set out_attrs"
  shows "EXTEND out_attrs attrs x t (A - B) = EXTEND out_attrs attrs x t A - EXTEND out_attrs attrs x t B"
proof -
  let ?f = "\<lambda>(w, i). (ext_tuple attrs out_attrs x t w, i)"
  let ?SA = "{(w, i) \<in> A. ext_ok attrs x t w}"
  let ?SB = "{(w, i) \<in> B. ext_ok attrs x t w}"
  have inj: "inj_on ?f (?SA \<union> ?SB)"
  proof (rule inj_onI)
    fix p q assume p: "p \<in> ?SA \<union> ?SB" and q: "q \<in> ?SA \<union> ?SB" and eq: "?f p = ?f q"
    obtain w i where pe: "p = (w, i)" by (cases p)
    obtain w' i' where qe: "q = (w', i')" by (cases q)
    from eq pe qe have e: "ext_tuple attrs out_attrs x t w = ext_tuple attrs out_attrs x t w'"
      and ii: "i = i'" by auto
    have lw: "length w = length attrs" and lw': "length w' = length attrs"
      and ok: "ext_ok attrs x t w" and ok': "ext_ok attrs x t w'"
      using p q pe qe A B by auto
    have "w = w'" by (rule ext_tuple_inj[OF e ok ok' lw lw' d sub])
    then show "p = q" using pe qe ii by simp
  qed
  have filt: "{(w, i) \<in> A - B. ext_ok attrs x t w} = ?SA - ?SB" by auto
  have "EXTEND out_attrs attrs x t (A - B) = ?f ` (?SA - ?SB)"
    unfolding EXTEND_def filt by simp
  also have "\<dots> = ?f ` ?SA - ?f ` ?SB"
  proof (rule inj_on_image_set_diff[OF inj])
    show "?SA - ?SB \<subseteq> ?SA \<union> ?SB" by auto
    show "?SB \<subseteq> ?SA \<union> ?SB" by auto
  qed
  also have "\<dots> = EXTEND out_attrs attrs x t A - EXTEND out_attrs attrs x t B"
    unfolding EXTEND_def by simp
  finally show ?thesis .
qed

section \<open>The equality extension on per-valuation progress\<close>

text \<open>\<open>ExtendEq \<alpha> x t\<close> widens each child tuple by binding a fresh variable \<open>x\<close> to the value of the
  term \<open>t\<close>, reshaping \<open>v\<close> over \<open>attrs = fv_tra \<alpha>\<close> into \<open>ext_tuple\<close> over \<open>out_attrs =
  fv_tra (ExtendEq \<alpha> x t)\<close>.  It reuses the pure reshape combinatorics (\<open>ext_tuple\<close>, \<open>ext_ok\<close>,
  \<open>EXTEND\<close>, \<open>ext_tuple_inj\<close>) of the frozen \<open>ExtendEq\<close> theory.  Both verdicts and settledness
  claims are reshaped: a child claim \<open>Adv A\<close> becomes \<open>Adv (EXTEND A)\<close>, so the node's settled set
  is the reshaped \<open>EXTEND dn\<alpha>\<close> and its verdicts the reshaped \<open>EXTEND ooov\<alpha>\<close>.\<close>

lemma EXTEND_mono: "A \<subseteq> B \<Longrightarrow> EXTEND out_attrs attrs x t A \<subseteq> EXTEND out_attrs attrs x t B"
  by (auto simp: EXTEND_def)

lemma ext_tuple_length: "length (ext_tuple attrs out_attrs x t w) = length out_attrs"
  by (simp add: ext_tuple_def)

text \<open>Injectivity of the reshape lifts to disjointness of \<open>EXTEND\<close> images on arity-\<open>attrs\<close> sets.\<close>

lemma EXTEND_disjoint:
  assumes "A \<inter> B = {}" and "distinct attrs" and "set attrs \<subseteq> set out_attrs"
    and "\<And>w j. (w, j) \<in> A \<Longrightarrow> length w = length attrs"
    and "\<And>w j. (w, j) \<in> B \<Longrightarrow> length w = length attrs"
  shows "EXTEND out_attrs attrs x t A \<inter> EXTEND out_attrs attrs x t B = {}"
proof (rule ccontr)
  assume "EXTEND out_attrs attrs x t A \<inter> EXTEND out_attrs attrs x t B \<noteq> {}"
  then obtain u j where uA: "(u, j) \<in> EXTEND out_attrs attrs x t A"
    and uB: "(u, j) \<in> EXTEND out_attrs attrs x t B" by auto
  from uA obtain w where wA: "(w, j) \<in> A" and okw: "ext_ok attrs x t w"
    and uw: "u = ext_tuple attrs out_attrs x t w" by (auto simp: EXTEND_def)
  from uB obtain w' where wB: "(w', j) \<in> B" and okw': "ext_ok attrs x t w'"
    and uw': "u = ext_tuple attrs out_attrs x t w'" by (auto simp: EXTEND_def)
  have "w = w'"
    by (rule ext_tuple_inj[OF trans[OF uw[symmetric] uw'] okw okw'
          assms(4)[OF wA] assms(5)[OF wB] assms(2) assms(3)])
  then show False using wA wB assms(1) by auto
qed

section \<open>The settled side is a cylinder\<close>

text \<open>Verdicts extend, claims cylinder.  A verdict of the node binds \<open>x\<close> to the value of the
  term, so the verdict reshape is the image @{const EXTEND}.  A claim needs no binding: once the
  child has decided a tuple, the node's verdict is decided at EVERY value of \<open>x\<close>, true at the
  one value the term selects and false elsewhere, so the settled reshape is the full cylinder
  over the new column.  Defining it as a preimage makes every algebraic law pointwise, where the
  image form needed injectivity.\<close>

definition "CYL out_attrs attrs A =
  {(u, i). length u = length out_attrs \<and> (perm_tuple out_attrs attrs u, i) \<in> A}"

lemma CYL_empty [simp]: "CYL out_attrs attrs {} = {}"
  unfolding CYL_def by auto

lemma CYL_Un: "CYL out_attrs attrs (A \<union> B) = CYL out_attrs attrs A \<union> CYL out_attrs attrs B"
  unfolding CYL_def by auto

lemma CYL_Diff: "CYL out_attrs attrs (A - B) = CYL out_attrs attrs A - CYL out_attrs attrs B"
  unfolding CYL_def by auto

lemma CYL_mono: "A \<subseteq> B \<Longrightarrow> CYL out_attrs attrs A \<subseteq> CYL out_attrs attrs B"
  unfolding CYL_def by auto

lemma CYL_disjoint: "A \<inter> B = {} \<Longrightarrow> CYL out_attrs attrs A \<inter> CYL out_attrs attrs B = {}"
  unfolding CYL_def by auto

lemma ext_tuple_CYL:
  assumes ok: "ext_ok attrs x t w" and lw: "length w = length attrs"
    and d: "distinct attrs" and sub: "set attrs \<subseteq> set out_attrs"
  shows "((ext_tuple attrs out_attrs x t w, i) \<in> CYL out_attrs attrs A) = ((w, i) \<in> A)"
  unfolding CYL_def using ext_tuple_recover[OF ok lw d sub] by (simp add: ext_tuple_length)

primcorec extendeq_op_r ::
  "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> Formula.trm \<Rightarrow> event_data runary_operator" where
  "extendeq_op_r attrs out_attrs x t = Op (\<lambda>y. case y of
     rinput.Val k i v \<Rightarrow>
       (if ext_ok attrs x t v then [routput.Val i (ext_tuple attrs out_attrs x t v)] else [],
        extendeq_op_r attrs out_attrs x t)
   | rinput.Adv k A \<Rightarrow> ([routput.Adv (CYL out_attrs attrs A)], extendeq_op_r attrs out_attrs x t)
   | rinput.TS i s \<Rightarrow> ([], extendeq_op_r attrs out_attrs x t))"

lemma extendeq_op_r_steps:
  assumes dist: "distinct attrs" and sub: "set attrs \<subseteq> set out_attrs"
  assumes dD: "\<And>w j. (w, j) \<in> D \<Longrightarrow> length w = length attrs"
  assumes cD: "\<And>A' w j. routput.Adv A' \<in> set o\<alpha> \<Longrightarrow> (w, j) \<in> A' \<Longrightarrow> length w = length attrs"
  assumes vo: "rvalid_outputs D (length attrs) o\<alpha>"
  assumes step: "steps (extendeq_op_r attrs out_attrs x t) (map (roi (0::1)) o\<alpha>) = (out, M)"
  shows "M = extendeq_op_r attrs out_attrs x t \<and>
   rvalid_outputs (CYL out_attrs attrs D) (length out_attrs) out \<and>
   {(v, i). routput.Val i v \<in> set out} = EXTEND out_attrs attrs x t {(v, i). routput.Val i v \<in> set o\<alpha>} \<and>
   claims_of out = CYL out_attrs attrs (claims_of o\<alpha>)"
  using dD cD vo step
proof (induct o\<alpha> arbitrary: D out M)
  case Nil then show ?case by (simp add: EXTEND_def CYL_def)
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (extendeq_op_r attrs out_attrs x t) (roi (0::1) z) = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (0::1)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (extendeq_op_r attrs out_attrs x t) (map (roi (0::1)) (z # os)) = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(4) decomp by simp_all
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> D" and lv: "length v = length attrs" and vo': "rvalid_outputs D (length attrs) os"
      using Cons.prems(3) unfolding Val by auto
    have cD': "\<And>A' w j. routput.Adv A' \<in> set os \<Longrightarrow> (w, j) \<in> A' \<Longrightarrow> length w = length attrs"
      using Cons.prems(2) unfolding Val by auto
    have s1': "step (extendeq_op_r attrs out_attrs x t) (roi (0::1) z) =
                 (if ext_ok attrs x t v then [routput.Val i (ext_tuple attrs out_attrs x t v)] else [],
                  extendeq_op_r attrs out_attrs x t)"
      unfolding Val roi.simps extendeq_op_r.simps rinput.case by simp
    have o1eq: "o1 = (if ext_ok attrs x t v then [routput.Val i (ext_tuple attrs out_attrs x t v)] else [])"
      and M1eq: "M1 = extendeq_op_r attrs out_attrs x t" using s1 s1' by auto
    from Cons.hyps[OF Cons.prems(1) cD' vo' s2[unfolded M1eq]] have
      IHM: "M2 = extendeq_op_r attrs out_attrs x t" and
      IHvo: "rvalid_outputs (CYL out_attrs attrs D) (length out_attrs) o2" and
      IHval: "{(w, j). routput.Val j w \<in> set o2} = EXTEND out_attrs attrs x t {(w, j). routput.Val j w \<in> set os}" and
      IHcl: "claims_of o2 = CYL out_attrs attrs (claims_of os)" by auto
    have vo_o1: "rvalid_outputs (CYL out_attrs attrs D) (length out_attrs) o1"
    proof (cases "ext_ok attrs x t v")
      case True
      have "(ext_tuple attrs out_attrs x t v, i) \<notin> CYL out_attrs attrs D"
        using hv by (simp add: ext_tuple_CYL[OF True lv dist sub])
      then show ?thesis unfolding o1eq using True by (simp add: ext_tuple_length)
    next
      case False then show ?thesis unfolding o1eq by simp
    qed
    have rd: "rout_D (CYL out_attrs attrs D) o1 = CYL out_attrs attrs D"
      unfolding o1eq by (simp split: if_splits)
    show ?thesis
    proof (intro conjI)
      show "M = extendeq_op_r attrs out_attrs x t" using MM IHM by simp
      show "rvalid_outputs (CYL out_attrs attrs D) (length out_attrs) out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have setoutV: "{(w, j). routput.Val j w \<in> set out}
          = {(w, j). routput.Val j w \<in> set o1} \<union> {(w, j). routput.Val j w \<in> set o2}"
        unfolding OUT by auto
      show "{(w, j). routput.Val j w \<in> set out}
          = EXTEND out_attrs attrs x t {(w, j). routput.Val j w \<in> set (z # os)}"
        unfolding setoutV IHval o1eq Val by (auto simp: EXTEND_def split: if_splits)
      show "claims_of out = CYL out_attrs attrs (claims_of (z # os))"
        unfolding OUT Val o1eq using IHcl by (auto simp: claims_of_append CYL_def split: if_splits)
    qed
  next
    case (Adv A)
    have hA: "A \<inter> D = {}" and vo': "rvalid_outputs (D \<union> A) (length attrs) os"
      using Cons.prems(3) unfolding Adv by auto
    have lA: "\<And>w j. (w, j) \<in> A \<Longrightarrow> length w = length attrs"
      using Cons.prems(2) unfolding Adv by auto
    have cD': "\<And>A' w j. routput.Adv A' \<in> set os \<Longrightarrow> (w, j) \<in> A' \<Longrightarrow> length w = length attrs"
      using Cons.prems(2) unfolding Adv by auto
    have dDA: "\<And>w j. (w, j) \<in> D \<union> A \<Longrightarrow> length w = length attrs"
      using Cons.prems(1) lA by auto
    have s1': "step (extendeq_op_r attrs out_attrs x t) (roi (0::1) z) =
                 ([routput.Adv (CYL out_attrs attrs A)], extendeq_op_r attrs out_attrs x t)"
      unfolding Adv roi.simps extendeq_op_r.simps rinput.case by simp
    have o1eq: "o1 = [routput.Adv (CYL out_attrs attrs A)]"
      and M1eq: "M1 = extendeq_op_r attrs out_attrs x t" using s1 s1' by auto
    from Cons.hyps[OF dDA cD' vo' s2[unfolded M1eq]] have
      IHM: "M2 = extendeq_op_r attrs out_attrs x t" and
      IHvo: "rvalid_outputs (CYL out_attrs attrs (D \<union> A)) (length out_attrs) o2" and
      IHval: "{(w, j). routput.Val j w \<in> set o2} = EXTEND out_attrs attrs x t {(w, j). routput.Val j w \<in> set os}" and
      IHcl: "claims_of o2 = CYL out_attrs attrs (claims_of os)" by auto
    have disj: "CYL out_attrs attrs A \<inter> CYL out_attrs attrs D = {}"
      by (rule CYL_disjoint[OF hA])
    have un: "CYL out_attrs attrs (D \<union> A) = CYL out_attrs attrs D \<union> CYL out_attrs attrs A"
      by (simp add: CYL_Un)
    show ?thesis
    proof (intro conjI)
      show "M = extendeq_op_r attrs out_attrs x t" using MM IHM by simp
      show "rvalid_outputs (CYL out_attrs attrs D) (length out_attrs) out"
        unfolding OUT o1eq rvalid_outputs_append_iff using disj IHvo[unfolded un]
        by (simp add: Int_commute)
      have setoutA: "{(w, j). routput.Val j w \<in> set out}
          = {(w, j). routput.Val j w \<in> set o1} \<union> {(w, j). routput.Val j w \<in> set o2}"
        unfolding OUT by auto
      show "{(w, j). routput.Val j w \<in> set out}
          = EXTEND out_attrs attrs x t {(w, j). routput.Val j w \<in> set (z # os)}"
        unfolding setoutA IHval o1eq Adv by (auto simp: EXTEND_def)
      show "claims_of out = CYL out_attrs attrs (claims_of (z # os))"
        unfolding OUT Adv o1eq using IHcl by (simp add: claims_of_append CYL_Un)
    qed
  qed
qed

lemma extendeq_op_r_rii:
  "steps (extendeq_op_r attrs out_attrs x t) (rii y @ ys) = steps (extendeq_op_r attrs out_attrs x t) ys"
proof (cases y)
  case (TS i s)
  have "step (extendeq_op_r attrs out_attrs x t) (rinput.TS i s) = ([], extendeq_op_r attrs out_attrs x t)"
    unfolding extendeq_op_r.simps rinput.case by simp
  then show ?thesis unfolding TS by (simp add: steps_Cons)
qed simp_all

end
