theory ExtendEqRefined
  imports BaseRefined
begin

section ‹Pure extend-tuple combinatorics (decoupled copy from the frozen ExtendEq theory)›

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

section ‹The equality extension on per-valuation progress›

text ‹‹ExtendEq α x t› widens each child tuple by binding a fresh variable ‹x› to the value of the
  term ‹t›, reshaping ‹v› over ‹attrs = fv_tra α› into ‹ext_tuple› over ‹out_attrs =
  fv_tra (ExtendEq α x t)›.  It reuses the pure reshape combinatorics (‹ext_tuple›, ‹ext_ok›,
  ‹EXTEND›, ‹ext_tuple_inj›) of the frozen ‹ExtendEq› theory.  Both verdicts and settledness
  claims are reshaped: a child claim ‹Adv A› becomes ‹Adv (EXTEND A)›, so the node's settled set
  is the reshaped ‹EXTEND dnα› and its verdicts the reshaped ‹EXTEND ooovα›.›

lemma EXTEND_mono: "A ⊆ B ⟹ EXTEND out_attrs attrs x t A ⊆ EXTEND out_attrs attrs x t B"
  by (auto simp: EXTEND_def)

lemma ext_tuple_length: "length (ext_tuple attrs out_attrs x t w) = length out_attrs"
  by (simp add: ext_tuple_def)

text ‹Injectivity of the reshape lifts to disjointness of ‹EXTEND› images on arity-‹attrs› sets.›

lemma EXTEND_disjoint:
  assumes "A ∩ B = {}" and "distinct attrs" and "set attrs ⊆ set out_attrs"
    and "⋀w j. (w, j) ∈ A ⟹ length w = length attrs"
    and "⋀w j. (w, j) ∈ B ⟹ length w = length attrs"
  shows "EXTEND out_attrs attrs x t A ∩ EXTEND out_attrs attrs x t B = {}"
proof (rule ccontr)
  assume "EXTEND out_attrs attrs x t A ∩ EXTEND out_attrs attrs x t B ≠ {}"
  then obtain u j where uA: "(u, j) ∈ EXTEND out_attrs attrs x t A"
    and uB: "(u, j) ∈ EXTEND out_attrs attrs x t B" by auto
  from uA obtain w where wA: "(w, j) ∈ A" and okw: "ext_ok attrs x t w"
    and uw: "u = ext_tuple attrs out_attrs x t w" by (auto simp: EXTEND_def)
  from uB obtain w' where wB: "(w', j) ∈ B" and okw': "ext_ok attrs x t w'"
    and uw': "u = ext_tuple attrs out_attrs x t w'" by (auto simp: EXTEND_def)
  have "w = w'"
    by (rule ext_tuple_inj[OF trans[OF uw[symmetric] uw'] okw okw'
          assms(4)[OF wA] assms(5)[OF wB] assms(2) assms(3)])
  then show False using wA wB assms(1) by auto
qed

primcorec extendeq_op_r ::
  "nat list ⇒ nat list ⇒ nat ⇒ Formula.trm ⇒ event_data runary_operator" where
  "extendeq_op_r attrs out_attrs x t = Op (λy. case y of
     rinput.Val k i v ⇒
       (if ext_ok attrs x t v then [routput.Val i (ext_tuple attrs out_attrs x t v)] else [],
        extendeq_op_r attrs out_attrs x t)
   | rinput.Adv k A ⇒ ([routput.Adv (EXTEND out_attrs attrs x t A)], extendeq_op_r attrs out_attrs x t)
   | rinput.TS i s ⇒ ([], extendeq_op_r attrs out_attrs x t))"

lemma extendeq_op_r_steps:
  assumes dist: "distinct attrs" and sub: "set attrs ⊆ set out_attrs"
  assumes dD: "⋀w j. (w, j) ∈ D ⟹ length w = length attrs"
  assumes cD: "⋀A' w j. routput.Adv A' ∈ set oα ⟹ (w, j) ∈ A' ⟹ length w = length attrs"
  assumes vo: "rvalid_outputs D (length attrs) oα"
  assumes step: "steps (extendeq_op_r attrs out_attrs x t) (map (roi (0::1)) oα) = (out, M)"
  shows "M = extendeq_op_r attrs out_attrs x t ∧
   rvalid_outputs (EXTEND out_attrs attrs x t D) (length out_attrs) out ∧
   {(v, i). routput.Val i v ∈ set out} = EXTEND out_attrs attrs x t {(v, i). routput.Val i v ∈ set oα} ∧
   claims_of out = EXTEND out_attrs attrs x t (claims_of oα)"
  using dD cD vo step
proof (induct oα arbitrary: D out M)
  case Nil then show ?case by (simp add: EXTEND_def)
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
    have hv: "(v, i) ∉ D" and lv: "length v = length attrs" and vo': "rvalid_outputs D (length attrs) os"
      using Cons.prems(3) unfolding Val by auto
    have cD': "⋀A' w j. routput.Adv A' ∈ set os ⟹ (w, j) ∈ A' ⟹ length w = length attrs"
      using Cons.prems(2) unfolding Val by auto
    have s1': "step (extendeq_op_r attrs out_attrs x t) (roi (0::1) z) =
                 (if ext_ok attrs x t v then [routput.Val i (ext_tuple attrs out_attrs x t v)] else [],
                  extendeq_op_r attrs out_attrs x t)"
      unfolding Val roi.simps extendeq_op_r.simps rinput.case by simp
    have o1eq: "o1 = (if ext_ok attrs x t v then [routput.Val i (ext_tuple attrs out_attrs x t v)] else [])"
      and M1eq: "M1 = extendeq_op_r attrs out_attrs x t" using s1 s1' by auto
    from Cons.hyps[OF Cons.prems(1) cD' vo' s2[unfolded M1eq]] have
      IHM: "M2 = extendeq_op_r attrs out_attrs x t" and
      IHvo: "rvalid_outputs (EXTEND out_attrs attrs x t D) (length out_attrs) o2" and
      IHval: "{(w, j). routput.Val j w ∈ set o2} = EXTEND out_attrs attrs x t {(w, j). routput.Val j w ∈ set os}" and
      IHcl: "claims_of o2 = EXTEND out_attrs attrs x t (claims_of os)" by auto
    have notin: "ext_tuple attrs out_attrs x t v ∉ (λw. ext_tuple attrs out_attrs x t w) ` {w. (w, i) ∈ D ∧ ext_ok attrs x t w}"
      if okv: "ext_ok attrs x t v"
    proof
      assume "ext_tuple attrs out_attrs x t v ∈ (λw. ext_tuple attrs out_attrs x t w) ` {w. (w, i) ∈ D ∧ ext_ok attrs x t w}"
      then obtain w where wD: "(w, i) ∈ D" and okw: "ext_ok attrs x t w"
        and eq: "ext_tuple attrs out_attrs x t v = ext_tuple attrs out_attrs x t w" by auto
      have "v = w" by (rule ext_tuple_inj[OF eq okv okw lv Cons.prems(1)[OF wD] dist sub])
      then show False using wD hv by simp
    qed
    have vo_o1: "rvalid_outputs (EXTEND out_attrs attrs x t D) (length out_attrs) o1"
      unfolding o1eq using notin by (auto simp: ext_tuple_length EXTEND_def)
    have rd: "rout_D (EXTEND out_attrs attrs x t D) o1 = EXTEND out_attrs attrs x t D"
      unfolding o1eq by (simp split: if_splits)
    show ?thesis
    proof (intro conjI)
      show "M = extendeq_op_r attrs out_attrs x t" using MM IHM by simp
      show "rvalid_outputs (EXTEND out_attrs attrs x t D) (length out_attrs) out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have setoutV: "{(w, j). routput.Val j w ∈ set out}
          = {(w, j). routput.Val j w ∈ set o1} ∪ {(w, j). routput.Val j w ∈ set o2}"
        unfolding OUT by auto
      show "{(w, j). routput.Val j w ∈ set out}
          = EXTEND out_attrs attrs x t {(w, j). routput.Val j w ∈ set (z # os)}"
        unfolding setoutV IHval o1eq Val by (auto simp: EXTEND_def split: if_splits)
      show "claims_of out = EXTEND out_attrs attrs x t (claims_of (z # os))"
        unfolding OUT Val o1eq using IHcl by (auto simp: claims_of_append EXTEND_def split: if_splits)
    qed
  next
    case (Adv A)
    have hA: "A ∩ D = {}" and vo': "rvalid_outputs (D ∪ A) (length attrs) os"
      using Cons.prems(3) unfolding Adv by auto
    have lA: "⋀w j. (w, j) ∈ A ⟹ length w = length attrs"
      using Cons.prems(2) unfolding Adv by auto
    have cD': "⋀A' w j. routput.Adv A' ∈ set os ⟹ (w, j) ∈ A' ⟹ length w = length attrs"
      using Cons.prems(2) unfolding Adv by auto
    have dDA: "⋀w j. (w, j) ∈ D ∪ A ⟹ length w = length attrs"
      using Cons.prems(1) lA by auto
    have s1': "step (extendeq_op_r attrs out_attrs x t) (roi (0::1) z) =
                 ([routput.Adv (EXTEND out_attrs attrs x t A)], extendeq_op_r attrs out_attrs x t)"
      unfolding Adv roi.simps extendeq_op_r.simps rinput.case by simp
    have o1eq: "o1 = [routput.Adv (EXTEND out_attrs attrs x t A)]"
      and M1eq: "M1 = extendeq_op_r attrs out_attrs x t" using s1 s1' by auto
    from Cons.hyps[OF dDA cD' vo' s2[unfolded M1eq]] have
      IHM: "M2 = extendeq_op_r attrs out_attrs x t" and
      IHvo: "rvalid_outputs (EXTEND out_attrs attrs x t (D ∪ A)) (length out_attrs) o2" and
      IHval: "{(w, j). routput.Val j w ∈ set o2} = EXTEND out_attrs attrs x t {(w, j). routput.Val j w ∈ set os}" and
      IHcl: "claims_of o2 = EXTEND out_attrs attrs x t (claims_of os)" by auto
    have disj: "EXTEND out_attrs attrs x t A ∩ EXTEND out_attrs attrs x t D = {}"
      by (rule EXTEND_disjoint[OF hA dist sub lA Cons.prems(1)])
    have un: "EXTEND out_attrs attrs x t (D ∪ A) = EXTEND out_attrs attrs x t D ∪ EXTEND out_attrs attrs x t A"
      by (simp add: EXTEND_Un)
    show ?thesis
    proof (intro conjI)
      show "M = extendeq_op_r attrs out_attrs x t" using MM IHM by simp
      show "rvalid_outputs (EXTEND out_attrs attrs x t D) (length out_attrs) out"
        unfolding OUT o1eq rvalid_outputs_append_iff using disj IHvo[unfolded un]
        by (simp add: Int_commute)
      have setoutA: "{(w, j). routput.Val j w ∈ set out}
          = {(w, j). routput.Val j w ∈ set o1} ∪ {(w, j). routput.Val j w ∈ set o2}"
        unfolding OUT by auto
      show "{(w, j). routput.Val j w ∈ set out}
          = EXTEND out_attrs attrs x t {(w, j). routput.Val j w ∈ set (z # os)}"
        unfolding setoutA IHval o1eq Adv by (auto simp: EXTEND_def)
      show "claims_of out = EXTEND out_attrs attrs x t (claims_of (z # os))"
        unfolding OUT Adv o1eq using IHcl by (simp add: claims_of_append EXTEND_Un)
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
