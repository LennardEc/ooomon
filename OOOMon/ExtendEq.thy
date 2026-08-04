theory ExtendEq
  imports OpsCommon
begin

section \<open>The abstract EXTEND set and its injectivity\<close>

text \<open>The widening transform, the side condition that makes it total, and the recovery chain
  \<open>ext_tuple_recover\<close> \<open>\<rightarrow>\<close> \<open>ext_tuple_inj\<close>
  \<open>\<rightarrow>\<close> \<open>EXTEND_Diff\<close> that turns injectivity into the difference law
  the batch theorem needs.\<close>

definition "ext_tuple attrs out_attrs x t w =
  map (the \<circ> ((Map.empty(attrs [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(attrs [\<mapsto>] w)) t))) out_attrs"

definition "ext_ok attrs x t w =
  (x \<notin> set attrs \<or> (Map.empty(attrs [\<mapsto>] w)) x = Some (eval_trm (Map.empty(attrs [\<mapsto>] w)) t))"

definition "EXTEND out_attrs attrs x t A =
  (\<lambda>(w, i). (ext_tuple attrs out_attrs x t w, i)) ` {(w, i) \<in> A. ext_ok attrs x t w}"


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


section \<open>The operator\<close>

text \<open>A relay that widens each child tuple with one derived column.  Like FilterEq it relays
  completion claims verbatim and holds no state, so there is no GC question.\<close>

primcorec extendeq_op ::
  "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> Formula.trm \<Rightarrow> event_data unary_op" where
  "extendeq_op attrs out_attrs x t = Op (\<lambda>ev. case ev of
       Val k i v \<Rightarrow>
         ((if ext_ok attrs x t v then [oVal i (ext_tuple attrs out_attrs x t v)] else []),
          extendeq_op attrs out_attrs x t)
     | TS i t' \<Rightarrow> ([], extendeq_op attrs out_attrs x t)
     | Cmp k lo hi \<Rightarrow> ([oCmp lo hi], extendeq_op attrs out_attrs x t))"

lemma extendeq_op_Cmp:
  "step (extendeq_op attrs out_attrs x t) (Cmp k lo hi) = ([oCmp lo hi], extendeq_op attrs out_attrs x t)"
  by simp

section \<open>Completion: the child's delta is the composite's delta\<close>

lemma extendeq_op_completion:
  assumes "{lo ..< hi} = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
  shows "completion_ok \<pi> \<pi>' (fst (step (extendeq_op attrs out_attrs x t) (Cmp k lo hi)))
           (ExtendEq \<alpha> x t)"
  unfolding completion_ok_def using assms by simp

section \<open>The per-token verdict transform\<close>

lemma extendeq_op_verdict_step:
  "{(w, j). oVal j w \<in> set (fst (step (extendeq_op attrs out_attrs x t) (Val k i v)))}
   = EXTEND out_attrs attrs x t {(v, i)}"
  by (auto simp: EXTEND_def)

lemma extendeq_op_announces_Val:
  "announced (fst (step (extendeq_op attrs out_attrs x t) (Val k i v))) = {}"
  by simp

section \<open>The batch verdict\<close>

lemma extendeq_op_steps:
  "valid_outputs D (length attrs) outs \<Longrightarrow>
   steps (extendeq_op attrs out_attrs x t) (map (oi k\<^sub>0) outs) = (out, M) \<Longrightarrow>
   valid_outputs D (length out_attrs) out \<and>
   M = extendeq_op attrs out_attrs x t \<and>
   {(v, i). oVal i v \<in> set out} = EXTEND out_attrs attrs x t {(v, i). oVal i v \<in> set outs} \<and>
   announced out = announced outs"
proof (induct outs arbitrary: D out M)
  case Nil
  thus ?case by (auto simp: EXTEND_def)
next
  case (Cons y outs)
  obtain o1 M1 where s1: "step (extendeq_op attrs out_attrs x t) (oi k\<^sub>0 y) = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
  from Cons.prems(2) s1 s2 have outM: "out = o1 @ o2" "M = M2" by (simp_all add: steps_Cons)
  have M1: "M1 = extendeq_op attrs out_attrs x t" using s1 by (cases y) (auto split: if_splits)
  show ?case
  proof (cases y)
    case (oVal j w)
    from Cons.prems(1) oVal have vo: "valid_outputs D (length attrs) outs"
      and fr: "j \<notin> D" by simp_all
    have o1: "o1 = (if ext_ok attrs x t w then [oVal j (ext_tuple attrs out_attrs x t w)] else [])"
      using s1 oVal by (auto split: if_splits)
    from Cons.hyps[OF vo s2[unfolded M1]] obtain
        vo2: "valid_outputs D (length out_attrs) o2"
      and M2: "M2 = extendeq_op attrs out_attrs x t"
      and val2: "{(v, i). oVal i v \<in> set o2} = EXTEND out_attrs attrs x t {(v, i). oVal i v \<in> set outs}"
      and ann2: "announced o2 = announced outs" by blast
    have EX: "EXTEND out_attrs attrs x t {(v, i). oVal i v \<in> set (y # outs)}
            = (if ext_ok attrs x t w then insert (ext_tuple attrs out_attrs x t w, j) else id)
                (EXTEND out_attrs attrs x t {(v, i). oVal i v \<in> set outs})"
      by (auto simp: oVal EXTEND_def)
    show ?thesis unfolding outM EX
      using vo2 fr M2 val2 ann2 by (auto simp: o1 oVal ext_tuple_def)
  next
    case (oCmp lo hi)
    from Cons.prems(1) oCmp have le: "lo \<le> hi" and dj: "{lo ..< hi} \<inter> D = {}"
      and vo: "valid_outputs (D \<union> {lo ..< hi}) (length attrs) outs" by simp_all
    have o1: "o1 = [oCmp lo hi]" using s1 oCmp by simp
    from Cons.hyps[OF vo s2[unfolded M1]] obtain
        vo2: "valid_outputs (D \<union> {lo ..< hi}) (length out_attrs) o2"
      and M2: "M2 = extendeq_op attrs out_attrs x t"
      and val2: "{(v, i). oVal i v \<in> set o2} = EXTEND out_attrs attrs x t {(v, i). oVal i v \<in> set outs}"
      and ann2: "announced o2 = announced outs" by blast
    have EX: "EXTEND out_attrs attrs x t {(v, i). oVal i v \<in> set (y # outs)}
            = EXTEND out_attrs attrs x t {(v, i). oVal i v \<in> set outs}" by (auto simp: oCmp EXTEND_def)
    show ?thesis unfolding outM EX
      using vo2 le dj M2 val2 ann2 by (auto simp: o1 oCmp)
  qed
qed

text \<open>Exists is not a relay: it deduplicates, so its correctness statement subtracts what the
  operator has ALREADY emitted, recorded in \<^const>\<open>emitted\<close>.  Over a batch the emitted set
  is the child's image under EXISTS minus that history, and the buffer grows to absorb it.  The
  key set identity is \<open>X \<union> (Y - rb - X) = X \<union> (Y - rb)\<close>, i.e. re-adding the freshly
  emitted tuples to the tail's complement changes nothing.\<close>

section \<open>Spec-level verdict law\<close>

lemma oooverdicts_ExtendEq:
  assumes fvt: "Formula.fv_trm t \<subseteq> FV_tra \<alpha>"
  shows "oooverdicts \<pi> (ExtendEq \<alpha> x t)
       = EXTEND (fv_tra (ExtendEq \<alpha> x t)) (fv_tra \<alpha>) x t (oooverdicts \<pi> \<alpha>)"
proof -
  have OA: "set (fv_tra (ExtendEq \<alpha> x t)) = insert x (FV_tra \<alpha>)"
    by (rule fv_tra_ExtendEq_set[OF fvt])
  show ?thesis
  proof (intro set_eqI iffI)
    fix p assume "p \<in> oooverdicts \<pi> (ExtendEq \<alpha> x t)"
    then obtain v i where p: "p = (map (the \<circ> v) (fv_tra (ExtendEq \<alpha> x t)), i)"
      and ooomon: "ooomon \<pi> v i \<alpha>" and ext: "the (v x) = eval_trm v t"
      and dom: "insert x (FV_tra \<alpha>) \<subseteq> dom v"
      unfolding oooverdicts_def using OA by auto
    have subv: "FV_tra \<alpha> \<subseteq> dom v" using dom by auto
    define w where "w = map (the \<circ> v) (fv_tra \<alpha>)"
    have wmem: "(w, i) \<in> oooverdicts \<pi> \<alpha>" unfolding oooverdicts_def w_def using ooomon subv by auto
    have recon: "(Map.empty(fv_tra \<alpha> [\<mapsto>] w)) a = v a" if "a \<in> FV_tra \<alpha>" for a
      unfolding w_def by (rule recon_valuation[OF subv that])
    have evalm: "eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t = eval_trm v t"
      unfolding w_def by (rule eval_trm_tuple[OF fvt subv])
    have ok: "ext_ok (fv_tra \<alpha>) x t w"
    proof (cases "x \<in> FV_tra \<alpha>")
      case True
      have "(Map.empty(fv_tra \<alpha> [\<mapsto>] w)) x = v x" using recon True by simp
      also have "\<dots> = Some (the (v x))" using dom by (metis domIff insertI1 option.collapse subsetD)
      also have "\<dots> = Some (eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)" using ext evalm by simp
      finally show ?thesis unfolding ext_ok_def by simp
    next
      case False then show ?thesis unfolding ext_ok_def by simp
    qed
    have m'v: "((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)) a = v a"
      if a: "a \<in> insert x (FV_tra \<alpha>)" for a
    proof (cases "a = x")
      case True
      have "((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)) x
          = Some (eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)" by simp
      also have "\<dots> = Some (the (v x))" using evalm ext by simp
      also have "\<dots> = v x" using dom by (metis domIff insertI1 option.collapse subsetD)
      finally show ?thesis using True by simp
    next
      case False with a have "a \<in> FV_tra \<alpha>" by simp
      then show ?thesis using recon False by simp
    qed
    have tupF: "ext_tuple (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t w = map (the \<circ> v) (fv_tra (ExtendEq \<alpha> x t))"
      unfolding ext_tuple_def
    proof (intro list.map_cong0)
      fix a assume "a \<in> set (fv_tra (ExtendEq \<alpha> x t))"
      then have "a \<in> insert x (FV_tra \<alpha>)" using fvt by auto
      then show "(the \<circ> ((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t))) a = (the \<circ> v) a"
        using m'v by (simp add: comp_def)
    qed
    have pe: "p = (ext_tuple (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t w, i)" using p tupF by simp
    show "p \<in> EXTEND (fv_tra (ExtendEq \<alpha> x t)) (fv_tra \<alpha>) x t (oooverdicts \<pi> \<alpha>)"
      unfolding EXTEND_def using wmem ok pe by auto
  next
    fix p assume "p \<in> EXTEND (fv_tra (ExtendEq \<alpha> x t)) (fv_tra \<alpha>) x t (oooverdicts \<pi> \<alpha>)"
    then obtain w i where p: "p = (ext_tuple (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t w, i)"
      and wmem: "(w, i) \<in> oooverdicts \<pi> \<alpha>" and ok: "ext_ok (fv_tra \<alpha>) x t w"
      unfolding EXTEND_def by auto
    from wmem obtain v' where wv: "w = map (the \<circ> v') (fv_tra \<alpha>)" and ooomon: "ooomon \<pi> v' i \<alpha>"
      and dom': "FV_tra \<alpha> \<subseteq> dom v'" unfolding oooverdicts_def by auto
    have recon: "(Map.empty(fv_tra \<alpha> [\<mapsto>] w)) a = v' a" if "a \<in> FV_tra \<alpha>" for a
      unfolding wv by (rule recon_valuation[OF dom' that])
    have lw: "length w = length (fv_tra \<alpha>)" by (simp add: wv)
    have domm: "dom (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) = FV_tra \<alpha>" using lw by simp
    have evalm: "eval_trm ((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)) t
               = eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t"
    proof (rule eval_trm_cong, rule ballI)
      fix y assume "y \<in> fv_trm t"
      with fvt have "y \<in> FV_tra \<alpha>" by auto
      then show "((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)) y
               = (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) y"
        using ok unfolding ext_ok_def by auto
    qed
    have monm: "ooomon \<pi> ((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)) i \<alpha>"
    proof -
      have "ooomon \<pi> ((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)) i \<alpha>
          = ooomon \<pi> v' i \<alpha>"
      proof (rule ooomon_cong, rule ballI)
        fix a assume a: "a \<in> FV_tra \<alpha>"
        show "((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)) a = v' a"
        proof (cases "a = x")
          case True
          have "(Map.empty(fv_tra \<alpha> [\<mapsto>] w)) x = Some (eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)"
            using ok a True unfolding ext_ok_def by auto
          then show ?thesis using recon a True by simp
        next
          case False then show ?thesis using recon a by simp
        qed
      qed
      with ooomon show ?thesis by simp
    qed
    have extm: "the (((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)) x)
              = eval_trm ((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)) t"
      using evalm by simp
    have domm': "insert x (FV_tra \<alpha>) \<subseteq> dom ((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t))"
      using domm by auto
    have tuple: "map (the \<circ> ((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t))) (fv_tra (ExtendEq \<alpha> x t))
               = ext_tuple (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t w"
      by (simp add: ext_tuple_def)
    have "(ext_tuple (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t w, i) \<in> oooverdicts \<pi> (ExtendEq \<alpha> x t)"
      unfolding oooverdicts_def using monm extm domm' OA tuple
      by (metis (mono_tags, lifting) mem_Collect_eq ooomon.simps(3))
    then show "p \<in> oooverdicts \<pi> (ExtendEq \<alpha> x t)" using p by simp
  qed
qed

section \<open>Assembly: the composite obligation from the child's\<close>

text \<open>Same shape as the FilterEq assembly, with one extra step: \<open>EXTEND_Diff\<close> is
  conditional, because widening a tuple is only injective once the tuples all have the child's
  width and the child's attributes are a sub-list of the output's.  Both conditions come for
  free here: \<open>oooverdicts_length\<close> gives the widths, and the ExtendEq free-variable set is
  the child's plus the bound variable.  This is where the ExtendEq assembly genuinely differs
  from the FilterEq one, and the difference is a property of the transform, not of progress.\<close>

theorem extendeq_op_step_ok:
  assumes child: "step_ok \<pi> \<pi>' outs \<alpha>"
      and attrs: "attrs = fv_tra \<alpha>"
      and outa: "out_attrs = fv_tra (ExtendEq \<alpha> x t)"
      and fvt: "Formula.fv_trm t \<subseteq> FV_tra \<alpha>"
      and steps: "steps (extendeq_op attrs out_attrs x t) (map (oi k\<^sub>0) outs) = (out, M)"
  shows "step_ok \<pi> \<pi>' out (ExtendEq \<alpha> x t)"
proof -
  from child have cv: "{(v, i). oVal i v \<in> set outs} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and cc: "announced outs = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
    and cl: "valid_outputs (compl_set \<pi> \<alpha>) (length (fv_tra \<alpha>)) outs"
    unfolding step_ok_def by auto
  have cl': "valid_outputs (compl_set \<pi> \<alpha>) (length attrs) outs" using cl attrs by simp
  note ES = extendeq_op_steps[OF cl' steps]
  have out_legal: "valid_outputs (compl_set \<pi> \<alpha>) (length out_attrs) out" using ES by blast
  have out_val: "{(v, i). oVal i v \<in> set out}
               = EXTEND out_attrs attrs x t {(v, i). oVal i v \<in> set outs}" using ES by blast
  have out_ann: "announced out = announced outs" using ES by blast
  have len': "\<And>w j. (w, j) \<in> oooverdicts \<pi>' \<alpha> \<Longrightarrow> length w = length attrs"
    using oooverdicts_length attrs by simp
  have len: "\<And>w j. (w, j) \<in> oooverdicts \<pi> \<alpha> \<Longrightarrow> length w = length attrs"
    using oooverdicts_length attrs by simp
  have dattrs: "distinct attrs" using attrs by simp
  have sub: "set attrs \<subseteq> set out_attrs"
    using attrs outa fvt by (auto simp: fv_tra_ExtendEq_set)
  show ?thesis unfolding step_ok_def
  proof (intro conjI)
    show "{(v, i). oVal i v \<in> set out}
        = oooverdicts \<pi>' (ExtendEq \<alpha> x t) - oooverdicts \<pi> (ExtendEq \<alpha> x t)"
      unfolding out_val cv oooverdicts_ExtendEq[OF fvt]
      using EXTEND_Diff[OF len' len dattrs sub] attrs outa by simp
    show "announced out = compl_set \<pi>' (ExtendEq \<alpha> x t) - compl_set \<pi> (ExtendEq \<alpha> x t)"
      unfolding out_ann cc by simp
    show "valid_outputs (compl_set \<pi> (ExtendEq \<alpha> x t))
            (length (fv_tra (ExtendEq \<alpha> x t))) out"
      using out_legal unfolding outa by simp
  qed
qed

end
