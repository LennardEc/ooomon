theory ExtendEq
  imports
    Base
begin
definition "ext_tuple attrs out_attrs x t w =
  map (the \<circ> ((Map.empty(attrs [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(attrs [\<mapsto>] w)) t))) out_attrs"

definition "ext_ok attrs x t w =
  (x \<notin> set attrs \<or> (Map.empty(attrs [\<mapsto>] w)) x = Some (eval_trm (Map.empty(attrs [\<mapsto>] w)) t))"

primcorec extendeq_op :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> Formula.trm \<Rightarrow> event_data unary_operator" where
  "extendeq_op attrs out_attrs x t = Op (\<lambda>i. case i of
      input.Val k i w \<Rightarrow>
        (if ext_ok attrs x t w
         then ([output.Val i (ext_tuple attrs out_attrs x t w)], extendeq_op attrs out_attrs x t)
         else ([], extendeq_op attrs out_attrs x t))
    | input.Adv k i \<Rightarrow> ([output.Adv i], extendeq_op attrs out_attrs x t)
    | input.TS i s \<Rightarrow> ([], extendeq_op attrs out_attrs x t))"


definition "EXTEND out_attrs attrs x t A =
  (\<lambda>(w, i). (ext_tuple attrs out_attrs x t w, i)) ` {(w, i) \<in> A. ext_ok attrs x t w}"

lemma EXTEND_Un: "EXTEND out_attrs attrs x t (A \<union> B) = EXTEND out_attrs attrs x t A \<union> EXTEND out_attrs attrs x t B"
  unfolding EXTEND_def by auto

lemma extendeq_op_steps:
  "valid_outputs wmi (length attrs) outs \<Longrightarrow>
   steps (extendeq_op attrs out_attrs x t) (map (oi k\<^sub>0) outs) = (out, M) \<Longrightarrow>
   valid_outputs wmi (length out_attrs) out \<and>
   M = extendeq_op attrs out_attrs x t \<and>
   {(v, i). output.Val i v \<in> set out} = EXTEND out_attrs attrs x t {(v, i). output.Val i v \<in> set outs} \<and>
   valid_Adv {i. output.Adv i \<in> set out} wmi (Max (insert wmi {i. output.Adv i \<in> set outs}))"
proof (induct outs arbitrary: wmi out M)
  case Nil
  then show ?case by (auto simp: EXTEND_def)
next
  case (Cons y outs)
  have fin: "finite {i. output.Adv i \<in> set outs}"
    by (rule finite_subset[of _ "tp_of ` set outs"]) (force simp: image_iff)+
  show ?case
  proof (cases y)
    case (Val j w)
    from Cons.prems(1) Val have wmj: "wmi \<le> j" and lw: "length w = length attrs"
      and vo: "valid_outputs wmi (length attrs) outs" by auto
    obtain o1 M1 where s1: "step (extendeq_op attrs out_attrs x t) (input.Val k\<^sub>0 j w) = (o1, M1)" by fastforce
    obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
    from Cons.prems(2) Val s1 s2 have outM: "out = o1 @ o2" "M = M2" by (simp_all add: steps_Cons)
    have o1: "o1 = (if ext_ok attrs x t w then [output.Val j (ext_tuple attrs out_attrs x t w)] else [])"
      and M1: "M1 = extendeq_op attrs out_attrs x t"
      using s1 by (auto simp: extendeq_op.simps Let_def split: if_splits)
    from Cons.hyps[OF vo s2[unfolded M1]] obtain
      vo2: "valid_outputs wmi (length out_attrs) o2"
      and M2: "M2 = extendeq_op attrs out_attrs x t"
      and val2: "{(v, i). output.Val i v \<in> set o2} = EXTEND out_attrs attrs x t {(v, i). output.Val i v \<in> set outs}"
      and adv2: "valid_Adv {i. output.Adv i \<in> set o2} wmi (Max (insert wmi {i. output.Adv i \<in> set outs}))"
      by blast
    have EX: "EXTEND out_attrs attrs x t {(v, i). output.Val i v \<in> set (y # outs)}
            = (if ext_ok attrs x t w then insert (ext_tuple attrs out_attrs x t w, j) else id)
                (EXTEND out_attrs attrs x t {(v, i). output.Val i v \<in> set outs})"
      by (auto simp: Val EXTEND_def)
    have AD: "{i. output.Adv i \<in> set (y # outs)} = {i. output.Adv i \<in> set outs}" by (auto simp: Val)
    show ?thesis unfolding outM EX AD
      by (intro conjI)
         (use vo2 wmj M2 val2 adv2 in \<open>auto simp: o1 ext_tuple_def\<close>)
  next
    case (Adv j)
    from Cons.prems(1) Adv have wmj: "wmi < j" and vo: "valid_outputs j (length attrs) outs" by auto
    obtain o1 M1 where s1: "step (extendeq_op attrs out_attrs x t) (input.Adv k\<^sub>0 j) = (o1, M1)" by fastforce
    obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
    from Cons.prems(2) Adv s1 s2 have outM: "out = o1 @ o2" "M = M2"
       apply (metis (no_types, lifting) fst_conv list.simps(9) oi.simps(2) snd_conv split_beta steps_Cons)
      by (metis (no_types, lifting) Adv Cons.prems(2) list.simps(9) oi.simps(2) s1 s2 snd_conv split_beta steps_Cons)
    have o1: "o1 = [output.Adv j]" and M1: "M1 = extendeq_op attrs out_attrs x t" using s1 by simp_all
    from Cons.hyps[OF vo s2[unfolded M1]] obtain
      vo2: "valid_outputs j (length out_attrs) o2"
      and M2: "M2 = extendeq_op attrs out_attrs x t"
      and val2: "{(v, i). output.Val i v \<in> set o2} = EXTEND out_attrs attrs x t {(v, i). output.Val i v \<in> set outs}"
      and adv2: "valid_Adv {i. output.Adv i \<in> set o2} j (Max (insert j {i. output.Adv i \<in> set outs}))"
      by blast
    have EX: "EXTEND out_attrs attrs x t {(v, i). output.Val i v \<in> set (y # outs)}
            = EXTEND out_attrs attrs x t {(v, i). output.Val i v \<in> set outs}" by (auto simp: Adv EXTEND_def)
    have AD: "{i. output.Adv i \<in> set (y # outs)} = insert j {i. output.Adv i \<in> set outs}" by (auto simp: Adv)
    have MX: "Max (insert wmi (insert j {i. output.Adv i \<in> set outs})) = Max (insert j {i. output.Adv i \<in> set outs})"
      using wmj fin by (subst Max.insert) (auto simp: max_def, meson Max_ge finite_insert insertCI less_imp_le_nat order_trans)
    show ?thesis unfolding outM EX AD MX
      by (intro conjI)
         (use vo2 wmj M2 val2 adv2 fin in \<open>auto simp: o1 valid_Adv_def\<close>)
  qed
qed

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
      and mon: "ooomon \<pi> v i \<alpha>" and ext: "the (v x) = eval_trm v t"
      and dom: "insert x (FV_tra \<alpha>) \<subseteq> dom v"
      unfolding oooverdicts_def using OA by auto
    have subv: "FV_tra \<alpha> \<subseteq> dom v" using dom by auto
    define w where "w = map (the \<circ> v) (fv_tra \<alpha>)"
    have wmem: "(w, i) \<in> oooverdicts \<pi> \<alpha>" unfolding oooverdicts_def w_def using mon subv by auto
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
      then have "a \<in> insert x (FV_tra \<alpha>)" using fvt by (auto simp: set_fv_tra)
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
    from wmem obtain v' where wv: "w = map (the \<circ> v') (fv_tra \<alpha>)" and mon: "ooomon \<pi> v' i \<alpha>"
      and dom': "FV_tra \<alpha> \<subseteq> dom v'" unfolding oooverdicts_def by auto
    have recon: "(Map.empty(fv_tra \<alpha> [\<mapsto>] w)) a = v' a" if "a \<in> FV_tra \<alpha>" for a
      unfolding wv by (rule recon_valuation[OF dom' that])
    have lw: "length w = length (fv_tra \<alpha>)" by (simp add: wv)
    have domm: "dom (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) = FV_tra \<alpha>" using lw by (simp add: dom_map_upds)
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
      with mon show ?thesis by simp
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
      by (metis (mono_tags, lifting) mem_Collect_eq ooomon.simps(2))
    then show "p \<in> oooverdicts \<pi> (ExtendEq \<alpha> x t)" using p by simp
  qed
qed
lemma step_comp_op_1_extendeq:
  "step (comp_op (\<lambda>k::1. N) (extendeq_op attrs out_attrs x t)) input =
   (fst (steps (extendeq_op attrs out_attrs x t) (map (oi 0) (fst (step N input)))),
    comp_op (\<lambda>k. snd (step N input))
            (snd (steps (extendeq_op attrs out_attrs x t) (map (oi 0) (fst (step N input))))))"
  by (cases input) (simp_all add: fun_upd_1 enum_1 steps_Cons Let_def split_beta)

end
