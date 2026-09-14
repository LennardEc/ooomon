theory Exists
  imports OpsCommon
begin

section \<open>The abstract EXISTS set and the variable shift\<close>

text \<open>Projection of variable 0, and the \<open>shift_fvs\<close> arithmetic that says what it does
  to a free-variable list.  Pure list combinatorics; most of the block is \<open>[simp]\<close> and is
  used by \<open>auto\<close> rather than cited by name.\<close>

definition "EXISTS attrs A = map_prod (perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs)) id ` A"

lemma EXISTS_Un: "EXISTS attrs (A \<union> B) = EXISTS attrs A \<union> EXISTS attrs B"
  by (auto simp: EXISTS_def)

definition shift_fvs :: "nat list \<Rightarrow> nat list" where
  "shift_fvs xs = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) xs)"

lemma shift_fvs_Nil[simp]: "shift_fvs [] = []"
  by (simp add: shift_fvs_def)

lemma shift_fvs_single[simp]: "shift_fvs [x] = (if 0 < x then [x - 1] else [])"
  by (simp add: shift_fvs_def)


lemma shift_fvs_rev[simp]: "shift_fvs (rev xs) = rev (shift_fvs xs)"
  by (simp add: shift_fvs_def rev_map rev_filter)

lemma shift_fvs_concat: "shift_fvs (concat xss) = concat (map shift_fvs xss)"
  by (simp add: shift_fvs_def filter_concat map_concat o_def) (metis One_nat_def shift_fvs_def)

lemma in_set_shift_fvs_pos: "0 < x \<Longrightarrow> ((x - 1) \<in> set (shift_fvs xs)) = (x \<in> set xs)"
  by (auto simp: shift_fvs_def image_iff) (metis Suc_pred)

lemma shift_fvs_insert: "shift_fvs (List.insert x xs) = (if 0 < x then List.insert (x - 1) (shift_fvs xs) else shift_fvs xs)"
proof (cases "0 < x")
  case True show ?thesis
  proof (cases "x \<in> set xs")
    case True
    with \<open>0 < x\<close> have "(x - 1) \<in> set (shift_fvs xs)" using in_set_shift_fvs_pos by blast
    with \<open>x \<in> set xs\<close> \<open>0 < x\<close> show ?thesis by (simp add: List.insert_def)
  next
    case False
    with \<open>0 < x\<close> have "(x - 1) \<notin> set (shift_fvs xs)" using in_set_shift_fvs_pos by blast
    with \<open>x \<notin> set xs\<close> \<open>0 < x\<close> show ?thesis by (simp add: List.insert_def shift_fvs_def)
  qed
next
  case False then show ?thesis by (auto simp: List.insert_def shift_fvs_def)
qed

lemma shift_fvs_union[simp]:
  "shift_fvs (List.union xs ys) = List.union (shift_fvs xs) (shift_fvs ys)"
proof (induct xs arbitrary: ys)
  case Nil
  show ?case by (simp add: List.union_def)
next
  case (Cons a xs)
  have "shift_fvs (List.union (a # xs) ys) = shift_fvs (List.union xs (List.insert a ys))"
    by (simp add: List.union_def)
  also have "\<dots> = List.union (shift_fvs xs) (shift_fvs (List.insert a ys))"
    by (rule Cons.hyps)
  also have "\<dots> = List.union (shift_fvs xs)
                     (if 0 < a then List.insert (a - 1) (shift_fvs ys) else shift_fvs ys)"
    by (simp add: shift_fvs_insert)
  also have "\<dots> = List.union (shift_fvs (a # xs)) (shift_fvs ys)"
    by (cases "0 < a") (simp_all add: List.union_def shift_fvs_def)
  finally show ?case .
qed

lemma shift_fvs_sane_union[simp]:
  "shift_fvs (sane_union xs ys) = sane_union (shift_fvs xs) (shift_fvs ys)"
  by (simp add: sane_union_def)

text \<open>The shift is injective on the entries it keeps, which is exactly the side condition
  \<^const>\<open>remdups\<close> commutation asks for, so the step is one \<open>map_remdups_inj\<close>.\<close>

lemma shift_fvs_remdups: "shift_fvs (remdups xs) = remdups (shift_fvs xs)"
proof -
  have inj: "inj_on (\<lambda>x. x - 1) (set (filter (\<lambda>x. 0 < x) xs))"
    by (auto simp: inj_on_def)
  have "shift_fvs (remdups xs) = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) (remdups xs))"
    by (simp add: shift_fvs_def)
  also have "\<dots> = map (\<lambda>x. x - 1) (remdups (filter (\<lambda>x. 0 < x) xs))"
    unfolding remdups_filter ..
  also have "\<dots> = remdups (map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) xs))"
    by (rule map_remdups_inj[OF inj])
  also have "\<dots> = remdups (shift_fvs xs)" by (simp add: shift_fvs_def)
  finally show ?thesis .
qed

lemma shift_fvs_sane_remdups[simp]:
  "shift_fvs (sane_remdups xs) = sane_remdups (shift_fvs xs)"
  by (simp add: sane_remdups_def shift_fvs_remdups)

lemma fvi_trm_Suc: "fvi_trm (Suc b) t = shift_fvs (fvi_trm b t)"
  by (induct t) (auto simp: Suc_le_eq)

lemma fvi_tra_Suc: "fvi_tra (Suc b) \<alpha> = shift_fvs (fvi_tra b \<alpha>)"
  by (induct \<alpha> arbitrary: b)
     (auto simp: fvi_trm_Suc shift_fvs_concat o_def cong: map_cong)

lemma fv_tra_Exists_shift:
  "fv_tra (Exists \<alpha>) = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>))"
  using fvi_tra_Suc[of 0 \<alpha>] by (simp add: fv_tra_def shift_fvs_def)

lemma exists_tuple:
  "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (the \<circ> w) (fv_tra \<alpha>))
   = map (the \<circ> (\<lambda>n. w (Suc n))) (fv_tra (Exists \<alpha>))"
proof -
  have "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (the \<circ> w) (fv_tra \<alpha>))
      = map (the \<circ> w) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>))"
      by (simp add: perm_tuple_def comp_def)
  also have "\<dots> = map (the \<circ> (\<lambda>n. w (Suc n))) (fv_tra (Exists \<alpha>))"
    unfolding fv_tra_Exists_shift map_map
    by (intro map_cong[OF refl]) (auto simp: comp_def)
  finally show ?thesis .
qed


section \<open>The operator, with prefix-floor GC\<close>

text \<open>Exists projects out variable 0 and suppresses duplicate witnesses with a per-time-point
  buffer.  Because \<^const>\<open>EXISTS\<close> is a projection, and projections are not injective, two
  distinct child verdicts can collapse to the same output tuple, so unlike the other relays it
  cannot simply pass tuples through: the buffer is what makes the output a SET.  It is a
  single-channel operator, so its floor is \<open>hull_of\<close> of the completed set it accumulates
  from incoming claims: below that floor the child is complete, no further witness can arrive,
  and the dedup entry is dead.\<close>

primcorec exists_op ::
  "nat list \<Rightarrow> tpset \<Rightarrow> (tp \<rightharpoonup> event_data list set) \<Rightarrow> event_data unary_op" where
  "exists_op attrs dnc bufs = Op (\<lambda>ev. case ev of
       Val k i v \<Rightarrow>
         (let v' = perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v
          in (if v' \<in> (case bufs i of Some s \<Rightarrow> s | None \<Rightarrow> {})
              then ([], exists_op attrs dnc bufs)
              else ([oVal i v'],
                    exists_op attrs dnc (bufs(i \<mapsto> insert v' (case bufs i of Some s \<Rightarrow> s | None \<Rightarrow> {}))))))
     | TS i t \<Rightarrow> ([], exists_op attrs dnc bufs)
     | Cmp k lo hi \<Rightarrow>
         (let dnc' = tps_insert_range lo hi dnc
          in ([oCmp lo hi], exists_op attrs dnc' (clean_up_buffer bufs (hull_of dnc')))))"

lemma exists_op_Cmp:
  "step (exists_op attrs dnc bufs) (Cmp k lo hi)
   = ([oCmp lo hi],
      exists_op attrs (tps_insert_range lo hi dnc)
        (clean_up_buffer bufs (hull_of (tps_insert_range lo hi dnc))))"
  by (simp add: Let_def)

lemma exists_op_announces_Val:
  "announced (fst (step (exists_op attrs dnc bufs) (Val k i v))) = {}"
  by (simp add: Let_def)

section \<open>Completion: the child's delta, relayed\<close>

lemma exists_op_completion:
  assumes "{lo ..< hi} = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
  shows "completion_ok \<pi> \<pi>' (fst (step (exists_op attrs dnc bufs) (Cmp k lo hi))) (Exists \<alpha>)"
  unfolding completion_ok_def using assms by (simp add: Let_def)

section \<open>The dedup step\<close>

text \<open>Exists is different in kind from the other relays, and the difference is forced by the
  mathematics rather than chosen: the operator must subtract what it has already emitted, which
  is exactly what \<^const>\<open>emitted\<close> records.\<close>

lemma exists_op_verdict_step:
  "{(w, j). oVal j w \<in> set (fst (step (exists_op attrs dn bufs) (Val k i v)))}
   = EXISTS attrs {(v, i)} - emitted bufs"
proof -
  text \<open>EXISTS of a singleton is a singleton: the projection is applied to the one tuple.  Naming
    that first keeps the two branches to pure set-difference reasoning.\<close>
  have E: "EXISTS attrs {(v, i)} = {(perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v, i)}" by (simp add: EXISTS_def)
  show ?thesis
  proof (cases "perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v \<in> (case bufs i of Some s \<Rightarrow> s | None \<Rightarrow> {})")
    case True
    hence inr: "(perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v, i) \<in> emitted bufs" by (simp add: emitted_mem)
    have o: "fst (step (exists_op attrs dn bufs) (Val k i v)) = []" using True by (simp add: Let_def)
    show ?thesis unfolding o E using inr by simp
  next
    case False
    hence nin: "(perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v, i) \<notin> emitted bufs" by (simp add: emitted_mem)
    have o: "fst (step (exists_op attrs dn bufs) (Val k i v)) = [oVal i (perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v)]"
      using False by (simp add: Let_def)
    show ?thesis unfolding o E using nin by auto
  qed
qed

definition exists_next_bufs ::
  "nat list \<Rightarrow> (tp \<rightharpoonup> event_data list set) \<Rightarrow> tp \<Rightarrow> event_data list \<Rightarrow> (tp \<rightharpoonup> event_data list set)" where
  "exists_next_bufs attrs bufs i v =
     (let v' = perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v
      in if v' \<in> (case bufs i of Some s \<Rightarrow> s | None \<Rightarrow> {}) then bufs
         else bufs(i \<mapsto> insert v' (case bufs i of Some s \<Rightarrow> s | None \<Rightarrow> {})))"

lemma exists_op_next:
  "snd (step (exists_op attrs dn bufs) (Val k i v))
   = exists_op attrs dn (exists_next_bufs attrs bufs i v)"
  by (simp add: exists_next_bufs_def Let_def split: option.splits)

lemma exists_op_emitted_step:
  "emitted (exists_next_bufs attrs bufs i v)
   = emitted bufs \<union> {(w, j). oVal j w \<in> set (fst (step (exists_op attrs dn bufs) (Val k i v)))}"
proof (cases "perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v \<in> (case bufs i of Some s \<Rightarrow> s | None \<Rightarrow> {})")
  case True
  hence nx: "exists_next_bufs attrs bufs i v = bufs"
    unfolding exists_next_bufs_def by (simp add: Let_def)
  have o: "fst (step (exists_op attrs dn bufs) (Val k i v)) = []" using True by (simp add: Let_def)
  show ?thesis unfolding nx o by simp
next
  case False
  text \<open>Operator and helper now write the buffer update in the SAME form
    (\<^const>\<open>insert\<close> over the read-out set), so no folding step is needed and
    \<open>emitted_upd\<close> matches syntactically.  The earlier two-branch form only matched
    branchwise, and simp's normalisation of the filter predicate made even that fragile.\<close>
  have nx: "exists_next_bufs attrs bufs i v
          = bufs(i \<mapsto> insert (perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v)
                        (case bufs i of Some s \<Rightarrow> s | None \<Rightarrow> {}))"
    unfolding exists_next_bufs_def using False by (simp add: Let_def)
  have o: "fst (step (exists_op attrs dn bufs) (Val k i v)) = [oVal i (perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v)]"
    using False by (simp add: Let_def)
  have ins: "emitted (bufs(i \<mapsto> insert (perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v) (case bufs i of Some s \<Rightarrow> s | None \<Rightarrow> {}))) = insert ((perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v), i) (emitted bufs)"
    by (rule emitted_upd)
  show ?thesis unfolding nx o ins by auto
qed

section \<open>The batch verdict, with GC\<close>

lemma exists_op_steps:
  "valid_outputs D n outs \<Longrightarrow>
   set_of dnc = D \<Longrightarrow>
   steps (exists_op attrs dnc bufs) (map (oi k\<^sub>0) outs) = (out, M) \<Longrightarrow>
   (\<exists>dnc' bufs'. M = exists_op attrs dnc' bufs') \<and>
   {(v, i). oVal i v \<in> set out} = EXISTS attrs {(v, i). oVal i v \<in> set outs} - emitted bufs \<and>
   announced out = announced outs"
proof (induct outs arbitrary: D dnc bufs out M)
  case Nil
  thus ?case by (auto simp: EXISTS_def)
next
  case (Cons y outs)
  obtain o1 M1 where s1: "step (exists_op attrs dnc bufs) (oi k\<^sub>0 y) = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
  from Cons.prems(3) s1 s2 have outM: "out = o1 @ o2" "M = M2" by (simp_all add: steps_Cons)
  show ?case
  proof (cases y)
    case (oVal j w)
    from Cons.prems(1) oVal have vo: "valid_outputs D n outs" by simp
    from Cons.prems(2) have fr: "set_of dnc = D" .
    have o1: "o1 = fst (step (exists_op attrs dnc bufs) (Val k\<^sub>0 j w))" using s1 oVal by simp
    have M1: "M1 = exists_op attrs dnc (exists_next_bufs attrs bufs j w)"
      using s1 oVal exists_op_next[of attrs dnc bufs k\<^sub>0 j w] by simp
    have o1set: "{(v, i). oVal i v \<in> set o1} = EXISTS attrs {(w, j)} - emitted bufs"
      unfolding o1 using exists_op_verdict_step[of attrs dnc bufs k\<^sub>0 j w] by simp
    have rem: "emitted (exists_next_bufs attrs bufs j w)
             = emitted bufs \<union> {(v, i). oVal i v \<in> set o1}"
      unfolding o1 using exists_op_emitted_step[where i=j and v=w and k=k\<^sub>0 and dn=dnc] by simp
    from Cons.hyps[OF vo fr s2[unfolded M1]] obtain
        Mform: "\<exists>dnc' bufs'. M2 = exists_op attrs dnc' bufs'"
      and val2: "{(v, i). oVal i v \<in> set o2}
               = EXISTS attrs {(v, i). oVal i v \<in> set outs} - emitted (exists_next_bufs attrs bufs j w)"
      and ann2: "announced o2 = announced outs" by blast
    have seteq: "{(v, i). oVal i v \<in> set (y # outs)}
               = {(w, j)} \<union> {(v, i). oVal i v \<in> set outs}" by (auto simp: oVal)
    have EX: "EXISTS attrs {(v, i). oVal i v \<in> set (y # outs)}
            = EXISTS attrs {(w, j)} \<union> EXISTS attrs {(v, i). oVal i v \<in> set outs}"
      unfolding seteq by (rule EXISTS_Un)
    have ann: "announced out = announced (y # outs)"
      using outM ann2 by (simp add: o1 oVal)
    have vd: "{(v, i). oVal i v \<in> set out}
            = EXISTS attrs {(v, i). oVal i v \<in> set (y # outs)} - emitted bufs"
      unfolding outM(1) set_append EX
      using o1set val2 rem by auto
    show ?thesis using Mform outM vd ann by simp
  next
    case (oCmp lo hi)
    define dnc' where "dnc' = tps_insert_range lo hi dnc"
    define m where "m = hull_of dnc'"
    from Cons.prems(1) oCmp have vo: "valid_outputs (D \<union> {lo ..< hi}) n outs" by simp
    from Cons.prems(2) have fr': "set_of dnc' = D \<union> {lo ..< hi}" by (simp add: dnc'_def)
    have o1: "o1 = [oCmp lo hi]" and M1: "M1 = exists_op attrs dnc' (clean_up_buffer bufs m)"
      using s1 oCmp by (simp_all add: dnc'_def m_def Let_def)
    from Cons.hyps[OF vo fr' s2[unfolded M1]] obtain
        Mform: "\<exists>dnc'' bufs'. M2 = exists_op attrs dnc'' bufs'"
      and val2: "{(v, i). oVal i v \<in> set o2}
               = EXISTS attrs {(v, i). oVal i v \<in> set outs} - emitted (clean_up_buffer bufs m)"
      and ann2: "announced o2 = announced outs" by blast
    text \<open>GC neutrality: the collected dedup entries sit strictly below the floor, and every
      remaining child verdict sits at or above it by the freshness half of
      \<^const>\<open>valid_outputs\<close>, so subtracting the GC'd history is the same as subtracting the
      full one.  This is exactly the obligation that motivated adding freshness to the output
      contract: without it the equation is false.\<close>
    have gc: "EXISTS attrs {(v, i). oVal i v \<in> set outs} - emitted (clean_up_buffer bufs m)
            = EXISTS attrs {(v, i). oVal i v \<in> set outs} - emitted bufs"
      using valid_outputs_Val_fresh[OF vo] fr' not_covered_ge_hull unfolding m_def covered_def
      by (auto simp: emitted_clean_up_buffer EXISTS_def map_prod_def)
    have EX: "EXISTS attrs {(v, i). oVal i v \<in> set (y # outs)}
            = EXISTS attrs {(v, i). oVal i v \<in> set outs}" by (simp add: oCmp)
    show ?thesis using Mform outM val2 ann2 unfolding gc by (simp add: o1 oCmp EX)
  qed
qed

section \<open>Spec-level verdict law\<close>

lemma case_nat_dom_agree:
  assumes dom: "FV_tra \<alpha> \<subseteq> dom v"
  shows "\<forall>x \<in> FV_tra \<alpha>. case_nat (Some (the (v 0))) (\<lambda>n. v (Suc n)) x = v x"
proof
  fix x assume x: "x \<in> FV_tra \<alpha>"
  show "case_nat (Some (the (v 0))) (\<lambda>n. v (Suc n)) x = v x"
  proof (cases x)
    case 0
    have "v 0 \<noteq> None" using x dom unfolding 0 by (auto simp: subset_eq domIff)
    then show ?thesis unfolding 0 by (simp add: option.collapse)
  next
    case (Suc k)
    then show ?thesis by simp
  qed
qed

lemma oooverdicts_Exists:
  "oooverdicts \<pi> (Exists \<alpha>) = EXISTS (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)"
proof (rule set_eqI, rule iffI)
  fix p
  assume "p \<in> oooverdicts \<pi> (Exists \<alpha>)"
  then obtain v i where p: "p = (map (the \<circ> v) (fv_tra (Exists \<alpha>)), i)"
    and mon0: "ooomon \<pi> v i (Exists \<alpha>)"
    and dom: "FV_tra (Exists \<alpha>) \<subseteq> dom v"
    unfolding oooverdicts_def by auto
  from mon0 obtain z where ooomon: "ooomon \<pi> (case_nat (Some z) v) i \<alpha>" by auto
  let ?w = "case_nat (Some z) v"
  have dom_w: "FV_tra \<alpha> \<subseteq> dom ?w"
    using dom by (auto simp: fvi_Suc subset_eq domIff split: nat.splits)
  have pre: "(map (the \<circ> ?w) (fv_tra \<alpha>), i) \<in> oooverdicts \<pi> \<alpha>"
    unfolding oooverdicts_def using ooomon dom_w by blast
  have tuple: "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) (map (the \<circ> ?w) (fv_tra \<alpha>))
             = map (the \<circ> v) (fv_tra (Exists \<alpha>))"
    using exists_tuple[of \<alpha> ?w] by (simp add: comp_def)
  show "p \<in> EXISTS (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)" unfolding EXISTS_def
  proof (rule image_eqI[OF _ pre])
    show "p = map_prod (perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))) id (map (the \<circ> ?w) (fv_tra \<alpha>), i)"
      using p tuple by auto
  qed
next
  fix p
  assume "p \<in> EXISTS (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)"
  then obtain q where q: "q \<in> oooverdicts \<pi> \<alpha>"
    and pq: "p = map_prod (perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))) id q"
    unfolding EXISTS_def by auto
  from q obtain v i where q_eq: "q = (map (the \<circ> v) (fv_tra \<alpha>), i)"
    and ooomon: "ooomon \<pi> v i \<alpha>" and dom: "FV_tra \<alpha> \<subseteq> dom v"
    unfolding oooverdicts_def by auto
  let ?v' = "\<lambda>n. v (Suc n)"
  have tuple: "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) (map (the \<circ> v) (fv_tra \<alpha>))
             = map (the \<circ> ?v') (fv_tra (Exists \<alpha>))"
    using exists_tuple[of \<alpha> v] by (simp add: comp_def)
  have p: "p = (map (the \<circ> ?v') (fv_tra (Exists \<alpha>)), i)"
    using pq q_eq by (metis q_eq pq tuple map_prod_simp id_def)
  have dom': "FV_tra (Exists \<alpha>) \<subseteq> dom ?v'"
    using dom by (auto simp: fvi_Suc subset_eq domIff)
  have mon': "ooomon \<pi> (case_nat (Some (the (v 0))) ?v') i \<alpha>"
    using ooomon_cong[OF case_nat_dom_agree[OF dom]] ooomon by simp
  have monE: "ooomon \<pi> ?v' i (Exists \<alpha>)"
    using mon' by auto
  show "p \<in> oooverdicts \<pi> (Exists \<alpha>)"
    unfolding oooverdicts_def
    using monE dom' p by blast
qed

section \<open>The buffer invariant, and why Exists needs one\<close>

text \<open>FilterEq and ExtendEq assemble from a \<open>_Diff\<close> law: their transforms commute with set
  difference, so the child's DELTA maps to the composite's delta and no state is consulted.
  \<^const>\<open>EXISTS\<close> has no such law, and the failure is not an accident of the proof: projection
  is not injective, so two distinct child verdicts can carry the same projected tuple.  Only the
  inclusion
    \<open>EXISTS A - EXISTS B \<subseteq> EXISTS (A - B)\<close>
  holds, and it is strict exactly when a fresh child verdict projects onto an already-emitted
  tuple.  The buffer is what closes the gap, so the assembly cannot avoid naming what the buffer
  contains.  With GC in the picture the invariant is the natural one CUT AT THE FLOOR: the
  operator remembers precisely the composite verdicts it still could re-derive.\<close>

text \<open>Well-formedness in the shape the prefix development uses (\<open>wf_exists\<close>): ONE predicate
  per operator, bundling the parameter agreements AND the state invariant, so a caller supplies a
  single hypothesis.  The old version cuts the buffer at the watermark; here it is cut at the hull
  of the completed set, which is what the GC actually collects below.\<close>

definition wf_exists ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> nat list \<Rightarrow> tpset \<Rightarrow>
   (tp \<rightharpoonup> event_data list set) \<Rightarrow> bool" where
  "wf_exists \<pi> \<alpha> attrs dnc bufs \<longleftrightarrow>
     attrs = fv_tra \<alpha> \<and>
     set_of dnc = compl_set \<pi> \<alpha> \<and>
     emitted bufs = {(w, j) \<in> oooverdicts \<pi> (Exists \<alpha>). hull_of dnc \<le> j}"

lemma EXISTS_Diff_subset: "EXISTS attrs A - EXISTS attrs B \<subseteq> EXISTS attrs (A - B)"
  by (auto simp: EXISTS_def map_prod_def)

section \<open>Legality of the relayed batch\<close>

text \<open>The projected tuple has the width of the Exists free-variable list, and it is reported at
  the time-point it arrived at, which the child's contract says is not yet complete.  So both
  halves of output legality are inherited.\<close>

lemma exists_op_legal:
  "valid_outputs D n outs \<Longrightarrow>
   steps (exists_op attrs dnc bufs) (map (oi k\<^sub>0) outs) = (out, M) \<Longrightarrow>
   valid_outputs D (length (filter (\<lambda>x. x \<noteq> 0) attrs)) out"
proof (induct outs arbitrary: D dnc bufs out M)
  case Nil thus ?case by simp
next
  case (Cons y outs)
  obtain o1 M1 where s1: "step (exists_op attrs dnc bufs) (oi k\<^sub>0 y) = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
  from Cons.prems(2) s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  show ?case
  proof (cases y)
    case (oVal j w)
    from Cons.prems(1) oVal have vo: "valid_outputs D n outs" and fr: "j \<notin> D" by simp_all
    have o1: "o1 = [] \<or> o1 = [oVal j (perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) w)]"
      using s1 oVal by (auto simp: Let_def split: if_splits)
    have M1: "M1 = exists_op attrs dnc (exists_next_bufs attrs bufs j w)"
      using s1 oVal exists_op_next[of attrs dnc bufs k\<^sub>0 j w] by simp
    from Cons.hyps[OF vo s2[unfolded M1]]
    have "valid_outputs D (length (filter (\<lambda>x. x \<noteq> 0) attrs)) o2" .
    thus ?thesis unfolding outM using o1 fr by auto
  next
    case (oCmp lo hi)
    from Cons.prems(1) oCmp have le: "lo \<le> hi" and dj: "{lo ..< hi} \<inter> D = {}"
      and vo: "valid_outputs (D \<union> {lo ..< hi}) n outs" by simp_all
    have o1: "o1 = [oCmp lo hi]" using s1 oCmp by (simp add: Let_def)
    have M1: "M1 = exists_op attrs (tps_insert_range lo hi dnc)
                     (clean_up_buffer bufs (hull_of (tps_insert_range lo hi dnc)))"
      using s1 oCmp by (simp add: Let_def)
    from Cons.hyps[OF vo s2[unfolded M1]]
    have "valid_outputs (D \<union> {lo ..< hi}) (length (filter (\<lambda>x. x \<noteq> 0) attrs)) o2" .
    thus ?thesis unfolding outM using le dj by (simp add: o1)
  qed
qed

section \<open>Assembly: the composite obligation from the child's, under the invariant\<close>

theorem exists_op_step_ok:
  assumes child: "step_ok \<pi> \<pi>' outs \<alpha>"
      and wf: "wf_exists \<pi> \<alpha> attrs dnc bufs"
      and mono: "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>"
      and steps: "steps (exists_op attrs dnc bufs) (map (oi k\<^sub>0) outs) = (out, M)"
  shows "step_ok \<pi> \<pi>' out (Exists \<alpha>)"
proof -
  from wf have attrs: "attrs = fv_tra \<alpha>" and cpl: "set_of dnc = compl_set \<pi> \<alpha>"
    and inv: "emitted bufs = {(w, j) \<in> oooverdicts \<pi> (Exists \<alpha>). hull_of dnc \<le> j}"
    unfolding wf_exists_def by auto
  from child have cv: "{(v, i). oVal i v \<in> set outs} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and cc: "announced outs = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
    and cl: "valid_outputs (compl_set \<pi> \<alpha>) (length (fv_tra \<alpha>)) outs"
    unfolding step_ok_def by auto
  note ES = exists_op_steps[OF cl cpl steps]
  have out_val: "{(v, i). oVal i v \<in> set out}
               = EXISTS attrs {(v, i). oVal i v \<in> set outs} - emitted bufs" using ES by blast
  have out_ann: "announced out = announced outs" using ES by blast
  text \<open>Only the WIDTH of the projected tuple matters for legality, and Exists drops exactly the
    bound variable, so the width is the child's minus that one column.  The two lists themselves
    differ: \<^const>\<open>fv_tra\<close> at Exists also SHIFTS the surviving indices down.\<close>
  have fvE: "length (fv_tra (Exists \<alpha>)) = length (filter (\<lambda>x. x \<noteq> 0) attrs)"
    unfolding attrs by (simp add: fv_tra_Exists_shift)
  text \<open>The heart of the assembly.  The operator emits the projection of the child's delta minus
    its history; the specification wants the difference of the two projections.  These agree
    because the history IS the earlier projection, cut at the floor, and by freshness nothing in
    the child's delta lies below the floor.\<close>
  have vd: "EXISTS attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) - emitted bufs
          = oooverdicts \<pi>' (Exists \<alpha>) - oooverdicts \<pi> (Exists \<alpha>)"
  proof (intro equalityI subsetI)
    fix p assume p: "p \<in> EXISTS attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) - emitted bufs"
    then obtain w j where pj: "p = (perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) w, j)"
        and mem: "(w, j) \<in> oooverdicts \<pi>' \<alpha>" and nmem: "(w, j) \<notin> oooverdicts \<pi> \<alpha>"
      by (auto simp: EXISTS_def map_prod_def)
    have inE': "p \<in> oooverdicts \<pi>' (Exists \<alpha>)"
      unfolding pj attrs oooverdicts_Exists EXISTS_def using mem by (auto simp: map_prod_def)
    have "p \<notin> oooverdicts \<pi> (Exists \<alpha>)"
    proof
      assume "p \<in> oooverdicts \<pi> (Exists \<alpha>)"
      moreover from p have "p \<notin> emitted bufs" by simp
      ultimately have "\<not> hull_of dnc \<le> snd p" using inv by auto
      hence "snd p < hull_of dnc" by simp
      hence "covered dnc (snd p)" by (rule covered_hull)
      hence "j \<in> compl_set \<pi> \<alpha>" using cpl pj by (simp add: covered_def)
      moreover have "j \<notin> compl_set \<pi> \<alpha>"
        using valid_outputs_Val_fresh[OF cl] cv mem nmem by (force simp: case_prod_beta)
      ultimately show False by simp
    qed
    with inE' show "p \<in> oooverdicts \<pi>' (Exists \<alpha>) - oooverdicts \<pi> (Exists \<alpha>)" by simp
  next
    fix p assume p: "p \<in> oooverdicts \<pi>' (Exists \<alpha>) - oooverdicts \<pi> (Exists \<alpha>)"
    hence "p \<in> EXISTS attrs (oooverdicts \<pi>' \<alpha>) - EXISTS attrs (oooverdicts \<pi> \<alpha>)"
      unfolding attrs oooverdicts_Exists by simp
    hence inD: "p \<in> EXISTS attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>)"
      using EXISTS_Diff_subset by blast
    moreover have "p \<notin> emitted bufs"
      using p inv by auto
    ultimately show "p \<in> EXISTS attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) - emitted bufs" by simp
  qed
  show ?thesis unfolding step_ok_def
  proof (intro conjI)
    show "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi>' (Exists \<alpha>) - oooverdicts \<pi> (Exists \<alpha>)"
      unfolding out_val cv by (rule vd)
    show "announced out = compl_set \<pi>' (Exists \<alpha>) - compl_set \<pi> (Exists \<alpha>)"
      unfolding out_ann cc by simp
    show "valid_outputs (compl_set \<pi> (Exists \<alpha>)) (length (fv_tra (Exists \<alpha>))) out"
      using exists_op_legal[OF cl steps] unfolding fvE by simp
  qed
qed

section \<open>The state a batch leaves behind\<close>

text \<open>The verdict batch lemma only says the final state IS an \<^const>\<open>exists_op\<close>; preservation
  needs to know WHICH one.  Two facts: the completed set gains exactly what the batch announced, and
  the buffer is the old history plus the batch's projections, cut at the FINAL hull.

  The cut is the delicate point.  Each claim GCs at the hull it has just grown, so intermediate cuts
  use smaller hulls than the final one -- yet the statement can use the final hull throughout,
  because \<open>hull_of\<close> is monotone in the completed set, so restricting to the final hull already
  implies every earlier restriction.  And a verdict token can never land below the current hull
  (freshness), so nothing is added that an earlier cut should have removed.\<close>

lemma exists_op_state_steps:
  "valid_outputs D n outs \<Longrightarrow> set_of dnc = D \<Longrightarrow>
   emitted bufs \<subseteq> {(w, j). hull_of dnc \<le> j} \<Longrightarrow>
   steps (exists_op attrs dnc bufs) (map (oi k\<^sub>0) outs) = (out, M) \<Longrightarrow>
   (\<exists>dnc' bufs'. M = exists_op attrs dnc' bufs' \<and>
      set_of dnc' = set_of dnc \<union> announced outs \<and>
      emitted bufs' = {(w, j) \<in> emitted bufs \<union> EXISTS attrs {(v, i). oVal i v \<in> set outs}.
                          hull_of dnc' \<le> j})"
proof (induct outs arbitrary: D dnc bufs out M)
  case Nil
  have "steps (exists_op attrs dnc bufs) (map (oi k\<^sub>0) []) = ([], exists_op attrs dnc bufs)"
    by simp
  hence Meq: "M = exists_op attrs dnc bufs" using Nil.prems(4) by simp
  text \<open>An empty batch changes nothing, so the conclusion is exactly the incoming
    already-cut-at-the-hull hypothesis.  That hypothesis is NOT free: without it the equation is
    false, since the right-hand side cuts a history the left-hand side does not.\<close>
  have "emitted bufs = {(w, j) \<in> emitted bufs \<union> EXISTS attrs {}. hull_of dnc \<le> j}"
    using Nil.prems(3) by (auto simp: EXISTS_def)
  thus ?case unfolding Meq by (intro exI conjI) simp_all
next
  case (Cons y outs)
  obtain o1 M1 where s1: "step (exists_op attrs dnc bufs) (oi k\<^sub>0 y) = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
  from Cons.prems(4) s1 s2 have Meq: "M = M2" by (simp add: steps_Cons)
  show ?case
  proof (cases y)
    case (oVal j w)
    from Cons.prems(1) oVal have vo: "valid_outputs D n outs" and fresh: "j \<notin> D" by simp_all
    have dncsame: "set_of dnc = D" by (rule Cons.prems(2))
    text \<open>Freshness is what keeps the added entry at or above the hull: the token's time-point is
      not in the completed set, and the hull is below every uncovered time-point.\<close>
    have jhull: "hull_of dnc \<le> j"
      using fresh dncsame not_covered_ge_hull unfolding covered_def by simp
    have M1eq: "M1 = exists_op attrs dnc (exists_next_bufs attrs bufs j w)"
      using s1 oVal exists_op_next[of attrs dnc bufs k\<^sub>0 j w] by simp
    have remnext: "emitted (exists_next_bufs attrs bufs j w)
                 = emitted bufs \<union> EXISTS attrs {(w, j)}"
    proof -
      have "emitted (exists_next_bufs attrs bufs j w)
          = emitted bufs \<union> {(u, i). oVal i u \<in> set (fst (step (exists_op attrs dnc bufs) (Val k\<^sub>0 j w)))}"
        by (rule exists_op_emitted_step)
      also have "\<dots> = emitted bufs \<union> (EXISTS attrs {(w, j)} - emitted bufs)"
        using exists_op_verdict_step[of attrs dnc bufs k\<^sub>0 j w] by simp
      finally show ?thesis by blast
    qed
    have cutnext: "emitted (exists_next_bufs attrs bufs j w) \<subseteq> {(u, i). hull_of dnc \<le> i}"
      unfolding remnext using Cons.prems(3) jhull by (auto simp: EXISTS_def)
    from Cons.hyps[OF vo dncsame cutnext s2[unfolded M1eq]]
    obtain dnc' bufs' where ih: "M2 = exists_op attrs dnc' bufs'"
      and ihd: "set_of dnc' = set_of dnc \<union> announced outs"
      and ihb: "emitted bufs'
              = {(u, i) \<in> emitted (exists_next_bufs attrs bufs j w)
                            \<union> EXISTS attrs {(v, i). oVal i v \<in> set outs}. hull_of dnc' \<le> i}"
      by blast
    have setsplit: "{(v, i). oVal i v \<in> set (y # outs)}
                  = {(w, j)} \<union> {(v, i). oVal i v \<in> set outs}" by (auto simp: oVal)
    have EXsplit: "EXISTS attrs {(v, i). oVal i v \<in> set (y # outs)}
                 = EXISTS attrs {(w, j)} \<union> EXISTS attrs {(v, i). oVal i v \<in> set outs}"
      unfolding setsplit by (rule EXISTS_Un)
    show ?thesis
    proof (intro exI conjI)
      show "M = exists_op attrs dnc' bufs'" unfolding Meq by (rule ih)
      show "set_of dnc' = set_of dnc \<union> announced (y # outs)" using ihd oVal by simp
      show "emitted bufs'
          = {(u, i) \<in> emitted bufs \<union> EXISTS attrs {(v, i). oVal i v \<in> set (y # outs)}.
               hull_of dnc' \<le> i}"
        unfolding ihb remnext EXsplit by blast
    qed
  next
    case (oCmp lo hi)
    from Cons.prems(1) oCmp have vo: "valid_outputs (D \<union> {lo ..< hi}) n outs" by simp
    define dnc1 where "dnc1 = tps_insert_range lo hi dnc"
    have dnc1set: "set_of dnc1 = D \<union> {lo ..< hi}"
      unfolding dnc1_def using Cons.prems(2) by simp
    have M1eq: "M1 = exists_op attrs dnc1 (clean_up_buffer bufs (hull_of dnc1))"
      using s1 oCmp by (simp add: dnc1_def Let_def)
    have cutgc: "emitted (clean_up_buffer bufs (hull_of dnc1))
               \<subseteq> {(u, i). hull_of dnc1 \<le> i}"
      by (auto simp: emitted_clean_up_buffer)
    from Cons.hyps[OF vo dnc1set cutgc s2[unfolded M1eq]]
    obtain dnc' bufs' where ih: "M2 = exists_op attrs dnc' bufs'"
      and ihd: "set_of dnc' = set_of dnc1 \<union> announced outs"
      and ihb: "emitted bufs'
              = {(u, i) \<in> emitted (clean_up_buffer bufs (hull_of dnc1))
                            \<union> EXISTS attrs {(v, i). oVal i v \<in> set outs}. hull_of dnc' \<le> i}"
      by blast
    text \<open>The intermediate cut is subsumed by the final one, because the completed set only grows
      and \<open>hull_of\<close> is monotone in it.\<close>
    have hullmono: "hull_of dnc1 \<le> hull_of dnc'"
      using ihd by (intro hull_of_mono) blast
    have EXsame: "EXISTS attrs {(v, i). oVal i v \<in> set (y # outs)}
                = EXISTS attrs {(v, i). oVal i v \<in> set outs}" by (simp add: oCmp)
    show ?thesis
    proof (intro exI conjI)
      show "M = exists_op attrs dnc' bufs'" unfolding Meq by (rule ih)
      show "set_of dnc' = set_of dnc \<union> announced (y # outs)"
        using ihd oCmp unfolding dnc1_def by auto
      show "emitted bufs'
          = {(u, i) \<in> emitted bufs \<union> EXISTS attrs {(v, i). oVal i v \<in> set (y # outs)}.
               hull_of dnc' \<le> i}"
        unfolding ihb EXsame emitted_clean_up_buffer using hullmono by auto
    qed
  qed
qed

end
