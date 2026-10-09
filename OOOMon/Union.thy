theory Union
  imports OpsCommon
begin

section \<open>The abstract UNION set\<close>

text \<open>The set the operator's batch theorem speaks in, with the four congruences that let a
  step be read off one incoming tuple at a time.  All four are \<open>[simp]\<close>.\<close>

definition "UNION attrs A B = A \<union> map_prod (perm_tuple (attrs 2) (attrs 1)) id ` B"



lemma UNION_empty[simp]: "UNION attrs A {} = A" "UNION attrs {} B = map_prod (perm_tuple (attrs 2) (attrs 1)) id ` B"
  by (auto simp: UNION_def)

lemma UNION_union[simp]:
  "UNION attrs (A \<union> B) C = UNION attrs A C \<union> UNION attrs B C"
  "UNION attrs A (B \<union> C) = UNION attrs A B \<union> UNION attrs A C"
  by (auto simp: UNION_def)


section \<open>The operator, with per-time-point GC\<close>

text \<open>Union relays every child verdict (permuting channel 2 into channel 1's layout) and
  suppresses duplicates with the per-time-point buffer \<open>X\<close>.  A dedup entry at \<open>c\<close> is dead once
  BOTH channels have settled \<open>c\<close>: no further input lands there.  So when a claim makes \<open>c\<close>
  jointly settled -- exactly when it is announced -- the entry at \<open>c\<close> is dropped.  Nothing waits
  for a gap below \<open>c\<close> to close.\<close>

primcorec union_op ::
  "(2 \<Rightarrow> tpset) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (tp \<rightharpoonup> event_data list set) \<Rightarrow> event_data binary_op" where
  "union_op dn attrs X = Op (\<lambda>ev. case ev of
       Val k i v \<Rightarrow>
         (let v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)
          in (if v' \<in> (case X i of Some s \<Rightarrow> s | None \<Rightarrow> {})
              then ([], union_op dn attrs X)
              else ([oVal i v'],
                    union_op dn attrs (X(i \<mapsto> (case X i of Some s \<Rightarrow> insert v' s | None \<Rightarrow> {v'}))))))
     | TS i t \<Rightarrow> ([], union_op dn attrs X)
     | Stl k c \<Rightarrow>
         (let dn' = dn(k := tps_insert c (dn k))
          in (settle (newly_joint_dn k c dn),
              union_op dn' attrs (if covered (dn (other k)) c then X(c := None) else X))))"
lemma announced_union_op_Stl:
  "announced (fst (step (union_op dn attrs X) (Stl k c))) = newly_joint_dn k c dn"
  by (simp add: announced_settle newly_joint_dn_finite Let_def)

section \<open>Completion: the intersection delta\<close>


lemma union_op_completion:
  assumes dn\<alpha>: "set_of (dn 1) = compl_set \<pi> \<alpha>"
      and grow: "compl_set \<pi>' \<beta> = compl_set \<pi> \<beta> \<union> {c}"
      and same: "compl_set \<pi>' \<alpha> = compl_set \<pi> \<alpha>"
      and fresh: "{c} \<inter> compl_set \<pi> \<beta> = {}"
  shows "completion_ok \<pi> \<pi>' (fst (step (union_op dn attrs X) (Stl 2 c))) (tra.Union \<alpha> \<beta>)"
proof -
  have a: "announced (fst (step (union_op dn attrs X) (Stl 2 c))) = newly_joint_dn 2 c dn"
    by (rule announced_union_op_Stl)
  have b: "newly_joint_dn 2 c dn =
           (compl_set \<pi>' \<alpha> \<inter> compl_set \<pi>' \<beta>) - (compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>)"
    unfolding newly_joint_dn_def other_def covered_def using dn\<alpha> grow same fresh by auto
  show ?thesis unfolding completion_ok_def a b by simp
qed

section \<open>The dedup step and the two-channel combinatorics\<close>

definition union_next_X ::
  "(2 \<Rightarrow> nat list) \<Rightarrow> (tp \<rightharpoonup> event_data list set) \<Rightarrow> 2 \<Rightarrow> tp \<Rightarrow> event_data list \<Rightarrow> (tp \<rightharpoonup> event_data list set)"
  where
  "union_next_X attrs X k i v =
     (let v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)
      in if v' \<in> (case X i of Some s \<Rightarrow> s | None \<Rightarrow> {}) then X
         else X(i \<mapsto> (case X i of Some s \<Rightarrow> insert v' s | None \<Rightarrow> {v'})))"

lemma union_op_val_next:
  "snd (step (union_op dn attrs X) (Val k i v)) = union_op dn attrs (union_next_X attrs X k i v)"
  by (simp add: union_next_X_def Let_def)

lemma union_op_val_verdict:
  "{(u, j). oVal j u \<in> set (fst (step (union_op dn attrs X) (Val k i v)))}
     = {((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i)} - emitted X"
  by (auto simp: Let_def emitted_def split: option.splits if_splits)

lemma union_op_val_emitted:
  "emitted (union_next_X attrs X k i v)
     = emitted X \<union> {(u, j). oVal j u \<in> set (fst (step (union_op dn attrs X) (Val k i v)))}"
    by (auto simp: union_next_X_def emitted_def Let_def split: option.splits if_splits)

lemma UNION_insert_val:
  "UNION attrs {(u, j). Val (1::2) j u \<in> set (Val k i v # is)}
               {(u, j). Val 2 j u \<in> set (Val k i v # is)}
   = insert ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i)
       (UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is})"
  using exhaust_2'[of k] by (auto simp: UNION_def map_prod_def)

lemma UNION_no_val:
  assumes "\<forall>j u. Val (1::2) j u \<noteq> a \<and> Val 2 j u \<noteq> a"
  shows "UNION attrs {(u, j). Val (1::2) j u \<in> set (a # is)} {(u, j). Val 2 j u \<in> set (a # is)}
       = UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}"
  using assms by (auto simp: UNION_def map_prod_def)

section \<open>Union's inputs avoid the jointly settled time-points\<close>

lemma union_input_not_joint:
  assumes vo: "valid_inputs dn attrs is"
      and "(u, j) \<in> UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}"
  shows "\<not> (covered (dn 1) j \<and> covered (dn 2) j)"
proof -
  from assms(2) consider (a) w where "Val 1 j w \<in> set is" | (b) w where "Val 2 j w \<in> set is"
    by (auto simp: UNION_def map_prod_def)
  thus ?thesis
  proof cases
    case a
    from valid_inputs_Val_uncovered[OF vo a] show ?thesis by simp
  next
    case b
    from valid_inputs_Val_uncovered[OF vo b] show ?thesis by simp
  qed
qed

section \<open>The batch verdict, with GC\<close>

text \<open>The GC forces \<^const>\<open>valid_inputs\<close> into the statement: it is what says an incoming
  tuple sits at a time-point its channel has not yet settled, hence not at a jointly settled
  time-point, which is where the GC clears.  Without it the operator would be free to receive a
  tuple at a settled time-point whose dedup entry had already been collected, and the verdict could
  be re-emitted.\<close>
lemma union_op_verdict_steps:
  "valid_inputs dn attrs is \<Longrightarrow>
   steps (union_op dn attrs X) is = (out, M) \<Longrightarrow>
   (\<exists>dn' X'. M = union_op dn' attrs X') \<and>
   {(v, i). oVal i v \<in> set out}
     = UNION attrs {(v, i). Val (1::2) i v \<in> set is} {(v, i). Val 2 i v \<in> set is} - emitted X"
proof (induct "is" arbitrary: dn X out M)
  case Nil
  thus ?case by (auto simp: UNION_def)
next
  case (Cons a "is")
  obtain o1 M1 where s1: "step (union_op dn attrs X) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 is = (o2, M2)" by fastforce
  from Cons.prems(2) s1 s2 have outM: "out = o1 @ o2" "M = M2" by (simp_all add: steps_Cons)
  show ?case
  proof (cases a)
    case (Val k i v)
    let ?vk = "(if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)"
    from Cons.prems(1) Val have voV: "valid_inputs dn attrs is" by simp
    have M1: "M1 = union_op dn attrs (union_next_X attrs X k i v)"
      using s1 Val union_op_val_next[of dn attrs X k i v] by simp
    have o1set: "{(u, j). oVal j u \<in> set o1} = {(?vk, i)} - emitted X"
      using s1 Val union_op_val_verdict[of dn attrs X k i v] by simp
    have rem: "emitted (union_next_X attrs X k i v) = emitted X \<union> {(u, j). oVal j u \<in> set o1}"
      using s1 Val union_op_val_emitted[of attrs X k i v dn] by simp
    from Cons.hyps[OF voV s2[unfolded M1]] obtain
        Mform: "\<exists>dn' X'. M2 = union_op dn' attrs X'"
      and val2: "{(u, j). oVal j u \<in> set o2}
               = UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}
                   - emitted (union_next_X attrs X k i v)" by blast
    have UN: "UNION attrs {(u, j). Val (1::2) j u \<in> set (a # is)} {(u, j). Val 2 j u \<in> set (a # is)}
            = insert (?vk, i) (UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is})"
      unfolding Val by (rule UNION_insert_val)
    show ?thesis
    proof (intro conjI)
      show "\<exists>dn' X'. M = union_op dn' attrs X'" unfolding outM(2) using Mform by blast
      have split: "{(v, i). oVal i v \<in> set out}
                 = {(u, j). oVal j u \<in> set o1} \<union> {(u, j). oVal j u \<in> set o2}"
        unfolding outM(1) by auto
      have step2: "{(u, j). oVal j u \<in> set o2}
                 = UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}
                     - (emitted X \<union> ({(?vk, i)} - emitted X))"
        using val2 rem o1set by simp
      show "{(v, i). oVal i v \<in> set out}
          = UNION attrs {(v, i). Val (1::2) i v \<in> set (a # is)} {(v, i). Val 2 i v \<in> set (a # is)}
            - emitted X"
        unfolding UN split step2 o1set by blast
    qed
  next
    case (TS i t)
    have M1: "M1 = union_op dn attrs X" and o1: "o1 = []" using s1 TS by simp_all
    from Cons.prems(1) TS have voT: "valid_inputs dn attrs is" by simp
    from Cons.hyps[OF voT s2[unfolded M1]] obtain
        Mform: "\<exists>dn' X'. M2 = union_op dn' attrs X'"
      and val2: "{(u, j). oVal j u \<in> set o2}
               = UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is} - emitted X" by blast
    have UN: "UNION attrs {(u, j). Val (1::2) j u \<in> set (a # is)} {(u, j). Val 2 j u \<in> set (a # is)}
            = UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}"
      unfolding TS by (rule UNION_no_val) simp
    show ?thesis
    proof (intro conjI)
      show "\<exists>dn' X'. M = union_op dn' attrs X'" unfolding outM(2) using Mform by blast
      have split: "{(v, i). oVal i v \<in> set out}
                 = {(u, j). oVal j u \<in> set o1} \<union> {(u, j). oVal j u \<in> set o2}"
        unfolding outM(1) by auto
      have o1v: "{(u, j). oVal j u \<in> set o1} = {}" using o1 by simp
      show "{(v, i). oVal i v \<in> set out}
          = UNION attrs {(v, i). Val (1::2) i v \<in> set (a # is)} {(v, i). Val 2 i v \<in> set (a # is)}
            - emitted X"
        unfolding UN split o1v val2 by simp
    qed
  next
    case (Stl k c)
    define dn' where "dn' = dn(k := tps_insert c (dn k))"
    define X' where "X' = (if covered (dn (other k)) c then X(c := None) else X)"
    have M1: "M1 = union_op dn' attrs X'"
      and o1: "o1 = settle (newly_joint_dn k c dn)"
      using s1 Stl by (simp_all add: dn'_def X'_def Let_def)
    from Cons.prems(1) Stl have vo: "valid_inputs dn' attrs is" by (simp add: dn'_def)
    from Cons.hyps[OF vo s2[unfolded M1]] obtain
        Mform: "\<exists>dn' X'. M2 = union_op dn' attrs X'"
      and val2: "{(u, j). oVal j u \<in> set o2}
               = UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}
                   - emitted X'" by blast
    text \<open>The entry is only dropped when \<open>c\<close> becomes jointly settled, and no remaining input
      lands at a jointly settled time-point.\<close>
    have joint: "covered (dn' 1) c \<and> covered (dn' 2) c" if "covered (dn (other k)) c"
      using that exhaust_2'[of k] by (auto simp: dn'_def other_def covered_def)
    have gc: "UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}
                - emitted X'
            = UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is} - emitted X"
      using union_input_not_joint[OF vo] joint unfolding X'_def by (auto simp: emitted_clear)
    have UN: "UNION attrs {(u, j). Val (1::2) j u \<in> set (a # is)} {(u, j). Val 2 j u \<in> set (a # is)}
            = UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}"
      unfolding Stl by (rule UNION_no_val) simp
    have o1v: "{(u, j). oVal j u \<in> set o1} = {}" unfolding o1 by (rule no_oVal_settle_set)
    show ?thesis
    proof (intro conjI)
      show "\<exists>dn' X'. M = union_op dn' attrs X'" unfolding outM(2) using Mform by blast
      have split: "{(v, i). oVal i v \<in> set out}
                 = {(u, j). oVal j u \<in> set o1} \<union> {(u, j). oVal j u \<in> set o2}"
        unfolding outM(1) by auto
      show "{(v, i). oVal i v \<in> set out}
          = UNION attrs {(v, i). Val (1::2) i v \<in> set (a # is)} {(v, i). Val 2 i v \<in> set (a # is)}
            - emitted X"
        unfolding UN split o1v val2 gc by simp
    qed
  qed
qed

section \<open>Spec-level verdict law\<close>

lemma oooverdicts_Union:
  assumes "FV_tra \<alpha> = FV_tra \<beta>"
  shows "oooverdicts \<pi> (Union \<alpha> \<beta>)
       = UNION (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
proof -
  have fvU: "fv_tra (Union \<alpha> \<beta>) = fv_tra \<alpha>"
    using assms by (simp add: sane_union_idle)
  show ?thesis
    unfolding oooverdicts_def UNION_def fvU
    using assms by (auto simp: map_prod_def split_beta image_iff perm_tuple_map) (metis assms perm_tuple_map)
qed

section \<open>Completion over a whole batch: the announcements telescope\<close>

text \<open>Per token the operator announces the newly jointly decided set; over a batch those sum to
  the delta of the intersection.  Stated additively, so it needs no freshness hypothesis, and the
  subtractive form of the obligation follows at the assembly site.\<close>

lemma union_op_announced_steps:
  "steps (union_op dn attrs X) is = (out, M) \<Longrightarrow>
   announced out \<union> (set_of (dn 1) \<inter> set_of (dn 2))
     = set_of (final_dn dn is 1) \<inter> set_of (final_dn dn is 2)"
proof (induct "is" arbitrary: dn X out M)
  case Nil thus ?case by simp
next
  case (Cons a "is")
  obtain o1 M1 where s1: "step (union_op dn attrs X) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 is = (o2, M2)" by fastforce
  from Cons.prems s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  show ?case
  proof (cases a)
    case (Val k i v)
    have o1: "announced o1 = {}" using s1 Val by (auto simp: Let_def split: if_splits)
    have M1: "M1 = union_op dn attrs (union_next_X attrs X k i v)"
      using s1 Val union_op_val_next[of dn attrs X k i v] by simp
    from Cons.hyps[OF s2[unfolded M1]] show ?thesis unfolding outM using o1 Val by simp
  next
    case (TS i t)
    have o1: "announced o1 = {}" and M1: "M1 = union_op dn attrs X" using s1 TS by simp_all
    from Cons.hyps[OF s2[unfolded M1]] show ?thesis unfolding outM using o1 TS by simp
  next
    case (Stl k c)
    define dn' where "dn' = dn(k := tps_insert c (dn k))"
    have o1e: "o1 = settle (newly_joint_dn k c dn)"
      using s1 Stl by (simp add: Let_def)
    have o1: "announced o1 = newly_joint_dn k c dn"
      unfolding o1e by (rule announced_settle[OF newly_joint_dn_finite])
    have M1: "M1 = union_op dn' attrs (if covered (dn (other k)) c then X(c := None) else X)"
      using s1 Stl by (simp add: dn'_def Let_def)
    from Cons.hyps[OF s2[unfolded M1]]
    have ih: "announced o2 \<union> (set_of (dn' 1) \<inter> set_of (dn' 2))
            = set_of (final_dn dn' is 1) \<inter> set_of (final_dn dn' is 2)" .
    have step: "newly_joint_dn k c dn \<union> (set_of (dn 1) \<inter> set_of (dn 2))
              = set_of (dn' 1) \<inter> set_of (dn' 2)"
      unfolding dn'_def by (rule newly_joint_dn_step)
    have "announced out \<union> (set_of (dn 1) \<inter> set_of (dn 2))
        = announced o2 \<union> (newly_joint_dn k c dn \<union> (set_of (dn 1) \<inter> set_of (dn 2)))"
      unfolding outM using o1 by auto
    also have "\<dots> = announced o2 \<union> (set_of (dn' 1) \<inter> set_of (dn' 2))" unfolding step ..
    also have "\<dots> = set_of (final_dn dn' is 1) \<inter> set_of (final_dn dn' is 2)" by (rule ih)
    finally show ?thesis using Stl by (simp add: dn'_def)
  qed
qed

section \<open>Legality over a whole batch\<close>

text \<open>The emitted tuples have channel 1's width (channel 2's are permuted into that layout) and
  they sit at time-points their channel has not completed, so both halves of output legality come
  from \<^const>\<open>valid_inputs\<close>.  The completed set the claims are fresh against is the joint one,
  which is what \<^const>\<open>step_ok\<close> asks for.\<close>

lemma union_op_legal_steps:
  "valid_inputs dn attrs is \<Longrightarrow>
   length (attrs 1) = length (attrs 2) \<Longrightarrow>
   steps (union_op dn attrs X) is = (out, M) \<Longrightarrow>
   valid_outputs (set_of (dn 1) \<inter> set_of (dn 2)) (length (attrs 1)) out"
proof (induct "is" arbitrary: dn X out M)
  case Nil thus ?case by simp
next
  case (Cons a "is")
  obtain o1 M1 where s1: "step (union_op dn attrs X) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 is = (o2, M2)" by fastforce
  from Cons.prems(3) s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  have leq: "length (attrs 1) = length (attrs 2)" using Cons.prems(2) .
  show ?case
  proof (cases a)
    case (Val k i v)
    from Cons.prems(1) Val have nc: "\<not> covered (dn k) i"
      and lv: "length v = length (attrs k)" and vo: "valid_inputs dn attrs is" by simp_all
    have M1: "M1 = union_op dn attrs (union_next_X attrs X k i v)"
      using s1 Val union_op_val_next[of dn attrs X k i v] by simp
    have o1: "o1 = [] \<or> o1 = [oVal i (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)]"
      using s1 Val by (auto simp: Let_def split: if_splits)
    have lw: "length (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) = length (attrs 1)"
      using lv leq by (cases "k = 1") auto
    have fresh: "i \<notin> set_of (dn 1) \<inter> set_of (dn 2)"
      using nc exhaust_2'[of k] unfolding covered_def by auto
    from Cons.hyps[OF vo leq s2[unfolded M1]]
    have "valid_outputs (set_of (dn 1) \<inter> set_of (dn 2)) (length (attrs 1)) o2" .
    thus ?thesis unfolding outM using o1 lw fresh by auto
  next
    case (TS i t)
    have o1: "o1 = []" and M1: "M1 = union_op dn attrs X" using s1 TS by simp_all
    from Cons.prems(1) TS have vo: "valid_inputs dn attrs is" by simp
    from Cons.hyps[OF vo leq s2[unfolded M1]] show ?thesis unfolding outM by (simp add: o1)
  next
    case (Stl k c)
    define dn' where "dn' = dn(k := tps_insert c (dn k))"
    from Cons.prems(1) Stl have dj: "{c} \<inter> set_of (dn k) = {}"
      and vo: "valid_inputs dn' attrs is" by (simp_all add: dn'_def)
    have o1: "o1 = settle (newly_joint_dn k c dn)"
      and M1: "M1 = union_op dn' attrs (if covered (dn (other k)) c then X(c := None) else X)"
      using s1 Stl by (simp_all add: dn'_def Let_def)
    from Cons.hyps[OF vo leq s2[unfolded M1]]
    have ih: "valid_outputs (set_of (dn' 1) \<inter> set_of (dn' 2)) (length (attrs 1)) o2" .
    text \<open>The claims this token emits are exactly the newly joint points, which are fresh against
      the old intersection and grow it to the new one; that is the \<^const>\<open>settle\<close>
      legality obligation, and it is where the point-split form earns its keep.\<close>
    have jfresh: "newly_joint_dn k c dn \<inter> (set_of (dn 1) \<inter> set_of (dn 2)) = {}"
      using dj exhaust_2'[of k] unfolding newly_joint_dn_def other_def covered_def by auto
    have jgrow: "set_of (dn' 1) \<inter> set_of (dn' 2)
               = (set_of (dn 1) \<inter> set_of (dn 2)) \<union> newly_joint_dn k c dn"
      unfolding dn'_def using newly_joint_dn_step by blast
    have "valid_outputs (set_of (dn 1) \<inter> set_of (dn 2)) (length (attrs 1)) (o1 @ o2)"
      unfolding o1 using settle_legal[OF newly_joint_dn_finite jfresh
        ih[unfolded jgrow]] by simp
    thus ?thesis unfolding outM .
  qed
qed

section \<open>The invariant a binary operator carries, and the assembly\<close>

text \<open>A binary operator's state has to relate to BOTH children, so its invariant names three
  things: the per-channel completed sets, and the dedup history cut at the jointly settled time-points.  This is the
  \<open>wf_state\<close> content for Union, in the smallest form the obligations actually need.\<close>

text \<open>Well-formedness in the prefix development's shape (\<open>wf_union\<close>): ONE predicate holding
  the per-channel completed sets, the attribute agreements, the shared-free-variable condition, and
  the dedup history cut at the jointly settled time-points.\<close>

definition wf_union ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> tra \<Rightarrow>
   (2 \<Rightarrow> tpset) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (tp \<rightharpoonup> event_data list set) \<Rightarrow> bool" where
  "wf_union \<pi> \<alpha> \<beta> dn attrs X \<longleftrightarrow>
     set_of (dn 1) = compl_set \<pi> \<alpha> \<and> set_of (dn 2) = compl_set \<pi> \<beta> \<and>
     attrs 1 = fv_tra \<alpha> \<and> attrs 2 = fv_tra \<beta> \<and>
     FV_tra \<alpha> = FV_tra \<beta> \<and>
     emitted X = {(w, j) \<in> oooverdicts \<pi> (tra.Union \<alpha> \<beta>).
                     j \<notin> compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>}"
text \<open>The assembly.  The merged input stream is described by what it carries per channel: the
  channel-\<open>k\<close> verdicts are that child's delta, and the channel-\<open>k\<close> claims move that
  child's completed set to its new value.  Those are exactly the two halves of each child's
  \<^const>\<open>step_ok\<close>, re-expressed on the merged stream, and nothing else about the interleaving
  matters: the operator is insensitive to the ORDER in which the two channels' tokens arrive,
  which is the property that makes it usable in an out-of-order dataflow.\<close>

theorem union_op_step_ok:
  assumes wf: "wf_union \<pi> \<alpha> \<beta> dn attrs X"
      and steps: "steps (union_op dn attrs X) is = (out, M)"
      and legal: "valid_inputs dn attrs is"
      and fvU: "length (fv_tra (tra.Union \<alpha> \<beta>)) = length (attrs 1)"
      and merge1: "{(v, i). Val (1::2) i v \<in> set is} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
      and merge2: "{(v, i). Val (2::2) i v \<in> set is} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and fin1: "set_of (final_dn dn is 1) = compl_set \<pi>' \<alpha>"
      and fin2: "set_of (final_dn dn is 2) = compl_set \<pi>' \<beta>"
  shows "step_ok \<pi> \<pi>' out (tra.Union \<alpha> \<beta>)"
proof -
  from wf have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    and attrs1: "attrs 1 = fv_tra \<alpha>" and attrs2: "attrs 2 = fv_tra \<beta>"
    and fvab: "FV_tra \<alpha> = FV_tra \<beta>"
    and hist: "emitted X = {(w, j) \<in> oooverdicts \<pi> (tra.Union \<alpha> \<beta>).
                              j \<notin> compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>}"
    unfolding wf_union_def by auto
  have widths: "length (attrs 1) = length (attrs 2)" using attrs1 attrs2 fvab by simp
  text \<open>The two specification instances used below are NOT hypotheses: they are
    \<open>oooverdicts_Union\<close>, proven in this file.  Taking them as assumptions was an artefact of
    building this proof before the top-level statement existed.\<close>
  have attrsE: "(\<lambda>k. if k = (1::2) then fv_tra \<alpha> else fv_tra \<beta>) = attrs"
  proof (rule ext)
    fix k :: 2
    show "(if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) = attrs k"
      using attrs1 attrs2 exhaust_2'[of k] by auto
  qed
  have spec: "oooverdicts \<pi>' (tra.Union \<alpha> \<beta>)
            = UNION attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
    using oooverdicts_Union[OF fvab, of \<pi>'] unfolding attrsE .
  have spec': "oooverdicts \<pi> (tra.Union \<alpha> \<beta>)
             = UNION attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
    using oooverdicts_Union[OF fvab, of \<pi>] unfolding attrsE .
  note VS = union_op_verdict_steps[OF legal steps]
  have out_val: "{(v, i). oVal i v \<in> set out}
               = UNION attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)
                   - emitted X"
    using VS unfolding merge1 merge2 by blast
  show ?thesis unfolding step_ok_def
  proof (intro conjI)
    text \<open>Verdicts.  UNION distributes over the two deltas into the delta of the two unions,
      minus what was already emitted; the history is that earlier union cut at the jointly settled
      time-points, and by freshness the delta avoids those, so the cut is invisible.\<close>
    show "{(v, i). oVal i v \<in> set out}
        = oooverdicts \<pi>' (tra.Union \<alpha> \<beta>) - oooverdicts \<pi> (tra.Union \<alpha> \<beta>)"
    proof (intro equalityI subsetI)
      fix p assume "p \<in> {(v, i). oVal i v \<in> set out}"
      then have pin: "p \<in> UNION attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>)
                             (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)"
        and pout: "p \<notin> emitted X" unfolding out_val by auto
      from pin have "p \<in> UNION attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
        by (auto simp: UNION_def map_prod_def)
      hence inN: "p \<in> oooverdicts \<pi>' (tra.Union \<alpha> \<beta>)" unfolding spec .
      text \<open>Why the emitted tuple cannot be an OLD verdict: the history is the old verdict set cut
        at the jointly settled time-points, so an old verdict outside the history must sit at one of
        them; but this tuple came from a fresh child verdict, and \<open>union_input_not_joint\<close> keeps
        those away from them.  The GC is what makes this argument necessary, and freshness of the
        inputs is what makes it work.\<close>
      have "p \<notin> oooverdicts \<pi> (tra.Union \<alpha> \<beta>)"
      proof
        assume pO: "p \<in> oooverdicts \<pi> (tra.Union \<alpha> \<beta>)"
        obtain w j where pj: "p = (w, j)" by (cases p)
        have "j \<in> compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
          using pO pout hist unfolding pj by auto
        moreover have "\<not> (covered (dn 1) j \<and> covered (dn 2) j)"
          using union_input_not_joint[OF legal] pin unfolding pj merge1[symmetric] merge2[symmetric] .
        ultimately show False using d1 d2 unfolding covered_def by blast
      qed      with inN show "p \<in> oooverdicts \<pi>' (tra.Union \<alpha> \<beta>) - oooverdicts \<pi> (tra.Union \<alpha> \<beta>)" by simp
    next
      fix p assume p: "p \<in> oooverdicts \<pi>' (tra.Union \<alpha> \<beta>) - oooverdicts \<pi> (tra.Union \<alpha> \<beta>)"
      hence "p \<in> UNION attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
               - UNION attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        unfolding spec[symmetric] spec'[symmetric] by simp
      hence "p \<in> UNION attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)"
        by (auto simp: UNION_def map_prod_def)
      moreover have "p \<notin> emitted X" using p hist by auto
      ultimately show "p \<in> {(v, i). oVal i v \<in> set out}" unfolding out_val by simp
    qed
    text \<open>Completion.  The telescoping lemma gives the additive form; the children's own
      completed sets at \<open>\<pi>'\<close> turn it into the intersection delta, which IS
      \<^const>\<open>compl_set\<close> at Union.\<close>
    show "announced out = compl_set \<pi>' (tra.Union \<alpha> \<beta>) - compl_set \<pi> (tra.Union \<alpha> \<beta>)"
    proof -
      have tele: "announced out \<union> (set_of (dn 1) \<inter> set_of (dn 2))
                = set_of (final_dn dn is 1) \<inter> set_of (final_dn dn is 2)"
        by (rule union_op_announced_steps[OF steps])
      have disj: "announced out \<inter> (set_of (dn 1) \<inter> set_of (dn 2)) = {}"
        using announced_fresh[OF union_op_legal_steps[OF legal widths steps]] by blast
      from tele disj show ?thesis unfolding d1 d2 fin1 fin2 by auto
    qed
    show "valid_outputs (compl_set \<pi> (tra.Union \<alpha> \<beta>))
            (length (fv_tra (tra.Union \<alpha> \<beta>))) out"
      using union_op_legal_steps[OF legal widths steps] unfolding d1 d2 fvU by simp
  qed
qed

section \<open>The state a batch leaves behind\<close>

text \<open>The companion to the verdict lemma, in the shape \<open>exists_op_state_steps\<close> established:
  the verdict lemma only says the final state IS a \<^const>\<open>union_op\<close>, which is useless for
  preservation.  The completed sets evolve exactly as \<^const>\<open>final_dn\<close> describes, and the dedup
  history gains the batch's tuples, minus the time-points that are jointly settled at the END of
  the batch.  As there, the incoming history must already be cut -- otherwise the empty-batch
  case is false.\<close>

lemma union_op_state_steps:
  "valid_inputs dn attrs is \<Longrightarrow>
   emitted X \<subseteq> {(w, j). \<not> (covered (dn 1) j \<and> covered (dn 2) j)} \<Longrightarrow>
   steps (union_op dn attrs X) is = (out, M) \<Longrightarrow>
   (\<exists>X'. M = union_op (final_dn dn is) attrs X' \<and>
      emitted X' = {(w, j) \<in> emitted X \<union> UNION attrs {(v, i). Val (1::2) i v \<in> set is}
                                                {(v, i). Val 2 i v \<in> set is}.
                       \<not> (covered (final_dn dn is 1) j \<and> covered (final_dn dn is 2) j)})"
proof (induct "is" arbitrary: dn X out M)
  case Nil
  have Meq: "M = union_op dn attrs X" using Nil.prems(3) by simp
  have emptyU: "UNION attrs {(v, i). Val (1::2) i v \<in> set []} {(v, i). Val 2 i v \<in> set []} = {}"
    by (simp add: UNION_def)
  show ?case
  proof (intro exI conjI)
    show "M = union_op (final_dn dn []) attrs X" unfolding Meq by simp
    show "emitted X = {(w, j) \<in> emitted X \<union> UNION attrs {(v, i). Val (1::2) i v \<in> set []}
                                                 {(v, i). Val 2 i v \<in> set []}.
                          \<not> (covered (final_dn dn [] 1) j \<and> covered (final_dn dn [] 2) j)}"
      unfolding emptyU using Nil.prems(2) by auto
  qed
next
  case (Cons a "is")
  obtain o1 M1 where s1: "step (union_op dn attrs X) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 is = (o2, M2)" by fastforce
  from Cons.prems(3) s1 s2 have Meq: "M = M2" by (simp add: steps_Cons)
  show ?case
  proof (cases a)
    case (Val k i v)
    let ?vk = "(if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)"
    from Cons.prems(1) Val have nc: "\<not> covered (dn k) i" and vo: "valid_inputs dn attrs is"
      by simp_all
    have M1eq: "M1 = union_op dn attrs (union_next_X attrs X k i v)"
      using s1 Val union_op_val_next[of dn attrs X k i v] by simp
    text \<open>Freshness keeps the newly recorded tuple off the jointly settled time-points, so the
      pre-cut hypothesis survives the update.\<close>
    have inj: "\<not> (covered (dn 1) i \<and> covered (dn 2) i)"
      using nc exhaust_2'[of k] by auto
    have remnext: "emitted (union_next_X attrs X k i v) = emitted X \<union> {(?vk, i)}"
    proof -
      have "emitted (union_next_X attrs X k i v)
          = emitted X \<union> {(u, j). oVal j u \<in> set (fst (step (union_op dn attrs X) (Val k i v)))}"
        by (rule union_op_val_emitted)
      also have "\<dots> = emitted X \<union> ({(?vk, i)} - emitted X)"
        using union_op_val_verdict[of dn attrs X k i v] by simp
      finally show ?thesis by blast
    qed
    have cutnext: "emitted (union_next_X attrs X k i v)
                 \<subseteq> {(w, j). \<not> (covered (dn 1) j \<and> covered (dn 2) j)}"
      unfolding remnext using Cons.prems(2) inj by auto
    from Cons.hyps[OF vo cutnext s2[unfolded M1eq]]
    obtain X' where ih: "M2 = union_op (final_dn dn is) attrs X'"
      and ihb: "emitted X'
              = {(w, j) \<in> emitted (union_next_X attrs X k i v)
                            \<union> UNION attrs {(v, i). Val 1 i v \<in> set is} {(v, i). Val 2 i v \<in> set is}.
                   \<not> (covered (final_dn dn is 1) j \<and> covered (final_dn dn is 2) j)}" by blast
    have UN: "UNION attrs {(u, j). Val (1::2) j u \<in> set (a # is)} {(u, j). Val 2 j u \<in> set (a # is)}
            = insert (?vk, i) (UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is})"
      unfolding Val by (rule UNION_insert_val)
    show ?thesis
    proof (intro exI conjI)
      show "M = union_op (final_dn dn (a # is)) attrs X'" unfolding Meq ih using Val by simp
      show "emitted X'
          = {(w, j) \<in> emitted X \<union> UNION attrs {(v, i). Val (1::2) i v \<in> set (a # is)}
                                       {(v, i). Val 2 i v \<in> set (a # is)}.
               \<not> (covered (final_dn dn (a # is) 1) j \<and> covered (final_dn dn (a # is) 2) j)}"
        unfolding ihb remnext UN using Val by auto
    qed
  next
    case (TS i t)
    have M1eq: "M1 = union_op dn attrs X" using s1 TS by simp
    from Cons.prems(1) TS have vo: "valid_inputs dn attrs is" by simp
    from Cons.hyps[OF vo Cons.prems(2) s2[unfolded M1eq]]
    obtain X' where ih: "M2 = union_op (final_dn dn is) attrs X'"
      and ihb: "emitted X'
              = {(w, j) \<in> emitted X
                            \<union> UNION attrs {(v, i). Val 1 i v \<in> set is} {(v, i). Val 2 i v \<in> set is}.
                   \<not> (covered (final_dn dn is 1) j \<and> covered (final_dn dn is 2) j)}" by blast
    have UN: "UNION attrs {(u, j). Val (1::2) j u \<in> set (a # is)} {(u, j). Val 2 j u \<in> set (a # is)}
            = UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}"
      unfolding TS by (rule UNION_no_val) simp
    show ?thesis
    proof (intro exI conjI)
      show "M = union_op (final_dn dn (a # is)) attrs X'" unfolding Meq ih using TS by simp
      show "emitted X'
          = {(w, j) \<in> emitted X \<union> UNION attrs {(v, i). Val (1::2) i v \<in> set (a # is)}
                                       {(v, i). Val 2 i v \<in> set (a # is)}.
               \<not> (covered (final_dn dn (a # is) 1) j \<and> covered (final_dn dn (a # is) 2) j)}"
        unfolding ihb UN using TS by simp
    qed
  next
    case (Stl k c)
    define dn1 where "dn1 = dn(k := tps_insert c (dn k))"
    define X1 where "X1 = (if covered (dn (other k)) c then X(c := None) else X)"
    have M1eq: "M1 = union_op dn1 attrs X1"
      using s1 Stl by (simp add: dn1_def X1_def Let_def)
    from Cons.prems(1) Stl have vo: "valid_inputs dn1 attrs is" by (simp add: dn1_def)
    have cov1: "covered (dn1 k') j \<longleftrightarrow> covered (dn k') j \<or> (k' = k \<and> j = c)" for k' j
      unfolding dn1_def covered_def by auto
    text \<open>The only time-point that can become jointly settled here is \<open>c\<close>, and its entry is
      dropped exactly when it does.\<close>
    have cutgc: "emitted X1 \<subseteq> {(w, j). \<not> (covered (dn1 1) j \<and> covered (dn1 2) j)}"
      using Cons.prems(2) exhaust_2'[of k] unfolding X1_def cov1
      by (auto simp: emitted_clear other_def)
    from Cons.hyps[OF vo cutgc s2[unfolded M1eq]]
    obtain X' where ih: "M2 = union_op (final_dn dn1 is) attrs X'"
      and ihb: "emitted X'
              = {(w, j) \<in> emitted X1
                            \<union> UNION attrs {(v, i). Val 1 i v \<in> set is} {(v, i). Val 2 i v \<in> set is}.
                   \<not> (covered (final_dn dn1 is 1) j \<and> covered (final_dn dn1 is 2) j)}" by blast
    text \<open>The dropped entry sits at a time-point that is jointly settled from now on, so the final
      cut removes it anyway.\<close>
    have jc: "covered (final_dn dn1 is 1) c \<and> covered (final_dn dn1 is 2) c"
      if "covered (dn (other k)) c"
      using that exhaust_2'[of k] covered_final_dn[of dn1 _ c "is"] cov1
      by (auto simp: other_def)
    have UN: "UNION attrs {(u, j). Val (1::2) j u \<in> set (a # is)} {(u, j). Val 2 j u \<in> set (a # is)}
            = UNION attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}"
      unfolding Stl by (rule UNION_no_val) simp
    have fin: "final_dn dn (a # is) = final_dn dn1 is"
      unfolding dn1_def using Stl by simp
    show ?thesis
    proof (intro exI conjI)
      show "M = union_op (final_dn dn (a # is)) attrs X'" unfolding Meq ih fin by rule
      show "emitted X'
          = {(w, j) \<in> emitted X \<union> UNION attrs {(v, i). Val (1::2) i v \<in> set (a # is)}
                                       {(v, i). Val 2 i v \<in> set (a # is)}.
               \<not> (covered (final_dn dn (a # is) 1) j \<and> covered (final_dn dn (a # is) 2) j)}"
        unfolding ihb UN fin X1_def using jc by (auto simp: emitted_clear)
    qed
  qed
qed
end
