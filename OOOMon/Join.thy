theory Join
  imports OpsCommon
begin

section \<open>The operator, with per-time-point GC\<close>

text \<open>Join emits the matches of an incoming tuple against the OTHER channel's buffer at the same
  time-point and files the tuple away (channel 1 as the left operand, channel 2 as the right).  A
  joined pair is produced once, when the second of its two tuples arrives, so no dedup history is
  needed on the verdict side.  A tuple is only worth keeping while the other channel can still
  send a partner at its time-point: once the other channel has settled \<open>i\<close>, no partner will
  come.  So a tuple arriving at a time-point the other channel has already settled is not filed at
  all, and when channel \<open>k\<close> settles \<open>c\<close> the other channel's entries at \<open>c\<close> are dropped.
  This is AntiJoin's collection discipline, and it never waits for a gap below \<open>c\<close> to close.\<close>

primcorec join_op ::
  "(2 \<Rightarrow> tpset) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> 'a bufs \<Rightarrow> 'a binary_op" where
  "join_op dn attrs bufs = Op (\<lambda>ev. case ev of
       Val k i v \<Rightarrow>
         (let join_res = (if k = 1
                          then join_with_buffer_rhs (attrs 1) v (attrs 2) (buf_at bufs 2 i)
                          else join_with_buffer_lhs (attrs 1) (buf_at bufs 1 i) (attrs 2) v)
          in (map (oVal i) join_res,
              join_op dn attrs (if covered (dn (other k)) i then bufs else buf_add k i v bufs)))
     | TS i t \<Rightarrow> ([], join_op dn attrs bufs)
     | Stl k c \<Rightarrow>
         (let dn' = dn(k := tps_insert c (dn k))
          in (settle (newly_joint_dn k c dn),
              join_op dn' attrs (buf_clear (other k) c bufs))))"
lemma announced_join_op_Stl:
  "announced (fst (step (join_op dn attrs bufs) (Stl k c))) = newly_joint_dn k c dn"
  by (simp add: announced_settle newly_joint_dn_finite Let_def)

section \<open>Completion: the intersection delta\<close>

lemma join_op_completion:
  assumes dn\<alpha>: "set_of (dn 1) = compl_set \<pi> \<alpha>"
      and grow: "compl_set \<pi>' \<beta> = compl_set \<pi> \<beta> \<union> {c}"
      and same: "compl_set \<pi>' \<alpha> = compl_set \<pi> \<alpha>"
      and fresh: "{c} \<inter> compl_set \<pi> \<beta> = {}"
  shows "completion_ok \<pi> \<pi>' (fst (step (join_op dn attrs bufs) (Stl 2 c))) (Join \<alpha> \<beta>)"
proof -
  have a: "announced (fst (step (join_op dn attrs bufs) (Stl 2 c))) = newly_joint_dn 2 c dn"
    by (rule announced_join_op_Stl)
  have b: "newly_joint_dn 2 c dn =
           (compl_set \<pi>' \<alpha> \<inter> compl_set \<pi>' \<beta>) - (compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>)"
    unfolding newly_joint_dn_def other_def covered_def using dn\<alpha> grow same fresh by auto
  show ?thesis unfolding completion_ok_def a b by simp
qed
section \<open>Join's inputs avoid the time-points their own channel has settled\<close>

text \<open>A channel's remaining inputs never fall
  at a time-point that channel has settled, so the other channel's entries there are dead.\<close>

lemma join_input_uncovered:
  assumes vo: "valid_inputs dn attrs is" and "Val k j u \<in> set is"
  shows "\<not> covered (dn k) j"
  using valid_inputs_Val_uncovered[OF vo assms(2)] .

section \<open>What one incoming tuple emits\<close>

lemma join_op_Val1:
  "step (join_op dn attrs bufs) (Val 1 i v)
   = (map (oVal i) (join_with_buffer_rhs (attrs 1) v (attrs 2) (buf_at bufs 2 i)),
      join_op dn attrs (if covered (dn 2) i then bufs else buf_add 1 i v bufs))"
  by (simp add: Let_def other_def)

lemma join_op_Val2:
  "step (join_op dn attrs bufs) (Val 2 i v)
   = (map (oVal i) (join_with_buffer_lhs (attrs 1) (buf_at bufs 1 i) (attrs 2) v),
      join_op dn attrs (if covered (dn 1) i then bufs else buf_add 2 i v bufs))"
  by (simp add: Let_def other_def)text \<open>An incoming channel-1 tuple emits exactly its join with the channel-2 buffer.\<close>

lemma join_out_Val1:
  assumes "length v = length (attrs 1)" "distinct (attrs 1)" "distinct (attrs 2)"
      and "\<And>w j. (w, j) \<in> buf_set bufs 2 \<Longrightarrow> length w = length (attrs 2)"
  shows "{(u, j). oVal j u \<in> set (fst (step (join_op dn attrs bufs) (Val 1 i v)))}
       = JOIN attrs {(v, i)} (buf_set bufs 2)"
proof -
  have "{(u, j). oVal j u \<in> set (fst (step (join_op dn attrs bufs) (Val 1 i v)))}
      = {(u, i) |u w. (w, i) \<in> buf_set bufs 2 \<and> join_tuple (attrs 1) v (attrs 2) w = Some u}"
    by (auto simp: join_op_Val1 set_join_with_buffer_rhs buf_set_def)
  also have "\<dots> = JOIN attrs {(v, i)} (buf_set bufs 2)"
    using assms by (simp add: JOIN_single_L)
  finally show ?thesis .
qed

lemma join_out_Val2:
  assumes "length v = length (attrs 2)" "distinct (attrs 1)" "distinct (attrs 2)"
      and "\<And>w j. (w, j) \<in> buf_set bufs 1 \<Longrightarrow> length w = length (attrs 1)"
  shows "{(u, j). oVal j u \<in> set (fst (step (join_op dn attrs bufs) (Val 2 i v)))}
       = JOIN attrs (buf_set bufs 1) {(v, i)}"
proof -
  have "{(u, j). oVal j u \<in> set (fst (step (join_op dn attrs bufs) (Val 2 i v)))}
      = {(u, i) |u w. (w, i) \<in> buf_set bufs 1 \<and> join_tuple (attrs 1) w (attrs 2) v = Some u}"
    by (auto simp: join_op_Val2 set_join_with_buffer_lhs buf_set_def)
  also have "\<dots> = JOIN attrs (buf_set bufs 1) {(v, i)}"
    using assms by (simp add: JOIN_single_R)
  finally show ?thesis .
qed

section \<open>The batch verdict\<close>

text \<open>Over the whole merged stream the emitted tuples are the three cross joins that the batch
  newly determines: new-channel-1 with old-channel-2, old-channel-1 with new-channel-2, and
  new with new.  The old-with-old join was emitted before this batch and is not repeated.  The
  buffer-length invariant is maintained because every incoming tuple has the length its channel
  requires (\<^const>\<open>valid_inputs\<close>).\<close>

lemma join_op_verdict_steps:
  "valid_inputs dn attrs is \<Longrightarrow>
   distinct (attrs 1) \<Longrightarrow> distinct (attrs 2) \<Longrightarrow>
   (\<And>v i. (v, i) \<in> buf_set bufs 1 \<Longrightarrow> length v = length (attrs 1)) \<Longrightarrow>
   (\<And>v i. (v, i) \<in> buf_set bufs 2 \<Longrightarrow> length v = length (attrs 2)) \<Longrightarrow>
   steps (join_op dn attrs bufs) is = (out, M) \<Longrightarrow>
   (\<exists>dn' bufs'. M = join_op dn' attrs bufs'
      \<and> buf_set bufs' 1 \<subseteq> buf_set bufs 1 \<union> {(v, i). Val 1 i v \<in> set is}
      \<and> buf_set bufs' 2 \<subseteq> buf_set bufs 2 \<union> {(v, i). Val 2 i v \<in> set is}) \<and>
   {(v, i). oVal i v \<in> set out}
     = JOIN attrs {(v, i). Val 1 i v \<in> set is} (buf_set bufs 2)
       \<union> JOIN attrs (buf_set bufs 1) {(v, i). Val 2 i v \<in> set is}
       \<union> JOIN attrs {(v, i). Val 1 i v \<in> set is} {(v, i). Val 2 i v \<in> set is}"
proof (induct "is" arbitrary: dn bufs out M)
  case Nil
  thus ?case by (auto simp: buf_set_def)
next
  case (Cons a "is")
  obtain o1 M1 where s1: "step (join_op dn attrs bufs) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 is = (o2, M2)" by fastforce
  from Cons.prems(6) s1 s2 have outM: "out = o1 @ o2" "M = M2" by (simp_all add: steps_Cons)
  have d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)" using Cons.prems(2,3) .
  have lb1: "\<And>v i. (v, i) \<in> buf_set bufs 1 \<Longrightarrow> length v = length (attrs 1)" using Cons.prems(4) .
  have lb2: "\<And>v i. (v, i) \<in> buf_set bufs 2 \<Longrightarrow> length v = length (attrs 2)" using Cons.prems(5) .
  show ?case
  proof (cases a)
    case (Val k i v)
    have kv: "k = 1 \<or> k = 2" using exhaust_2' by blast
    from Cons.prems(1) Val have lvk: "length v = length (attrs k)"
      and vo: "valid_inputs dn attrs is" by simp_all
    show ?thesis
    proof (cases "k = 1")
      case True
      define B' where "B' = (if covered (dn 2) i then bufs else buf_add 1 i v bufs)"
      have o1: "o1 = map (oVal i) (join_with_buffer_rhs (attrs 1) v (attrs 2) (buf_at bufs 2 i))"
        and M1: "M1 = join_op dn attrs B'"
        using s1 Val True by (simp_all add: B'_def other_def)
      have lvk': "length v = length (attrs 1)" using lvk True by simp
      have o1set: "{(u, j). oVal j u \<in> set o1} = JOIN attrs {(v, i)} (buf_set bufs 2)"
        using o1 join_out_Val1[OF lvk' d1 d2 lb2] by (simp add: join_op_Val1)
      have b1s: "buf_set B' 1 \<subseteq> insert (v, i) (buf_set bufs 1)"
        by (auto simp: B'_def buf_set_add_same)
      have b2: "buf_set B' 2 = buf_set bufs 2"
        by (simp add: B'_def buf_set_add_other)
      text \<open>A tuple that is not filed would only ever pair with a channel-2 input at its own
        time-point, and channel 2 has already settled that time-point.\<close>
      have b1J: "JOIN attrs (buf_set B' 1) {(u, j). Val 2 j u \<in> set is}
               = JOIN attrs (insert (v, i) (buf_set bufs 1)) {(u, j). Val 2 j u \<in> set is}"
      proof (cases "covered (dn 2) i")
        case True
        have "JOIN attrs (insert (v, i) (buf_set bufs 1)) {(u, j). Val 2 j u \<in> set is}
            = JOIN attrs (buf_set bufs 1) {(u, j). Val 2 j u \<in> set is}"
          by (rule JOIN_insert_L_disj) (use join_input_uncovered[OF vo] True in fastforce)
        then show ?thesis using True unfolding B'_def by simp
      next
        case False then show ?thesis by (simp add: B'_def buf_set_add_same)
      qed
      have lb1': "\<And>v' i'. (v', i') \<in> buf_set B' 1 \<Longrightarrow> length v' = length (attrs 1)"
        using b1s lb1 lvk' by blast
      have lb2': "\<And>v' i'. (v', i') \<in> buf_set B' 2 \<Longrightarrow> length v' = length (attrs 2)"
        using b2 lb2 by auto
      from Cons.hyps[OF vo d1 d2 lb1' lb2' s2[unfolded M1]] obtain
          Mform: "\<exists>dn' bufs'. M2 = join_op dn' attrs bufs'
                    \<and> buf_set bufs' 1 \<subseteq> buf_set B' 1 \<union> {(v, i). Val 1 i v \<in> set is}
                    \<and> buf_set bufs' 2 \<subseteq> buf_set B' 2 \<union> {(v, i). Val 2 i v \<in> set is}"
        and val2: "{(u, j). oVal j u \<in> set o2}
                 = JOIN attrs {(u, j). Val 1 j u \<in> set is} (buf_set B' 2)
                   \<union> JOIN attrs (buf_set B' 1) {(u, j). Val 2 j u \<in> set is}
                   \<union> JOIN attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}" by auto
      have S1: "{(u, j). Val (1::2) j u \<in> set (a # is)} = insert (v, i) {(u, j). Val 1 j u \<in> set is}"
        using Val True by auto
      have S2: "{(u, j). Val (2::2) j u \<in> set (a # is)} = {(u, j). Val 2 j u \<in> set is}"
        using Val True by auto
      show ?thesis
      proof (intro conjI)
        show "\<exists>dn' bufs'. M = join_op dn' attrs bufs'
                \<and> buf_set bufs' 1 \<subseteq> buf_set bufs 1 \<union> {(v, i). Val 1 i v \<in> set (a # is)}
                \<and> buf_set bufs' 2 \<subseteq> buf_set bufs 2 \<union> {(v, i). Val 2 i v \<in> set (a # is)}"
          unfolding outM(2) S1 S2 using Mform b1s b2 by blast
        have "{(v, i). oVal i v \<in> set out}
            = {(u, j). oVal j u \<in> set o1} \<union> {(u, j). oVal j u \<in> set o2}"
          unfolding outM(1) by auto
        also have "\<dots> = JOIN attrs (insert (v, i) {(u, j). Val 1 j u \<in> set is}) (buf_set bufs 2)
                        \<union> JOIN attrs (buf_set bufs 1) {(u, j). Val 2 j u \<in> set is}
                        \<union> JOIN attrs (insert (v, i) {(u, j). Val 1 j u \<in> set is})
                              {(u, j). Val 2 j u \<in> set is}"
          unfolding o1set val2 b1J b2 by force
        finally show "{(v, i). oVal i v \<in> set out}
            = JOIN attrs {(v, i). Val (1::2) i v \<in> set (a # is)} (buf_set bufs 2)
              \<union> JOIN attrs (buf_set bufs 1) {(v, i). Val 2 i v \<in> set (a # is)}
              \<union> JOIN attrs {(v, i). Val (1::2) i v \<in> set (a # is)} {(v, i). Val 2 i v \<in> set (a # is)}"
          unfolding S1 S2 .
      qed
    next
      case False
      then have k2: "k = 2" using kv by simp
      define B' where "B' = (if covered (dn 1) i then bufs else buf_add 2 i v bufs)"
      have o1: "o1 = map (oVal i) (join_with_buffer_lhs (attrs 1) (buf_at bufs 1 i) (attrs 2) v)"
        and M1: "M1 = join_op dn attrs B'"
        using s1 Val k2 by (simp_all add: B'_def other_def)
      have lvk': "length v = length (attrs 2)" using lvk k2 by simp
      have o1set: "{(u, j). oVal j u \<in> set o1} = JOIN attrs (buf_set bufs 1) {(v, i)}"
        using o1 join_out_Val2[OF lvk' d1 d2 lb1] by (simp add: join_op_Val2)
      have b1: "buf_set B' 1 = buf_set bufs 1"
        by (simp add: B'_def buf_set_add_other)
      have b2s: "buf_set B' 2 \<subseteq> insert (v, i) (buf_set bufs 2)"
        by (auto simp: B'_def buf_set_add_same)
      have b2J: "JOIN attrs {(u, j). Val 1 j u \<in> set is} (buf_set B' 2)
               = JOIN attrs {(u, j). Val 1 j u \<in> set is} (insert (v, i) (buf_set bufs 2))"
      proof (cases "covered (dn 1) i")
        case True
        have "JOIN attrs {(u, j). Val 1 j u \<in> set is} (insert (v, i) (buf_set bufs 2))
            = JOIN attrs {(u, j). Val 1 j u \<in> set is} (buf_set bufs 2)"
          by (rule JOIN_insert_R_disj) (use join_input_uncovered[OF vo] True in fastforce)
        then show ?thesis using True unfolding B'_def by simp
      next
        case False then show ?thesis by (simp add: B'_def buf_set_add_same)
      qed
      have lb1': "\<And>v' i'. (v', i') \<in> buf_set B' 1 \<Longrightarrow> length v' = length (attrs 1)"
        using b1 lb1 by auto
      have lb2': "\<And>v' i'. (v', i') \<in> buf_set B' 2 \<Longrightarrow> length v' = length (attrs 2)"
        using b2s lb2 lvk' by blast
      from Cons.hyps[OF vo d1 d2 lb1' lb2' s2[unfolded M1]] obtain
          Mform: "\<exists>dn' bufs'. M2 = join_op dn' attrs bufs'
                    \<and> buf_set bufs' 1 \<subseteq> buf_set B' 1 \<union> {(v, i). Val 1 i v \<in> set is}
                    \<and> buf_set bufs' 2 \<subseteq> buf_set B' 2 \<union> {(v, i). Val 2 i v \<in> set is}"
        and val2: "{(u, j). oVal j u \<in> set o2}
                 = JOIN attrs {(u, j). Val 1 j u \<in> set is} (buf_set B' 2)
                   \<union> JOIN attrs (buf_set B' 1) {(u, j). Val 2 j u \<in> set is}
                   \<union> JOIN attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}" by auto
      have S1: "{(u, j). Val (1::2) j u \<in> set (a # is)} = {(u, j). Val 1 j u \<in> set is}"
        using Val k2 by auto
      have S2: "{(u, j). Val (2::2) j u \<in> set (a # is)} = insert (v, i) {(u, j). Val 2 j u \<in> set is}"
        using Val k2 by auto
      show ?thesis
      proof (intro conjI)
        show "\<exists>dn' bufs'. M = join_op dn' attrs bufs'
                \<and> buf_set bufs' 1 \<subseteq> buf_set bufs 1 \<union> {(v, i). Val 1 i v \<in> set (a # is)}
                \<and> buf_set bufs' 2 \<subseteq> buf_set bufs 2 \<union> {(v, i). Val 2 i v \<in> set (a # is)}"
          unfolding outM(2) S1 S2 using Mform b1 b2s by blast
        have "{(v, i). oVal i v \<in> set out}
            = {(u, j). oVal j u \<in> set o1} \<union> {(u, j). oVal j u \<in> set o2}"
          unfolding outM(1) by auto
        also have "\<dots> = JOIN attrs {(u, j). Val 1 j u \<in> set is} (buf_set bufs 2)
                        \<union> JOIN attrs (buf_set bufs 1) (insert (v, i) {(u, j). Val 2 j u \<in> set is})
                        \<union> JOIN attrs {(u, j). Val 1 j u \<in> set is} (insert (v, i) {(u, j). Val 2 j u \<in> set is})"
          unfolding o1set val2 b2J b1 by auto
        finally show "{(v, i). oVal i v \<in> set out}
            = JOIN attrs {(v, i). Val (1::2) i v \<in> set (a # is)} (buf_set bufs 2)
              \<union> JOIN attrs (buf_set bufs 1) {(v, i). Val 2 i v \<in> set (a # is)}
              \<union> JOIN attrs {(v, i). Val (1::2) i v \<in> set (a # is)} {(v, i). Val 2 i v \<in> set (a # is)}"
          unfolding S1 S2 .
      qed
    qed
  next
    case (TS i t)
    have o1: "o1 = []" and M1: "M1 = join_op dn attrs bufs" using s1 TS by simp_all
    from Cons.prems(1) TS have vo: "valid_inputs dn attrs is" by simp
    have S1: "{(u, j). Val (1::2) j u \<in> set (a # is)} = {(u, j). Val 1 j u \<in> set is}" using TS by auto
    have S2: "{(u, j). Val (2::2) j u \<in> set (a # is)} = {(u, j). Val 2 j u \<in> set is}" using TS by auto
    from Cons.hyps[OF vo d1 d2 lb1 lb2 s2[unfolded M1]] show ?thesis
      unfolding outM using o1 S1 S2 by simp
  next
    case (Stl k c)
    define dn' where "dn' = dn(k := tps_insert c (dn k))"
    define B' where "B' = buf_clear (other k) c bufs"
    have o1: "o1 = settle (newly_joint_dn k c dn)"
      and M1: "M1 = join_op dn' attrs B'"
      using s1 Stl by (simp_all add: dn'_def B'_def Let_def)
    from Cons.prems(1) Stl have vo: "valid_inputs dn' attrs is" by (simp add: dn'_def)
    have ck: "covered (dn' k) c" by (simp add: dn'_def covered_def)
    have sub: "\<And>k'. buf_set B' k' \<subseteq> buf_set bufs k'"
      unfolding B'_def buf_set_clear by auto
    have o1v: "{(u, j). oVal j u \<in> set o1} = {}" unfolding o1 by (rule no_oVal_settle_set)
    have S1: "{(u, j). Val (1::2) j u \<in> set (a # is)} = {(u, j). Val 1 j u \<in> set is}" using Stl by auto
    have S2: "{(u, j). Val (2::2) j u \<in> set (a # is)} = {(u, j). Val 2 j u \<in> set is}" using Stl by auto
    have lb1': "\<And>v i. (v, i) \<in> buf_set B' 1 \<Longrightarrow> length v = length (attrs 1)"
      using sub lb1 by blast
    have lb2': "\<And>v i. (v, i) \<in> buf_set B' 2 \<Longrightarrow> length v = length (attrs 2)"
      using sub lb2 by blast
    from Cons.hyps[OF vo d1 d2 lb1' lb2' s2[unfolded M1]] obtain
        Mform: "\<exists>dn' bufs'. M2 = join_op dn' attrs bufs'
                  \<and> buf_set bufs' 1 \<subseteq> buf_set B' 1 \<union> {(v, i). Val 1 i v \<in> set is}
                  \<and> buf_set bufs' 2 \<subseteq> buf_set B' 2 \<union> {(v, i). Val 2 i v \<in> set is}"
      and val2: "{(u, j). oVal j u \<in> set o2}
               = JOIN attrs {(u, j). Val 1 j u \<in> set is} (buf_set B' 2)
                 \<union> JOIN attrs (buf_set B' 1) {(u, j). Val 2 j u \<in> set is}
                 \<union> JOIN attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}" by force
    text \<open>The collected entries sit at \<open>c\<close>, which channel \<open>k\<close> has just settled, so no remaining
      channel-\<open>k\<close> input sits there: a JOIN against the collected buffer equals the JOIN against
      the full one, because a join pairs tuples at the SAME time-point.\<close>
    have nc: "\<not> covered (dn' k') j" if "Val k' j u \<in> set is" for k' j u
      using join_input_uncovered[OF vo that] .
    have gc1: "JOIN attrs {(u, j). Val 1 j u \<in> set is} (buf_set B' 2)
             = JOIN attrs {(u, j). Val 1 j u \<in> set is} (buf_set bufs 2)"
    proof (cases "k = 1")
      case True
      have "j \<notin> {c}" if "(u, j) \<in> {(u, j). Val (1::2) j u \<in> set is}" for u j
        using nc[of 1 j u] that ck True by auto
      then show ?thesis using True unfolding B'_def buf_set_clear
        by (auto simp: other_def JOIN_def) blast
    next
      case False
      then show ?thesis unfolding B'_def buf_set_clear using exhaust_2'[of k] by (simp add: other_def)
    qed
    have gc2: "JOIN attrs (buf_set B' 1) {(u, j). Val 2 j u \<in> set is}
             = JOIN attrs (buf_set bufs 1) {(u, j). Val 2 j u \<in> set is}"
    proof (cases "k = 2")
      case True
      have "j \<notin> {c}" if "(u, j) \<in> {(u, j). Val (2::2) j u \<in> set is}" for u j
        using nc[of 2 j u] that ck True by auto
      then show ?thesis using True unfolding B'_def buf_set_clear
        by (auto simp: other_def JOIN_def)
    next
      case False
      then show ?thesis unfolding B'_def buf_set_clear using exhaust_2'[of k] by (simp add: other_def)
    qed
    show ?thesis
    proof (intro conjI)
      show "\<exists>dn' bufs'. M = join_op dn' attrs bufs'
              \<and> buf_set bufs' 1 \<subseteq> buf_set bufs 1 \<union> {(v, i). Val 1 i v \<in> set (a # is)}
              \<and> buf_set bufs' 2 \<subseteq> buf_set bufs 2 \<union> {(v, i). Val 2 i v \<in> set (a # is)}"
        unfolding outM(2) S1 S2 using Mform sub by blast      have "{(v, i). oVal i v \<in> set out}
          = {(u, j). oVal j u \<in> set o1} \<union> {(u, j). oVal j u \<in> set o2}"
        unfolding outM(1) by auto
      also have "\<dots> = JOIN attrs {(u, j). Val 1 j u \<in> set is} (buf_set bufs 2)
                      \<union> JOIN attrs (buf_set bufs 1) {(u, j). Val 2 j u \<in> set is}
                      \<union> JOIN attrs {(u, j). Val 1 j u \<in> set is} {(u, j). Val 2 j u \<in> set is}"
        unfolding o1v val2 gc1 gc2 by simp
      finally show "{(v, i). oVal i v \<in> set out}
          = JOIN attrs {(v, i). Val (1::2) i v \<in> set (a # is)} (buf_set bufs 2)
            \<union> JOIN attrs (buf_set bufs 1) {(v, i). Val 2 i v \<in> set (a # is)}
            \<union> JOIN attrs {(v, i). Val (1::2) i v \<in> set (a # is)} {(v, i). Val 2 i v \<in> set (a # is)}"
        unfolding S1 S2 .
    qed
  qed
qed

section \<open>Spec-level verdict law\<close>

text \<open>The congruence step the two \<open>smt\<close> calls below were reconstructing: a
  \<^const>\<open>map_upds\<close> valuation restricted to a subformula's free variables IS that
  subformula's own witness, so \<open>ooomon_cong\<close> applies.  Stated once here
  rather than rebuilt at each site.\<close>

lemma ooomon_agree_transfer:
  "ooomon \<pi> v' i \<alpha> \<Longrightarrow> \<forall>x \<in> FV_tra \<alpha>. w ! x = v' ! x \<Longrightarrow> ooomon \<pi> w i \<alpha>"
  using ooomon_cong by blast

lemma upds_restrict_agree:
  assumes P:  "[fv_tra \<alpha> [\<mapsto>] map (nth v') (fv_tra \<alpha>)] = W |` set (fv_tra \<alpha>)"
  shows "\<forall>x \<in> FV_tra \<alpha>. W x = Some (v' ! x)"
proof
  fix x assume x: "x \<in> FV_tra \<alpha>"
  have "(W |` set (fv_tra \<alpha>)) x = ((Some \<circ> (nth v')) |` set (fv_tra \<alpha>)) x"
    using P unfolding map_upds_map_conv by simp
  then show "W x = Some (v' ! x)" using x by simp
qed

lemma oooverdicts_Join:
  "oooverdicts \<pi> (Join \<alpha> \<beta>) = JOIN (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
proof (rule set_eqI, rule iffI)
  fix p
  assume "p \<in> oooverdicts \<pi> (Join \<alpha> \<beta>)"
  then show "p \<in> JOIN (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
    unfolding oooverdicts_def JOIN_def
    by (auto 0 3 simp: map_upds_map_conv)
next
  fix p
  assume "p \<in> JOIN (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  then obtain u i va wb where
      p: "p = (u, i)"
    and len: "length u = length (fv_tra (Join \<alpha> \<beta>))"
    and va: "(va, i) \<in> oooverdicts \<pi> \<alpha>"
    and wb: "(wb, i) \<in> oooverdicts \<pi> \<beta>"
    and Pa: "[fv_tra \<alpha> [\<mapsto>] va] = [fv_tra (Join \<alpha> \<beta>) [\<mapsto>] u] |` set (fv_tra \<alpha>)"
    and Pb: "[fv_tra \<beta> [\<mapsto>] wb] = [fv_tra (Join \<alpha> \<beta>) [\<mapsto>] u] |` set (fv_tra \<beta>)"
    unfolding JOIN_def by auto
  from va obtain va' where va_eq: "va = map (nth va') (fv_tra \<alpha>)"
    and mona': "ooomon \<pi> va' i \<alpha>"
    unfolding mem_oooverdicts by blast
  from wb obtain wb' where wb_eq: "wb = map (nth wb') (fv_tra \<beta>)"
    and monb': "ooomon \<pi> wb' i \<beta>"
    unfolding mem_oooverdicts by blast
  let ?v = "[fv_tra (Join \<alpha> \<beta>) [\<mapsto>] u]"
  define v where "v = lval ?v (fv_tra (Join \<alpha> \<beta>))"
  have u_eq: "map (nth v) (fv_tra (Join \<alpha> \<beta>)) = u"
    using len by (simp add: v_def map_upds_map_same)
  have mona: "ooomon \<pi> v i \<alpha>"
    using upds_restrict_agree[OF Pa[unfolded va_eq]]
    by (intro ooomon_agree_transfer[OF mona']) (auto simp: v_def)
  have monb: "ooomon \<pi> v i \<beta>"
    using upds_restrict_agree[OF Pb[unfolded wb_eq]]
    by (intro ooomon_agree_transfer[OF monb']) (auto simp: v_def)
  show "p \<in> oooverdicts \<pi> (Join \<alpha> \<beta>)"
    unfolding p mem_oooverdicts using u_eq mona monb by auto
qed

section \<open>Completion over a whole batch: the announcements telescope\<close>

text \<open>Identical in shape to Union's: the \<^const>\<open>Stl\<close> handler is the same in every binary
  operator, because \<^const>\<open>compl_set\<close> is the intersection at Union, Join and AntiJoin alike.
  Only the verdict side distinguishes them.\<close>

lemma join_op_announced_steps:
  "steps (join_op dn attrs bufs) is = (out, M) \<Longrightarrow>
   announced out \<union> (set_of (dn 1) \<inter> set_of (dn 2))
     = set_of (final_dn dn is 1) \<inter> set_of (final_dn dn is 2)"
proof (induct "is" arbitrary: dn bufs out M)
  case Nil thus ?case by simp
next
  case (Cons a "is")
  obtain o1 M1 where s1: "step (join_op dn attrs bufs) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 is = (o2, M2)" by fastforce
  from Cons.prems s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  show ?case
  proof (cases a)
    case (Val k i v)
    have o1: "announced o1 = {}" using s1 Val by (auto simp: Let_def split: if_splits)
    have M1: "M1 = join_op dn attrs (if covered (dn (other k)) i then bufs else buf_add k i v bufs)"
      using s1 Val by (simp add: Let_def)
    from Cons.hyps[OF s2[unfolded M1]] show ?thesis unfolding outM using o1 Val by simp  next
    case (TS i t)
    have o1: "announced o1 = {}" and M1: "M1 = join_op dn attrs bufs" using s1 TS by simp_all
    from Cons.hyps[OF s2[unfolded M1]] show ?thesis unfolding outM using o1 TS by simp
  next
    case (Stl k c)
    define dn' where "dn' = dn(k := tps_insert c (dn k))"
    have o1e: "o1 = settle (newly_joint_dn k c dn)"
      using s1 Stl by (simp add: Let_def)
    have o1: "announced o1 = newly_joint_dn k c dn"
      unfolding o1e by (rule announced_settle[OF newly_joint_dn_finite])
    have M1: "M1 = join_op dn' attrs (buf_clear (other k) c bufs)"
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

text \<open>A joined tuple has the width of the union of both attribute lists, and it is reported at the
  common time-point of the two tuples that produced it, which neither channel has completed.  So
  again both halves of output legality are inherited from \<^const>\<open>valid_inputs\<close>.\<close>

lemma join_op_legal_steps:
  "valid_inputs dn attrs is \<Longrightarrow>
   distinct (attrs 1) \<Longrightarrow> distinct (attrs 2) \<Longrightarrow>
   (\<And>v i. (v, i) \<in> buf_set bufs 1 \<Longrightarrow> length v = length (attrs 1)) \<Longrightarrow>
   (\<And>v i. (v, i) \<in> buf_set bufs 2 \<Longrightarrow> length v = length (attrs 2)) \<Longrightarrow>
   steps (join_op dn attrs bufs) is = (out, M) \<Longrightarrow>
   valid_outputs (set_of (dn 1) \<inter> set_of (dn 2))
     (length (sane_union (attrs 1) (attrs 2))) out"
proof (induct "is" arbitrary: dn bufs out M)
  case Nil thus ?case by simp
next
  case (Cons a "is")
  obtain o1 M1 where s1: "step (join_op dn attrs bufs) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 is = (o2, M2)" by fastforce
  from Cons.prems(6) s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  have d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)" using Cons.prems(2,3) .
  have lb1: "\<And>v i. (v, i) \<in> buf_set bufs 1 \<Longrightarrow> length v = length (attrs 1)" using Cons.prems(4) .
  have lb2: "\<And>v i. (v, i) \<in> buf_set bufs 2 \<Longrightarrow> length v = length (attrs 2)" using Cons.prems(5) .
  show ?case
  proof (cases a)
    case (Val k i v)
    from Cons.prems(1) Val have nc: "\<not> covered (dn k) i"
      and lv: "length v = length (attrs k)" and vo: "valid_inputs dn attrs is" by simp_all
    define B' where "B' = (if covered (dn (other k)) i then bufs else buf_add k i v bufs)"
    have M1: "M1 = join_op dn attrs B'" using s1 Val by (simp add: Let_def B'_def)
    text \<open>Every joined tuple has the joint width, and carries the time-point the input carried.\<close>
    text \<open>The emitted set is one of the two singleton JOINs already characterised, and
      \<^const>\<open>JOIN\<close> pins both the width and the time-point of every element it contains.\<close>
    have o1J: "{(u, j). oVal j u \<in> set o1}
             = (if k = 1 then JOIN attrs {(v, i)} (buf_set bufs 2)
                         else JOIN attrs (buf_set bufs 1) {(v, i)})"
    proof (cases "k = 1")
      case True
      have lv1: "length v = length (attrs 1)" using lv True by simp
      have "o1 = fst (step (join_op dn attrs bufs) (Val 1 i v))" using s1 Val True by simp
      thus ?thesis using join_out_Val1[OF lv1 d1 d2 lb2] True by simp
    next
      case False
      hence k2: "k = 2" using exhaust_2'[of k] by simp
      have lv2: "length v = length (attrs 2)" using lv k2 by simp
      have "o1 = fst (step (join_op dn attrs bufs) (Val 2 i v))" using s1 Val k2 by simp
      thus ?thesis using join_out_Val2[OF lv2 d1 d2 lb1] False by simp
    qed
    have o1w: "\<And>u j. oVal j u \<in> set o1 \<Longrightarrow>
                 j = i \<and> length u = length (sane_union (attrs 1) (attrs 2))"
    proof -
      fix u j assume "oVal j u \<in> set o1"
      hence "(u, j) \<in> (if k = 1 then JOIN attrs {(v, i)} (buf_set bufs 2)
                                 else JOIN attrs (buf_set bufs 1) {(v, i)})"
        unfolding o1J[symmetric] by simp
      thus "j = i \<and> length u = length (sane_union (attrs 1) (attrs 2))"
        by (auto simp: JOIN_def split: if_splits)
    qed
    have fresh: "i \<notin> set_of (dn 1) \<inter> set_of (dn 2)"
      using nc exhaust_2'[of k] unfolding covered_def by auto
    have blen1: "\<And>v' i'. (v', i') \<in> buf_set B' 1 \<Longrightarrow> length v' = length (attrs 1)"
      using lb1 lv exhaust_2'[of k] unfolding B'_def
      by (cases "k = 1") (auto simp: buf_set_add_same buf_set_add_other split: if_splits)
    have blen2: "\<And>v' i'. (v', i') \<in> buf_set B' 2 \<Longrightarrow> length v' = length (attrs 2)"
      using lb2 lv exhaust_2'[of k] unfolding B'_def
      by (cases "k = 2") (auto simp: buf_set_add_same buf_set_add_other split: if_splits)
    from Cons.hyps[OF vo d1 d2 blen1 blen2 s2[unfolded M1]]
    have ih: "valid_outputs (set_of (dn 1) \<inter> set_of (dn 2))
                (length (sane_union (attrs 1) (attrs 2))) o2" .
    text \<open>A block of verdict tokens, all at one fresh time-point and all of the joint width, is
      legal in front of the legal tail.\<close>
    have nocmp: "\<And>c. oStl c \<notin> set o1"
      using s1 Val by (auto simp: Let_def)
    have "valid_outputs (set_of (dn 1) \<inter> set_of (dn 2))
            (length (sane_union (attrs 1) (attrs 2))) (o1 @ o2)"
      by (rule valid_outputs_Val_block[OF ih _ nocmp]) (use o1w fresh in blast)
    thus ?thesis unfolding outM .
  next
    case (TS i t)
    have o1: "o1 = []" and M1: "M1 = join_op dn attrs bufs" using s1 TS by simp_all
    from Cons.prems(1) TS have vo: "valid_inputs dn attrs is" by simp
    from Cons.hyps[OF vo d1 d2 lb1 lb2 s2[unfolded M1]] show ?thesis unfolding outM by (simp add: o1)
  next
    case (Stl k c)
    define dn' where "dn' = dn(k := tps_insert c (dn k))"
    from Cons.prems(1) Stl have dj: "{c} \<inter> set_of (dn k) = {}"
      and vo: "valid_inputs dn' attrs is" by (simp_all add: dn'_def)
    have o1: "o1 = settle (newly_joint_dn k c dn)"
      and M1: "M1 = join_op dn' attrs (buf_clear (other k) c bufs)"
      using s1 Stl by (simp_all add: dn'_def Let_def)
    have blen1: "\<And>v' i'. (v', i') \<in> buf_set (buf_clear (other k) c bufs) 1
                    \<Longrightarrow> length v' = length (attrs 1)" using lb1 by (auto simp: buf_set_clear split: if_splits)
    have blen2: "\<And>v' i'. (v', i') \<in> buf_set (buf_clear (other k) c bufs) 2
                    \<Longrightarrow> length v' = length (attrs 2)" using lb2 by (auto simp: buf_set_clear split: if_splits)
    from Cons.hyps[OF vo d1 d2 blen1 blen2 s2[unfolded M1]]
    have ih: "valid_outputs (set_of (dn' 1) \<inter> set_of (dn' 2))
                (length (sane_union (attrs 1) (attrs 2))) o2" .
    have jfresh: "newly_joint_dn k c dn \<inter> (set_of (dn 1) \<inter> set_of (dn 2)) = {}"
      using dj exhaust_2'[of k] unfolding newly_joint_dn_def other_def covered_def by auto
    have jgrow: "set_of (dn' 1) \<inter> set_of (dn' 2)
               = (set_of (dn 1) \<inter> set_of (dn 2)) \<union> newly_joint_dn k c dn"
      unfolding dn'_def using newly_joint_dn_step by blast
    have "valid_outputs (set_of (dn 1) \<inter> set_of (dn 2))
            (length (sane_union (attrs 1) (attrs 2))) (o1 @ o2)"
      unfolding o1 using settle_legal[OF newly_joint_dn_finite jfresh
        ih[unfolded jgrow]] by simp
    thus ?thesis unfolding outM .
  qed
qed

section \<open>The invariant a Join carries, and the assembly\<close>

text \<open>Join needs no dedup history: a joined pair is emitted once, when the second of its two
  tuples arrives.  What its invariant must say instead is that each buffer holds exactly that
  channel's verdicts so far at the time-points the OTHER channel has not settled, since the batch
  lemma's three cross joins are stated against the buffers.\<close>

text \<open>Well-formedness in the prefix development's shape (\<open>wf_join\<close>).  Each buffer is cut at the
  other channel's settled set, which is exactly what the operator collects.  Without the cut the
  predicate would be unsatisfiable after any completion, because the operator has dropped entries
  the specification still contains.\<close>

definition wf_join ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> tra \<Rightarrow>
   (2 \<Rightarrow> tpset) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> event_data bufs \<Rightarrow> bool" where
  "wf_join \<pi> \<alpha> \<beta> dn attrs bufs \<longleftrightarrow>
     set_of (dn 1) = compl_set \<pi> \<alpha> \<and> set_of (dn 2) = compl_set \<pi> \<beta> \<and>
     attrs 1 = fv_tra \<alpha> \<and> attrs 2 = fv_tra \<beta> \<and>
     buf_set bufs 1 = {(v, i) \<in> oooverdicts \<pi> \<alpha>. i \<notin> compl_set \<pi> \<beta>} \<and>
     buf_set bufs 2 = {(v, i) \<in> oooverdicts \<pi> \<beta>. i \<notin> compl_set \<pi> \<alpha>}"

theorem join_op_step_ok:
  assumes wf: "wf_join \<pi> \<alpha> \<beta> dn attrs bufs"
      and steps: "steps (join_op dn attrs bufs) is = (out, M)"
      and legal: "valid_inputs dn attrs is"
      and merge1: "{(v, i). Val (1::2) i v \<in> set is} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
      and merge2: "{(v, i). Val (2::2) i v \<in> set is} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and fin1: "set_of (final_dn dn is 1) = compl_set \<pi>' \<alpha>"
      and fin2: "set_of (final_dn dn is 2) = compl_set \<pi>' \<beta>"
      and mono1: "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>"
      and mono2: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>"
      and fvJ: "length (fv_tra (Join \<alpha> \<beta>)) = length (sane_union (attrs 1) (attrs 2))"
  shows "step_ok \<pi> \<pi>' out (Join \<alpha> \<beta>)"
proof -
  from wf have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    and attrs1: "attrs 1 = fv_tra \<alpha>" and attrs2: "attrs 2 = fv_tra \<beta>"
    and b1: "buf_set bufs 1 = {(v, i) \<in> oooverdicts \<pi> \<alpha>. i \<notin> compl_set \<pi> \<beta>}"
    and b2: "buf_set bufs 2 = {(v, i) \<in> oooverdicts \<pi> \<beta>. i \<notin> compl_set \<pi> \<alpha>}"
    unfolding wf_join_def by auto
  have d1': "distinct (attrs 1)" using attrs1 by simp
  have d2': "distinct (attrs 2)" using attrs2 by simp
  text \<open>With the buffers cut at the other channel's settled set their description is a
    CONJUNCTION, so the width fact has to extract the membership component explicitly first.\<close>
  have lb1: "length v = length (attrs 1)" if "(v, i) \<in> buf_set bufs 1" for v i
  proof -
    from that b1 have "(v, i) \<in> oooverdicts \<pi> \<alpha>" by simp
    thus ?thesis using attrs1 oooverdicts_length by simp
  qed
  have lb2: "length v = length (attrs 2)" if "(v, i) \<in> buf_set bufs 2" for v i
  proof -
    from that b2 have "(v, i) \<in> oooverdicts \<pi> \<beta>" by simp
    thus ?thesis using attrs2 oooverdicts_length by simp
  qed
  have raw: "{(v, i). oVal i v \<in> set out}
           = JOIN attrs {(v, i). Val 1 i v \<in> set is} (buf_set bufs 2)
             \<union> JOIN attrs (buf_set bufs 1) {(v, i). Val 2 i v \<in> set is}
             \<union> JOIN attrs {(v, i). Val 1 i v \<in> set is} {(v, i). Val 2 i v \<in> set is}"
    using join_op_verdict_steps[OF legal d1' d2'] lb1 lb2 steps by blast
  text \<open>Each incoming tuple sits at a time-point its own channel has not settled, so the dropped
    part of the OTHER channel's buffer cannot pair with anything in this batch: the cut is
    invisible to the verdict equation.  The two rewrites are SEQUENCED rather than given as one
    rewrite set, because folding the merged-stream description first would destroy the term the
    cut lemma has to match.\<close>
  have raw': "{(v, i). oVal i v \<in> set out}
            = JOIN attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) (buf_set bufs 2)
              \<union> JOIN attrs (buf_set bufs 1) (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)
              \<union> JOIN attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>)
                    (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)"
    using raw unfolding merge1 merge2 .
  have new1: "j \<notin> compl_set \<pi> \<alpha>" if "(u, j) \<in> oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>" for u j
  proof -
    from that merge1 have "Val (1::2) j u \<in> set is" by auto
    thus ?thesis using join_input_uncovered[OF legal] d1 unfolding covered_def by blast
  qed
  have new2: "j \<notin> compl_set \<pi> \<beta>" if "(u, j) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>" for u j
  proof -
    from that merge2 have "Val (2::2) j u \<in> set is" by auto
    thus ?thesis using join_input_uncovered[OF legal] d2 unfolding covered_def by blast
  qed
  have cut2: "JOIN attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) (buf_set bufs 2)
            = JOIN attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
    unfolding b2 by (rule JOIN_restrict_R) (use new1 in blast)
  have cut1: "JOIN attrs (buf_set bufs 1) (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)
            = JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)"
    unfolding b1 by (rule JOIN_restrict_L) (use new2 in blast)  have out_val: "{(v, i). oVal i v \<in> set out}
               = JOIN attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
                 \<union> JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)
                 \<union> JOIN attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>)
                       (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)"
    using raw' unfolding cut1 cut2 .
  have jlegal: "valid_outputs (set_of (dn 1) \<inter> set_of (dn 2))
                  (length (sane_union (attrs 1) (attrs 2))) out"
    using join_op_legal_steps[OF legal d1' d2'] lb1 lb2 steps by blast
  show ?thesis unfolding step_ok_def
  proof (intro conjI)
    text \<open>The three cross joins are exactly the delta.  JOIN distributes over unions in each
      argument, so the FOUR products of \<open>(old \<union> new)\<close> against \<open>(old \<union> new)\<close> are the
      three emitted here plus old-with-old, which was emitted before this batch.\<close>
    text \<open>The three cross joins are exactly the delta.  This is NOT pure set algebra: a joined
      tuple can in principle be re-derived from a different pair, so the step needs
      \<open>JOIN_DiffL\<close> / \<open>JOIN_DiffR\<close>, which say the join distributes over set difference
      once the tuples have the declared widths and the attribute lists are distinct.  Those are
      the injectivity facts the prefix development already established, and they are what stops
      the operator re-emitting an old verdict.\<close>
    show "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi>' (Join \<alpha> \<beta>) - oooverdicts \<pi> (Join \<alpha> \<beta>)"
    proof -
      have attrsE: "(\<lambda>k. if k = (1::2) then fv_tra \<alpha> else fv_tra \<beta>) = attrs"
      proof (rule ext)
        fix k :: 2
        show "(if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) = attrs k"
          using attrs1 attrs2 exhaust_2'[of k] by auto
      qed
      have sp: "oooverdicts \<pi>' (Join \<alpha> \<beta>) = JOIN attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
        using oooverdicts_Join[of \<pi>' \<alpha> \<beta>] unfolding attrsE .
      have sp': "oooverdicts \<pi> (Join \<alpha> \<beta>) = JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        using oooverdicts_Join[of \<pi> \<alpha> \<beta>] unfolding attrsE .
      have wA: "\<forall>(v, i) \<in> oooverdicts \<pi>' \<alpha>. length v = length (attrs 1)"
        using attrs1 oooverdicts_length by auto
      have wA': "\<forall>(v, i) \<in> oooverdicts \<pi> \<alpha>. length v = length (attrs 1)"
        using attrs1 oooverdicts_length by auto
      have wB: "\<forall>(v, i) \<in> oooverdicts \<pi>' \<beta>. length v = length (attrs 2)"
        using attrs2 oooverdicts_length by auto
      have wB': "\<forall>(v, i) \<in> oooverdicts \<pi> \<beta>. length v = length (attrs 2)"
        using attrs2 oooverdicts_length by auto
      have dA: "distinct (attrs 1)" using attrs1 by simp
      have dB: "distinct (attrs 2)" using attrs2 by simp
      text \<open>Distribute the difference through each argument in turn.  The instantiations are
        pinned explicitly: with three set-valued parameters the resolution is otherwise ambiguous.\<close>
      have e1: "JOIN attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
              = JOIN attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi> \<beta>)
                - JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        by (rule JOIN_DiffL[where attrs = attrs and A = "oooverdicts \<pi>' \<alpha>"
              and B = "oooverdicts \<pi> \<alpha>" and C = "oooverdicts \<pi> \<beta>", OF wA wA' dA])
      have e2: "JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)
              = JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi>' \<beta>)
                - JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        by (rule JOIN_DiffR[where attrs = attrs and A = "oooverdicts \<pi>' \<beta>"
              and B = "oooverdicts \<pi> \<beta>" and C = "oooverdicts \<pi> \<alpha>", OF wB wB' dB])
      have e3a: "JOIN attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>)
                     (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)
               = JOIN attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) (oooverdicts \<pi>' \<beta>)
                 - JOIN attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        by (rule JOIN_DiffR[where attrs = attrs and A = "oooverdicts \<pi>' \<beta>"
              and B = "oooverdicts \<pi> \<beta>"
              and C = "oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>", OF wB wB' dB])
      have e3b: "JOIN attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>) (oooverdicts \<pi>' \<beta>)
               = JOIN attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                 - JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi>' \<beta>)"
        by (rule JOIN_DiffL[where attrs = attrs and A = "oooverdicts \<pi>' \<alpha>"
              and B = "oooverdicts \<pi> \<alpha>" and C = "oooverdicts \<pi>' \<beta>", OF wA wA' dA])
      have e3: "JOIN attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>)
                    (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)
              = (JOIN attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                 - JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi>' \<beta>))
                - (JOIN attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi> \<beta>)
                   - JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
        unfolding e3a e3b e1 ..
      have monoJ1: "JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
                  \<subseteq> JOIN attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi> \<beta>)"
        using mono1 by (auto simp: JOIN_def)
      have monoJ2: "JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
                  \<subseteq> JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi>' \<beta>)"
        using mono2 by (auto simp: JOIN_def)
      have monoJ3: "JOIN attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi> \<beta>)
                  \<subseteq> JOIN attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
        using mono2 by (auto simp: JOIN_def)
      have monoJ4: "JOIN attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi>' \<beta>)
                  \<subseteq> JOIN attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
        using mono1 by (auto simp: JOIN_def)
      show ?thesis unfolding out_val sp sp' e1 e2 e3
        using monoJ1 monoJ2 monoJ3 monoJ4 by blast
    qed
    show "announced out = compl_set \<pi>' (Join \<alpha> \<beta>) - compl_set \<pi> (Join \<alpha> \<beta>)"
    proof -
      have tele: "announced out \<union> (set_of (dn 1) \<inter> set_of (dn 2))
                = set_of (final_dn dn is 1) \<inter> set_of (final_dn dn is 2)"
        by (rule join_op_announced_steps[OF steps])
      have disj: "announced out \<inter> (set_of (dn 1) \<inter> set_of (dn 2)) = {}"
        using announced_fresh[OF jlegal] by blast
      from tele disj show ?thesis unfolding d1 d2 fin1 fin2 by auto
    qed
    show "valid_outputs (compl_set \<pi> (Join \<alpha> \<beta>)) (length (fv_tra (Join \<alpha> \<beta>))) out"
      using jlegal unfolding d1 d2 fvJ by simp
  qed
qed

section \<open>The state a batch leaves behind\<close>

text \<open>Join's analogue of \<open>union_op_state_steps\<close>, tracking BOTH buffers.  Each final buffer is the
  old one plus that channel's batch, minus the time-points the OTHER channel has settled by the
  end of the batch.  A tuple that was never filed, or was dropped, sits at such a time-point, and
  a filed tuple at a time-point the other channel settles later is dropped exactly then.  The
  incoming buffers must already be cut.\<close>

lemma join_op_state_steps:
  "valid_inputs dn attrs is \<Longrightarrow>
   buf_set bufs 1 \<subseteq> {(v, i). \<not> covered (dn 2) i} \<Longrightarrow>
   buf_set bufs 2 \<subseteq> {(v, i). \<not> covered (dn 1) i} \<Longrightarrow>
   steps (join_op dn attrs bufs) is = (out, M) \<Longrightarrow>
   (\<exists>bufs'. M = join_op (final_dn dn is) attrs bufs' \<and>
      buf_set bufs' 1 = {(v, i) \<in> buf_set bufs 1 \<union> {(v, i). Val 1 i v \<in> set is}.
                           \<not> covered (final_dn dn is 2) i} \<and>
      buf_set bufs' 2 = {(v, i) \<in> buf_set bufs 2 \<union> {(v, i). Val 2 i v \<in> set is}.
                           \<not> covered (final_dn dn is 1) i})"
proof (induct "is" arbitrary: dn bufs out M)
  case Nil
  have Meq: "M = join_op dn attrs bufs" using Nil.prems(4) by simp
  show ?case using Nil.prems(2,3) unfolding Meq by auto
next
  case (Cons a "is")
  obtain o1 M1 where s1: "step (join_op dn attrs bufs) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 is = (o2, M2)" by fastforce
  from Cons.prems(4) s1 s2 have Meq: "M = M2" by (simp add: steps_Cons)
  show ?case
  proof (cases a)
    case (Val k i v)
    from Cons.prems(1) Val have nc: "\<not> covered (dn k) i" and vo: "valid_inputs dn attrs is"
      by simp_all
    have kv: "k = 1 \<or> k = 2" using exhaust_2' by blast
    define B' where "B' = (if covered (dn (other k)) i then bufs else buf_add k i v bufs)"
    have M1eq: "M1 = join_op dn attrs B'" using s1 Val by (simp add: Let_def B'_def)
    have bk: "buf_set B' k' = (if k' = k \<and> \<not> covered (dn (other k)) i
                               then insert (v, i) (buf_set bufs k') else buf_set bufs k')" for k'
      unfolding B'_def by (auto simp: buf_set_add_same buf_set_add_other)
    have c1: "buf_set B' 1 \<subseteq> {(v, i). \<not> covered (dn 2) i}"
      using Cons.prems(2) kv unfolding bk by (auto simp: other_def)
    have c2: "buf_set B' 2 \<subseteq> {(v, i). \<not> covered (dn 1) i}"
      using Cons.prems(3) kv unfolding bk by (auto simp: other_def)
    from Cons.hyps[OF vo c1 c2 s2[unfolded M1eq]]
    obtain bufs' where ih: "M2 = join_op (final_dn dn is) attrs bufs'"
      and ih1: "buf_set bufs' 1 = {(u, j) \<in> buf_set B' 1 \<union> {(u, j). Val 1 j u \<in> set is}.
                                    \<not> covered (final_dn dn is 2) j}"
      and ih2: "buf_set bufs' 2 = {(u, j) \<in> buf_set B' 2 \<union> {(u, j). Val 2 j u \<in> set is}.
                                    \<not> covered (final_dn dn is 1) j}"
      by blast
    have fin: "final_dn dn (a # is) = final_dn dn is" using Val by simp
    have skip1: "covered (final_dn dn is 2) i" if "k = 1" "covered (dn 2) i"
      using covered_final_dn that by blast
    have skip2: "covered (final_dn dn is 1) i" if "k = 2" "covered (dn 1) i"
      using covered_final_dn that by blast
    show ?thesis
    proof (intro exI conjI)
      show "M = join_op (final_dn dn (a # is)) attrs bufs'" unfolding Meq ih fin ..
      show "buf_set bufs' 1 = {(u, j) \<in> buf_set bufs 1 \<union> {(u, j). Val 1 j u \<in> set (a # is)}.
                                 \<not> covered (final_dn dn (a # is) 2) j}"
        unfolding ih1 bk fin using Val kv skip1 by (auto simp: other_def)
      show "buf_set bufs' 2 = {(u, j) \<in> buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set (a # is)}.
                                 \<not> covered (final_dn dn (a # is) 1) j}"
        unfolding ih2 bk fin using Val kv skip2 by (auto simp: other_def)
    qed
  next
    case (TS i t)
    have M1eq: "M1 = join_op dn attrs bufs" using s1 TS by simp
    from Cons.prems(1) TS have vo: "valid_inputs dn attrs is" by simp
    from Cons.hyps[OF vo Cons.prems(2) Cons.prems(3) s2[unfolded M1eq]]
    obtain bufs' where ih: "M2 = join_op (final_dn dn is) attrs bufs'"
      and ih1: "buf_set bufs' 1 = {(u, j) \<in> buf_set bufs 1 \<union> {(u, j). Val 1 j u \<in> set is}.
                                    \<not> covered (final_dn dn is 2) j}"
      and ih2: "buf_set bufs' 2 = {(u, j) \<in> buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set is}.
                                    \<not> covered (final_dn dn is 1) j}"
      by blast
    show ?thesis
      using ih ih1 ih2 TS unfolding Meq by (intro exI[of _ bufs'] conjI) simp_all
  next
    case (Stl k c)
    define dn1 where "dn1 = dn(k := tps_insert c (dn k))"
    have kv: "k = 1 \<or> k = 2" using exhaust_2' by blast
    have M1eq: "M1 = join_op dn1 attrs (buf_clear (other k) c bufs)"
      using s1 Stl by (simp add: dn1_def Let_def)
    from Cons.prems(1) Stl have vo: "valid_inputs dn1 attrs is" by (simp add: dn1_def)
    have cov1: "covered (dn1 k') j \<longleftrightarrow> covered (dn k') j \<or> (k' = k \<and> j = c)" for k' j
      unfolding dn1_def covered_def by auto
    have c1: "buf_set (buf_clear (other k) c bufs) 1 \<subseteq> {(v, i). \<not> covered (dn1 2) i}"
      using Cons.prems(2) kv unfolding buf_set_clear cov1 by (auto simp: other_def)
    have c2: "buf_set (buf_clear (other k) c bufs) 2 \<subseteq> {(v, i). \<not> covered (dn1 1) i}"
      using Cons.prems(3) kv unfolding buf_set_clear cov1 by (auto simp: other_def)
    from Cons.hyps[OF vo c1 c2 s2[unfolded M1eq]]
    obtain bufs' where ih: "M2 = join_op (final_dn dn1 is) attrs bufs'"
      and ih1: "buf_set bufs' 1 = {(u, j) \<in> buf_set (buf_clear (other k) c bufs) 1
                                      \<union> {(u, j). Val 1 j u \<in> set is}.
                                    \<not> covered (final_dn dn1 is 2) j}"
      and ih2: "buf_set bufs' 2 = {(u, j) \<in> buf_set (buf_clear (other k) c bufs) 2
                                      \<union> {(u, j). Val 2 j u \<in> set is}.
                                    \<not> covered (final_dn dn1 is 1) j}"
      by blast
    have fin: "final_dn dn (a # is) = final_dn dn1 is" unfolding dn1_def using Stl by simp
    have cc: "covered (final_dn dn1 is k) c"
      using covered_final_dn[of dn1 k c "is"] cov1 by blast
    show ?thesis
    proof (intro exI conjI)
      show "M = join_op (final_dn dn (a # is)) attrs bufs'" unfolding Meq ih fin ..
      show "buf_set bufs' 1 = {(u, j) \<in> buf_set bufs 1 \<union> {(u, j). Val 1 j u \<in> set (a # is)}.
                                 \<not> covered (final_dn dn (a # is) 2) j}"
        unfolding ih1 fin buf_set_clear using Stl kv cc by (auto simp: other_def)
      show "buf_set bufs' 2 = {(u, j) \<in> buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set (a # is)}.
                                 \<not> covered (final_dn dn (a # is) 1) j}"
        unfolding ih2 fin buf_set_clear using Stl kv cc by (auto simp: other_def)
    qed
  qed
qed
end
