theory Correctness
  imports Coherence
begin

section \<open>Soundness and completeness\<close>

text \<open>Under a coherent family every verdict of the semantics holds in every completion, and every
  verdict that holds at a settled pair is reported.  The two legs are proved together, since
  the soundness of @{const AntiJoin} and of the negated windows rests on the completeness of
  the negated argument, and their completeness on its soundness.\<close>

theorem ooomon_rt_sound_complete:
  assumes emb: "rembed \<pi> \<sigma>" and coh: "coherent_rt \<pi> S"
  shows "(\<forall>v i. ooomon_rt S \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         (\<forall>v i. (v, i) \<in> S \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow> ooomon_rt S \<pi> v i \<alpha>)"
proof (induct \<alpha>)
  case (Pred r ts)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (Pred r ts)"
    have "(r, map (Formula.eval_trm v) ts) \<in> \<Gamma> \<sigma> i" using mon emb by (auto dest: r\<Gamma>_rembed)
    thus "ooosat \<sigma> v i (Pred r ts)" unfolding ooosat_def by simp
  next
    fix v i assume s: "(v, i) \<in> S (Pred r ts)" and sat: "ooosat \<sigma> v i (Pred r ts)"
    have g: "(r, map (Formula.eval_trm v) ts) \<in> \<Gamma> \<sigma> i"
      using sat unfolding ooosat_def by simp
    have "((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
          (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i" using coh s by (rule coh_Pred)
    thus "ooomon_rt S \<pi> v i (Pred r ts)"
    proof
      assume st: "((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi>"
      show ?thesis using rsettled_rembed[OF st g emb] by simp
    next
      assume "(r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i"
      thus ?thesis by simp
    qed
  qed
next
  case (ExtendEq a x t)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (ExtendEq a x t)"
    show "ooosat \<sigma> v i (ExtendEq a x t)"
      using ExtendEq mon by (auto simp: ooosat_def)
  next
    fix v i assume s: "(v, i) \<in> S (ExtendEq a x t)" and sat: "ooosat \<sigma> v i (ExtendEq a x t)"
    have sa: "(v, i) \<in> S a" using coh s by (rule coh_ExtendEq)
    show "ooomon_rt S \<pi> v i (ExtendEq a x t)"
      using ExtendEq sat sa by (auto simp: ooosat_def)
  qed
next
  case (FilterEq a neg t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (FilterEq a neg t1 t2)"
    show "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
      using FilterEq mon by (auto simp: ooosat_def split: if_splits)
  next
    fix v i assume s: "(v, i) \<in> S (FilterEq a neg t1 t2)" and sat: "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
    have sa: "(v, i) \<in> S a" using coh s by (rule coh_FilterEq)
    show "ooomon_rt S \<pi> v i (FilterEq a neg t1 t2)"
      using FilterEq sat sa by (auto simp: ooosat_def split: if_splits)
  qed
next
  case (Equality t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (Equality t1 t2)"
    show "ooosat \<sigma> v i (Equality t1 t2)" using mon by (auto simp: ooosat_def)
  next
    fix v i assume s: "(v, i) \<in> S (Equality t1 t2)" and sat: "ooosat \<sigma> v i (Equality t1 t2)"
    have "known \<pi> i" using coh s by (rule coh_Equality)
    thus "ooomon_rt S \<pi> v i (Equality t1 t2)" using sat by (auto simp: ooosat_def)
  qed
next
  case (Union a b)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (tra.Union a b)"
    thus "ooosat \<sigma> v i (tra.Union a b)" using Union by (auto simp: ooosat_def)
  next
    fix v i assume s: "(v, i) \<in> S (tra.Union a b)" and sat: "ooosat \<sigma> v i (tra.Union a b)"
    show "ooomon_rt S \<pi> v i (tra.Union a b)"
    proof (cases "rdec \<pi> v i (tra.Union a b)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case False
      have "(v, i) \<in> S a \<and> (v, i) \<in> S b" using coh_Union[OF coh s] False by blast
      thus ?thesis using Union sat by (auto simp: ooosat_def)
    qed
  qed
next
  case (Join a b)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (Join a b)"
    thus "ooosat \<sigma> v i (Join a b)" using Join by (auto simp: ooosat_def)
  next
    fix v i assume s: "(v, i) \<in> S (Join a b)" and sat: "ooosat \<sigma> v i (Join a b)"
    show "ooomon_rt S \<pi> v i (Join a b)"
      using Join sat coh_Join[OF coh s] by (auto simp: ooosat_def)
  qed
next
  case (AntiJoin a b)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (AntiJoin a b)"
    have sb: "(v, i) \<in> S b" using mon by simp
    have "ooosat \<sigma> v i a" using AntiJoin mon by (auto simp: ooosat_def)
    moreover have "\<not> ooosat \<sigma> v i b" using AntiJoin mon sb by auto
    ultimately show "ooosat \<sigma> v i (AntiJoin a b)" by (auto simp: ooosat_def)
  next
    fix v i assume s: "(v, i) \<in> S (AntiJoin a b)" and sat: "ooosat \<sigma> v i (AntiJoin a b)"
    have nb: "\<not> rdec \<pi> v i b"
    proof
      assume "rdec \<pi> v i b"
      hence "ooomon_rt S \<pi> v i b" unfolding rdec_def by (rule ooomon_rt_bot_le)
      hence "ooosat \<sigma> v i b" using AntiJoin by blast
      thus False using sat by (auto simp: ooosat_def)
    qed
    have sa: "(v, i) \<in> S a" and sb: "(v, i) \<in> S b"
      using coh_AntiJoin_absent[OF coh s nb] by auto
    have "ooomon_rt S \<pi> v i a" using AntiJoin sat sa by (auto simp: ooosat_def)
    moreover have "\<not> ooomon_rt S \<pi> v i b" using AntiJoin sat by (auto simp: ooosat_def)
    ultimately show "ooomon_rt S \<pi> v i (AntiJoin a b)" using sb by auto
  qed
next
  case (Exists a)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (Exists a)"
    from mon obtain z where z: "ooomon_rt S \<pi> (z # v) i a" by auto
    with Exists have "ooosat \<sigma> (z # v) i a" by auto
    thus "ooosat \<sigma> v i (Exists a)" by (auto simp: ooosat_def)
  next
    fix v i assume s: "(v, i) \<in> S (Exists a)" and sat: "ooosat \<sigma> v i (Exists a)"
    from sat obtain z where z: "ooosat \<sigma> (z # v) i a" by (auto simp: ooosat_def)
    show "ooomon_rt S \<pi> v i (Exists a)"
    proof (cases "rdec \<pi> v i (Exists a)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case False
      have "(z # v, i) \<in> S a"
        by (rule coh_Exists_absent[OF coh s False])
      hence "ooomon_rt S \<pi> (z # v) i a" using Exists z by auto
      thus ?thesis by auto
    qed
  qed
next
  case (Next Iv a)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (Next Iv a)"
    have "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) Iv"
      using mon rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by auto
    moreover have "ooosat \<sigma> v (Suc i) a" using Next mon by auto
    ultimately show "ooosat \<sigma> v i (Next Iv a)" by (auto simp: ooosat_def)
  next
    fix v i assume s: "(v, i) \<in> S (Next Iv a)" and sat: "ooosat \<sigma> v i (Next Iv a)"
    show "ooomon_rt S \<pi> v i (Next Iv a)"
    proof (cases "rdec \<pi> v i (Next Iv a)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case False
      have ti: "r\<tau> \<pi> i \<noteq> None" and ts: "r\<tau> \<pi> (Suc i) \<noteq> None" and sa: "(v, Suc i) \<in> S a"
        using coh_Next_absent[OF coh s False] by auto
      have mem: "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) Iv" using sat by (auto simp: ooosat_def)
      have "ooomon_rt S \<pi> v (Suc i) a" using Next sat sa by (auto simp: ooosat_def)
      thus ?thesis using rts_cond_collapse_fut[OF ti ts emb mem] by auto
    qed
  qed
next
  case (Prev Iv a)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (Prev Iv a)"
    show "ooosat \<sigma> v i (Prev Iv a)"
      using Prev mon rembed_rlower_le[OF emb] rembed_le_rupper[OF emb]
      by (auto simp: ooosat_def split: nat.splits)
  next
    fix v i assume s: "(v, i) \<in> S (Prev Iv a)" and sat: "ooosat \<sigma> v i (Prev Iv a)"
    from sat obtain j where ij: "i = Suc j" by (auto simp: ooosat_def split: nat.splits)
    show "ooomon_rt S \<pi> v i (Prev Iv a)"
    proof (cases "rdec \<pi> v i (Prev Iv a)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case False
      have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and sa: "(v, j) \<in> S a"
        using coh_Prev_absent[OF coh s False] ij by auto
      have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv" using sat ij by (auto simp: ooosat_def)
      have "ooomon_rt S \<pi> v j a" using Prev sat sa ij by (auto simp: ooosat_def)
      thus ?thesis using ij rts_cond_collapse[OF ti tj emb mem] by auto
    qed
  qed
next
  case (Since a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (Since a Iv b)"
    from mon obtain j where ji: "j \<le> i"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
      and mb: "ooomon_rt S \<pi> v j b" and ma: "\<forall>k \<in> {j<..i}. ooomon_rt S \<pi> v k a" by auto
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using Since mb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> ooosat \<sigma> v k a" using Since ma by auto
    ultimately show "ooosat \<sigma> v i (Since a Iv b)" using ji mem by (auto simp: ooosat_def)
  next
    fix v i assume s: "(v, i) \<in> S (Since a Iv b)" and sat: "ooosat \<sigma> v i (Since a Iv b)"
    from sat obtain j where ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j<..i}. ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> nreach_past \<pi> Iv i" using nreach_past_witness[OF emb ji mem] .
    show "ooomon_rt S \<pi> v i (Since a Iv b)"
    proof (cases "rdec \<pi> v i (Since a Iv b)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case False
      have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(v, j) \<in> S b"
        and csa: "\<forall>k \<in> {j<..i}. (v, k) \<in> S a"
        using coh_Since_absent[OF coh s jr False] by auto
      have "ooomon_rt S \<pi> v j b" using Since sb csb by auto
      moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> ooomon_rt S \<pi> v k a" using Since sa csa by auto
      ultimately show ?thesis using ji rts_cond_collapse[OF ti tj emb mem] by auto
    qed
  qed
next
  case (Until a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (Until a Iv b)"
    from mon obtain j where ij: "i \<le> j"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
      and mb: "ooomon_rt S \<pi> v j b" and ma: "\<forall>k \<in> {i..<j}. ooomon_rt S \<pi> v k a" by auto
    have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using Until mb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> ooosat \<sigma> v k a" using Until ma by auto
    ultimately show "ooosat \<sigma> v i (Until a Iv b)" using ij mem by (auto simp: ooosat_def)
  next
    fix v i assume s: "(v, i) \<in> S (Until a Iv b)" and sat: "ooosat \<sigma> v i (Until a Iv b)"
    from sat obtain j where ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i..<j}. ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> nreach \<pi> Iv i" using nreach_witness[OF emb ij mem] .
    show "ooomon_rt S \<pi> v i (Until a Iv b)"
    proof (cases "rdec \<pi> v i (Until a Iv b)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case False
      have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(v, j) \<in> S b"
        and csa: "\<forall>k \<in> {i..<j}. (v, k) \<in> S a"
        using coh_Until_absent[OF coh s jr False] by auto
      have "ooomon_rt S \<pi> v j b" using Until sb csb by auto
      moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> ooomon_rt S \<pi> v k a" using Until sa csa by auto
      ultimately show ?thesis using ij rts_cond_collapse_fut[OF ti tj emb mem] by auto
    qed
  qed
next
  case (NegSince a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (NegSince a Iv b)"
    from mon obtain j where ji: "j \<le> i"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
      and mb: "ooomon_rt S \<pi> v j b"
      and ma: "\<forall>k \<in> {j<..i}. (v, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> v k a" by auto
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using NegSince mb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> \<not> ooosat \<sigma> v k a" using NegSince ma by blast
    ultimately show "ooosat \<sigma> v i (NegSince a Iv b)" using ji mem by (auto simp: ooosat_def)
  next
    fix v i assume s: "(v, i) \<in> S (NegSince a Iv b)" and sat: "ooosat \<sigma> v i (NegSince a Iv b)"
    from sat obtain j where ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j<..i}. \<not> ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> nreach_past \<pi> Iv i" using nreach_past_witness[OF emb ji mem] .
    show "ooomon_rt S \<pi> v i (NegSince a Iv b)"
    proof (cases "rdec \<pi> v i (NegSince a Iv b)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case rd: False
    have nk: "\<not> killed_past \<pi> v i a Iv"
    proof
      assume "killed_past \<pi> v i a Iv"
      then obtain k where k: "k \<in> {j<..i}" and p: "rdec \<pi> v k a"
        using jr unfolding killed_past_def by blast
      have "ooomon_rt S \<pi> v k a" using p unfolding rdec_def by (rule ooomon_rt_bot_le)
      hence "ooosat \<sigma> v k a" using NegSince by blast
      thus False using sa k by auto
    qed
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(v, j) \<in> S b"
      and csa: "\<forall>k \<in> {j<..i}. (v, k) \<in> S a"
      using coh_NegSince_absent[OF coh s jr nk rd] by auto
    have "ooomon_rt S \<pi> v j b" using NegSince sb csb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> (v, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> v k a"
    proof -
      fix k assume k: "k \<in> {j<..i}"
      have kwa: "(v, k) \<in> S a" using k csa by auto
      have nsa: "\<not> ooosat \<sigma> v k a" using sa k by auto
      have "ooomon_rt S \<pi> v k a \<Longrightarrow> ooosat \<sigma> v k a" using NegSince(1) by blast
      thus "(v, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> v k a" using kwa nsa by auto
    qed
    ultimately show ?thesis using ji rts_cond_collapse[OF ti tj emb mem] by auto
    qed
  qed
next
  case (NegUntil a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume mon: "ooomon_rt S \<pi> v i (NegUntil a Iv b)"
    from mon obtain j where ij: "i \<le> j"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
      and mb: "ooomon_rt S \<pi> v j b"
      and ma: "\<forall>k \<in> {i..<j}. (v, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> v k a" by auto
    have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using NegUntil mb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> \<not> ooosat \<sigma> v k a" using NegUntil ma by blast
    ultimately show "ooosat \<sigma> v i (NegUntil a Iv b)" using ij mem by (auto simp: ooosat_def)
  next
    fix v i assume s: "(v, i) \<in> S (NegUntil a Iv b)" and sat: "ooosat \<sigma> v i (NegUntil a Iv b)"
    from sat obtain j where ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i..<j}. \<not> ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> nreach \<pi> Iv i" using nreach_witness[OF emb ij mem] .
    show "ooomon_rt S \<pi> v i (NegUntil a Iv b)"
    proof (cases "rdec \<pi> v i (NegUntil a Iv b)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case rd: False
    have nk: "\<not> killed_fut \<pi> v i a Iv"
    proof
      assume "killed_fut \<pi> v i a Iv"
      then obtain k where k: "k \<in> {i..<j}" and p: "rdec \<pi> v k a"
        using jr unfolding killed_fut_def by blast
      have "ooomon_rt S \<pi> v k a" using p unfolding rdec_def by (rule ooomon_rt_bot_le)
      hence "ooosat \<sigma> v k a" using NegUntil by blast
      thus False using sa k by auto
    qed
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(v, j) \<in> S b"
      and csa: "\<forall>k \<in> {i..<j}. (v, k) \<in> S a"
      using coh_NegUntil_absent[OF coh s jr nk rd] by auto
    have "ooomon_rt S \<pi> v j b" using NegUntil sb csb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> (v, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> v k a"
    proof -
      fix k assume k: "k \<in> {i..<j}"
      have kwa: "(v, k) \<in> S a" using k csa by auto
      have nsa: "\<not> ooosat \<sigma> v k a" using sa k by auto
      have "ooomon_rt S \<pi> v k a \<Longrightarrow> ooosat \<sigma> v k a" using NegUntil(1) by blast
      thus "(v, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> v k a" using kwa nsa by auto
    qed
    ultimately show ?thesis using ij rts_cond_collapse_fut[OF ti tj emb mem] by auto
    qed
  qed
qed

text \<open>The two legs, separately.\<close>

theorem ooomon_rt_sound:
  "ooomon_rt S \<pi> v i \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> coherent_rt \<pi> S \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
  using ooomon_rt_sound_complete by blast

theorem ooomon_rt_complete:
  "ooosat \<sigma> v i \<alpha> \<Longrightarrow> (v, i) \<in> S \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> coherent_rt \<pi> S \<Longrightarrow>
   ooomon_rt S \<pi> v i \<alpha>"
  using ooomon_rt_sound_complete by blast

end
