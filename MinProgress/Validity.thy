theory Validity
  imports PerTimePoint
begin

section \<open>Valid families\<close>

text \<open>The pairs at which the semantics under a family reports every verdict of a formula that a
  completion makes true.\<close>

definition complete_at ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> event_data settled" where
  "complete_at \<pi> S \<alpha> =
     {(v, i). \<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow> ooomon_rt S \<pi> v i \<alpha>}"

lemma complete_atI:
  "(\<And>\<sigma>. rembed \<pi> \<sigma> \<Longrightarrow> ooosat \<sigma> v i \<alpha> \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>) \<Longrightarrow>
   (v, i) \<in> complete_at \<pi> S \<alpha>"
  unfolding complete_at_def by auto

lemma complete_atD:
  "(v, i) \<in> complete_at \<pi> S \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> ooosat \<sigma> v i \<alpha> \<Longrightarrow>
   ooomon_rt S \<pi> v i \<alpha>"
  unfolding complete_at_def by auto

text \<open>A family is valid for a refined trace when it settles only pairs at which the semantics
  under the family itself is complete.  The condition mentions the semantics and the completions
  and nothing else.\<close>

definition valid_rt ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> bool" where
  "valid_rt \<pi> S \<longleftrightarrow> (\<forall>\<alpha>. S \<alpha> \<subseteq> complete_at \<pi> S \<alpha>)"

lemma valid_rtD:
  "valid_rt \<pi> S \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> (v, i) \<in> S \<alpha> \<Longrightarrow> ooosat \<sigma> v i \<alpha> \<Longrightarrow>
   ooomon_rt S \<pi> v i \<alpha>"
  unfolding valid_rt_def by (blast intro: complete_atD)

section \<open>Soundness from validity\<close>

text \<open>The semantics reads a family only at the negated argument of @{const AntiJoin} and in the
  windows of @{const NegSince} and @{const NegUntil}.  Such a read is sound exactly when the
  semantics is complete at the pair read, so completeness on the settled pairs gives soundness
  everywhere.  The induction is stated for a family @{term U} that contains valid families
  @{term "S k"} and settles only pairs at which one of them is complete.  It shows that the
  semantics under @{term U} is sound and that every verdict under a member is a verdict under
  @{term U}.\<close>

lemma valid_rt_lift:
  assumes val: "\<And>k. k \<in> K \<Longrightarrow> valid_rt \<pi> (S k)"
      and sub: "\<And>k \<beta>. k \<in> K \<Longrightarrow> S k \<beta> \<subseteq> U \<beta>"
      and cov: "\<And>\<beta>. U \<beta> \<subseteq> (\<Union>k\<in>K. complete_at \<pi> (S k) \<beta>)"
      and emb0: "rembed \<pi> \<rho>"
  shows "(\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> ooomon_rt U \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         (\<forall>k \<in> K. ooomon_rt (S k) \<pi> v i \<alpha> \<longrightarrow> ooomon_rt U \<pi> v i \<alpha>)"
proof -
  have guard: "\<not> ooosat \<sigma> v i \<beta>"
    if emb: "rembed \<pi> \<sigma>" and u: "(v, i) \<in> U \<beta>" and nu: "\<not> ooomon_rt U \<pi> v i \<beta>"
      and lift: "\<And>k. k \<in> K \<Longrightarrow> ooomon_rt (S k) \<pi> v i \<beta> \<Longrightarrow> ooomon_rt U \<pi> v i \<beta>"
    for \<sigma> v i \<beta>
  proof
    assume sat: "ooosat \<sigma> v i \<beta>"
    from cov u obtain k where k: "k \<in> K" and c: "(v, i) \<in> complete_at \<pi> (S k) \<beta>" by blast
    have "ooomon_rt (S k) \<pi> v i \<beta>" by (rule complete_atD[OF c emb sat])
    hence "ooomon_rt U \<pi> v i \<beta>" by (rule lift[OF k])
    thus False using nu by simp
  qed
  have keep: "\<not> ooomon_rt U \<pi> v i \<beta>"
    if k: "k \<in> K" and s: "(v, i) \<in> S k \<beta>" and nk: "\<not> ooomon_rt (S k) \<pi> v i \<beta>"
      and snd: "ooomon_rt U \<pi> v i \<beta> \<Longrightarrow> ooosat \<rho> v i \<beta>"
    for k v i \<beta>
  proof
    assume "ooomon_rt U \<pi> v i \<beta>"
    hence "ooosat \<rho> v i \<beta>" by (rule snd)
    hence "ooomon_rt (S k) \<pi> v i \<beta>" by (rule valid_rtD[OF val[OF k] emb0 s])
    thus False using nk by simp
  qed
  show ?thesis
  proof (induction \<alpha> arbitrary: v i)
    case (Pred r ts)
    show ?case
    proof (intro conjI allI impI ballI)
      fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and m: "ooomon_rt U \<pi> v i (Pred r ts)"
      have "(r, map (Formula.eval_trm v) ts) \<in> \<Gamma> \<sigma> i" using m emb by (auto dest: r\<Gamma>_rembed)
      thus "ooosat \<sigma> v i (Pred r ts)" unfolding ooosat_def by simp
    next
      fix k assume "k \<in> K" and "ooomon_rt (S k) \<pi> v i (Pred r ts)"
      thus "ooomon_rt U \<pi> v i (Pred r ts)" by simp
    qed
  next
    case (ExtendEq a x t)
    show ?case using ExtendEq.IH[of v i] by (auto simp: ooosat_def)
  next
    case (FilterEq a n t1 t2)
    show ?case using FilterEq.IH[of v i] by (auto simp: ooosat_def split: if_splits)
  next
    case (Equality t1 t2)
    show ?case by (auto simp: ooosat_def)
  next
    case (Union a b)
    show ?case using Union.IH(1)[of v i] Union.IH(2)[of v i] by (auto simp: ooosat_def)
  next
    case (Join a b)
    show ?case using Join.IH(1)[of v i] Join.IH(2)[of v i] by (auto simp: ooosat_def)
  next
    case (AntiJoin a b)
    note IHa = AntiJoin.IH(1)[of v i] and IHb = AntiJoin.IH(2)[of v i]
    show ?case
    proof (intro conjI allI impI ballI)
      fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and m: "ooomon_rt U \<pi> v i (AntiJoin a b)"
      from m have ma: "ooomon_rt U \<pi> v i a" and nb: "\<not> ooomon_rt U \<pi> v i b"
        and ub: "(v, i) \<in> U b" by auto
      have "\<not> ooosat \<sigma> v i b"
        by (rule guard[OF emb ub nb]) (use IHb in blast)
      moreover have "ooosat \<sigma> v i a" using IHa emb ma by blast
      ultimately show "ooosat \<sigma> v i (AntiJoin a b)" by (auto simp: ooosat_def)
    next
      fix k assume k: "k \<in> K" and m: "ooomon_rt (S k) \<pi> v i (AntiJoin a b)"
      from m have ma: "ooomon_rt (S k) \<pi> v i a" and nb: "\<not> ooomon_rt (S k) \<pi> v i b"
        and sb: "(v, i) \<in> S k b" by auto
      have "\<not> ooomon_rt U \<pi> v i b"
        by (rule keep[OF k sb nb]) (use IHb emb0 in blast)
      moreover have "ooomon_rt U \<pi> v i a" using IHa k ma by blast
      moreover have "(v, i) \<in> U b" using sub[OF k] sb by blast
      ultimately show "ooomon_rt U \<pi> v i (AntiJoin a b)" by simp
    qed
  next
    case (Exists a)
    show ?case
    proof (intro conjI allI impI ballI)
      fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and m: "ooomon_rt U \<pi> v i (Exists a)"
      from m obtain z where z: "ooomon_rt U \<pi> (z # v) i a" by auto
      have "ooosat \<sigma> (z # v) i a" using Exists.IH[of "z # v" i] emb z by blast
      thus "ooosat \<sigma> v i (Exists a)" by (auto simp: ooosat_def)
    next
      fix k assume k: "k \<in> K" and m: "ooomon_rt (S k) \<pi> v i (Exists a)"
      from m obtain z where z: "ooomon_rt (S k) \<pi> (z # v) i a" by auto
      have "ooomon_rt U \<pi> (z # v) i a" using Exists.IH[of "z # v" i] k z by blast
      thus "ooomon_rt U \<pi> v i (Exists a)" by auto
    qed
  next
    case (Next Iv a)
    note IH = Next.IH[of v "Suc i"]
    show ?case
    proof (intro conjI allI impI ballI)
      fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and m: "ooomon_rt U \<pi> v i (Next Iv a)"
      have "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) Iv"
        using m rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by auto
      moreover have "ooosat \<sigma> v (Suc i) a" using IH emb m by auto
      ultimately show "ooosat \<sigma> v i (Next Iv a)" by (auto simp: ooosat_def)
    next
      fix k assume k: "k \<in> K" and m: "ooomon_rt (S k) \<pi> v i (Next Iv a)"
      thus "ooomon_rt U \<pi> v i (Next Iv a)" using IH by auto
    qed
  next
    case (Prev Iv a)
    show ?case
    proof (intro conjI allI impI ballI)
      fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and m: "ooomon_rt U \<pi> v i (Prev Iv a)"
      from m obtain j where ij: "i = Suc j"
        and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                   rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
        and mj: "ooomon_rt U \<pi> v j a" by (cases i) auto
      have "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
        using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
      moreover have "ooosat \<sigma> v j a" using Prev.IH[of v j] emb mj by blast
      ultimately show "ooosat \<sigma> v i (Prev Iv a)" using ij by (auto simp: ooosat_def)
    next
      fix k assume k: "k \<in> K" and m: "ooomon_rt (S k) \<pi> v i (Prev Iv a)"
      show "ooomon_rt U \<pi> v i (Prev Iv a)"
      proof (cases i)
        case 0 thus ?thesis using m by simp
      next
        case (Suc j)
        thus ?thesis using m Prev.IH[of v j] k by auto
      qed
    qed
  next
    case (Since a Iv b)
    show ?case
    proof (intro conjI allI impI ballI)
      fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and m: "ooomon_rt U \<pi> v i (Since a Iv b)"
      from m obtain j where ji: "j \<le> i"
        and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                   rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
        and mb: "ooomon_rt U \<pi> v j b" and ma: "\<forall>k \<in> {j<..i}. ooomon_rt U \<pi> v k a" by auto
      have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
        using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
      have "ooosat \<sigma> v j b" using Since.IH(2)[of v j] emb mb by blast
      moreover have "ooosat \<sigma> v k a" if "k \<in> {j<..i}" for k
        using Since.IH(1)[of v k] emb ma that by blast
      ultimately show "ooosat \<sigma> v i (Since a Iv b)" using ji mem by (auto simp: ooosat_def)
    next
      fix q assume q: "q \<in> K" and m: "ooomon_rt (S q) \<pi> v i (Since a Iv b)"
      from m obtain j where ji: "j \<le> i"
        and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                   rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
        and mb: "ooomon_rt (S q) \<pi> v j b" and ma: "\<forall>k \<in> {j<..i}. ooomon_rt (S q) \<pi> v k a"
        by auto
      have "ooomon_rt U \<pi> v j b" using Since.IH(2)[of v j] q mb by blast
      moreover have "ooomon_rt U \<pi> v k a" if "k \<in> {j<..i}" for k
        using Since.IH(1)[of v k] q ma that by blast
      ultimately show "ooomon_rt U \<pi> v i (Since a Iv b)" using ji ts by auto
    qed
  next
    case (Until a Iv b)
    show ?case
    proof (intro conjI allI impI ballI)
      fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and m: "ooomon_rt U \<pi> v i (Until a Iv b)"
      from m obtain j where ij: "i \<le> j"
        and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                   rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
        and mb: "ooomon_rt U \<pi> v j b" and ma: "\<forall>k \<in> {i..<j}. ooomon_rt U \<pi> v k a" by auto
      have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
        using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
      have "ooosat \<sigma> v j b" using Until.IH(2)[of v j] emb mb by blast
      moreover have "ooosat \<sigma> v k a" if "k \<in> {i..<j}" for k
        using Until.IH(1)[of v k] emb ma that by blast
      ultimately show "ooosat \<sigma> v i (Until a Iv b)" using ij mem by (auto simp: ooosat_def)
    next
      fix q assume q: "q \<in> K" and m: "ooomon_rt (S q) \<pi> v i (Until a Iv b)"
      from m obtain j where ij: "i \<le> j"
        and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                   rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
        and mb: "ooomon_rt (S q) \<pi> v j b" and ma: "\<forall>k \<in> {i..<j}. ooomon_rt (S q) \<pi> v k a"
        by auto
      have "ooomon_rt U \<pi> v j b" using Until.IH(2)[of v j] q mb by blast
      moreover have "ooomon_rt U \<pi> v k a" if "k \<in> {i..<j}" for k
        using Until.IH(1)[of v k] q ma that by blast
      ultimately show "ooomon_rt U \<pi> v i (Until a Iv b)" using ij ts by auto
    qed
  next
    case (NegSince a Iv b)
    show ?case
    proof (intro conjI allI impI ballI)
      fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and m: "ooomon_rt U \<pi> v i (NegSince a Iv b)"
      from m obtain j where ji: "j \<le> i"
        and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                   rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
        and mb: "ooomon_rt U \<pi> v j b"
        and ma: "\<forall>k \<in> {j<..i}. (v, k) \<in> U a \<and> \<not> ooomon_rt U \<pi> v k a" by auto
      have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
        using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
      have "ooosat \<sigma> v j b" using NegSince.IH(2)[of v j] emb mb by blast
      moreover have "\<not> ooosat \<sigma> v k a" if kk: "k \<in> {j<..i}" for k
      proof (rule guard[OF emb])
        show "(v, k) \<in> U a" using ma kk by blast
        show "\<not> ooomon_rt U \<pi> v k a" using ma kk by blast
        show "\<And>q. q \<in> K \<Longrightarrow> ooomon_rt (S q) \<pi> v k a \<Longrightarrow> ooomon_rt U \<pi> v k a"
          using NegSince.IH(1)[of v k] by blast
      qed
      ultimately show "ooosat \<sigma> v i (NegSince a Iv b)" using ji mem by (auto simp: ooosat_def)
    next
      fix q assume q: "q \<in> K" and m: "ooomon_rt (S q) \<pi> v i (NegSince a Iv b)"
      from m obtain j where ji: "j \<le> i"
        and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                   rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
        and mb: "ooomon_rt (S q) \<pi> v j b"
        and ma: "\<forall>k \<in> {j<..i}. (v, k) \<in> S q a \<and> \<not> ooomon_rt (S q) \<pi> v k a" by auto
      have "ooomon_rt U \<pi> v j b" using NegSince.IH(2)[of v j] q mb by blast
      moreover have "(v, k) \<in> U a \<and> \<not> ooomon_rt U \<pi> v k a" if kk: "k \<in> {j<..i}" for k
      proof
        show "(v, k) \<in> U a" using sub[OF q] ma kk by blast
        show "\<not> ooomon_rt U \<pi> v k a"
        proof (rule keep[OF q])
          show "(v, k) \<in> S q a" using ma kk by blast
          show "\<not> ooomon_rt (S q) \<pi> v k a" using ma kk by blast
          show "ooomon_rt U \<pi> v k a \<Longrightarrow> ooosat \<rho> v k a"
            using NegSince.IH(1)[of v k] emb0 by blast
        qed
      qed
      ultimately show "ooomon_rt U \<pi> v i (NegSince a Iv b)" using ji ts by auto
    qed
  next
    case (NegUntil a Iv b)
    show ?case
    proof (intro conjI allI impI ballI)
      fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and m: "ooomon_rt U \<pi> v i (NegUntil a Iv b)"
      from m obtain j where ij: "i \<le> j"
        and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                   rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
        and mb: "ooomon_rt U \<pi> v j b"
        and ma: "\<forall>k \<in> {i..<j}. (v, k) \<in> U a \<and> \<not> ooomon_rt U \<pi> v k a" by auto
      have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
        using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
      have "ooosat \<sigma> v j b" using NegUntil.IH(2)[of v j] emb mb by blast
      moreover have "\<not> ooosat \<sigma> v k a" if kk: "k \<in> {i..<j}" for k
      proof (rule guard[OF emb])
        show "(v, k) \<in> U a" using ma kk by blast
        show "\<not> ooomon_rt U \<pi> v k a" using ma kk by blast
        show "\<And>q. q \<in> K \<Longrightarrow> ooomon_rt (S q) \<pi> v k a \<Longrightarrow> ooomon_rt U \<pi> v k a"
          using NegUntil.IH(1)[of v k] by blast
      qed
      ultimately show "ooosat \<sigma> v i (NegUntil a Iv b)" using ij mem by (auto simp: ooosat_def)
    next
      fix q assume q: "q \<in> K" and m: "ooomon_rt (S q) \<pi> v i (NegUntil a Iv b)"
      from m obtain j where ij: "i \<le> j"
        and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                   rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
        and mb: "ooomon_rt (S q) \<pi> v j b"
        and ma: "\<forall>k \<in> {i..<j}. (v, k) \<in> S q a \<and> \<not> ooomon_rt (S q) \<pi> v k a" by auto
      have "ooomon_rt U \<pi> v j b" using NegUntil.IH(2)[of v j] q mb by blast
      moreover have "(v, k) \<in> U a \<and> \<not> ooomon_rt U \<pi> v k a" if kk: "k \<in> {i..<j}" for k
      proof
        show "(v, k) \<in> U a" using sub[OF q] ma kk by blast
        show "\<not> ooomon_rt U \<pi> v k a"
        proof (rule keep[OF q])
          show "(v, k) \<in> S q a" using ma kk by blast
          show "\<not> ooomon_rt (S q) \<pi> v k a" using ma kk by blast
          show "ooomon_rt U \<pi> v k a \<Longrightarrow> ooosat \<rho> v k a"
            using NegUntil.IH(1)[of v k] emb0 by blast
        qed
      qed
      ultimately show "ooomon_rt U \<pi> v i (NegUntil a Iv b)" using ij ts by auto
    qed
  qed
qed

theorem valid_rt_sound:
  assumes val: "valid_rt \<pi> S" and emb: "rembed \<pi> \<sigma>" and mon: "ooomon_rt S \<pi> v i \<alpha>"
  shows "ooosat \<sigma> v i \<alpha>"
proof -
  have "(\<forall>\<sigma>'. rembed \<pi> \<sigma>' \<longrightarrow> ooomon_rt S \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma>' v i \<alpha>) \<and>
        (\<forall>k \<in> {()}. ooomon_rt S \<pi> v i \<alpha> \<longrightarrow> ooomon_rt S \<pi> v i \<alpha>)"
  proof (rule valid_rt_lift[where K = "{()}" and S = "\<lambda>_. S" and U = S and \<rho> = \<sigma>])
    show "\<And>k. k \<in> {()} \<Longrightarrow> valid_rt \<pi> S" by (rule val)
    show "\<And>k \<beta>. k \<in> {()} \<Longrightarrow> S \<beta> \<subseteq> S \<beta>" by simp
    show "\<And>\<beta>. S \<beta> \<subseteq> (\<Union>k\<in>{()}. complete_at \<pi> S \<beta>)" using val by (simp add: valid_rt_def)
    show "rembed \<pi> \<sigma>" by (rule emb)
  qed
  thus ?thesis using emb mon by blast
qed

text \<open>Validity is therefore the correctness statement itself.\<close>

theorem valid_rt_iff_correct:
  "valid_rt \<pi> S \<longleftrightarrow>
     (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> (\<forall>\<alpha> v i.
        (ooomon_rt S \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
        ((v, i) \<in> S \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow> ooomon_rt S \<pi> v i \<alpha>)))"
proof
  assume val: "valid_rt \<pi> S"
  show "\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> (\<forall>\<alpha> v i.
        (ooomon_rt S \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
        ((v, i) \<in> S \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow> ooomon_rt S \<pi> v i \<alpha>))"
    using valid_rt_sound[OF val] valid_rtD[OF val] by blast
next
  assume cor: "\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> (\<forall>\<alpha> v i.
        (ooomon_rt S \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
        ((v, i) \<in> S \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow> ooomon_rt S \<pi> v i \<alpha>))"
  show "valid_rt \<pi> S"
    unfolding valid_rt_def
  proof (intro allI subsetI)
    fix \<alpha> p assume p: "p \<in> S \<alpha>"
    obtain v i where vi: "p = (v, i)" by (cases p)
    show "p \<in> complete_at \<pi> S \<alpha>"
      unfolding vi by (rule complete_atI) (use cor p vi in blast)
  qed
qed

text \<open>Validity can also be read off the completions alone.  Every verdict holds in every
  completion, and every pair the family settles without a verdict fails in every completion.\<close>

theorem valid_rt_iff_frontier:
  "valid_rt \<pi> S \<longleftrightarrow>
     (\<forall>\<alpha> v i. ooomon_rt S \<pi> v i \<alpha> \<longrightarrow> (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> ooosat \<sigma> v i \<alpha>)) \<and>
     (\<forall>\<alpha> v i. (v, i) \<in> S \<alpha> \<longrightarrow> \<not> ooomon_rt S \<pi> v i \<alpha> \<longrightarrow>
        (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> \<not> ooosat \<sigma> v i \<alpha>))"
proof
  assume val: "valid_rt \<pi> S"
  show "(\<forall>\<alpha> v i. ooomon_rt S \<pi> v i \<alpha> \<longrightarrow> (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> ooosat \<sigma> v i \<alpha>)) \<and>
     (\<forall>\<alpha> v i. (v, i) \<in> S \<alpha> \<longrightarrow> \<not> ooomon_rt S \<pi> v i \<alpha> \<longrightarrow>
        (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> \<not> ooosat \<sigma> v i \<alpha>))"
    using valid_rt_sound[OF val] valid_rtD[OF val] by blast
next
  assume fr: "(\<forall>\<alpha> v i. ooomon_rt S \<pi> v i \<alpha> \<longrightarrow> (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> ooosat \<sigma> v i \<alpha>)) \<and>
     (\<forall>\<alpha> v i. (v, i) \<in> S \<alpha> \<longrightarrow> \<not> ooomon_rt S \<pi> v i \<alpha> \<longrightarrow>
        (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> \<not> ooosat \<sigma> v i \<alpha>))"
  show "valid_rt \<pi> S"
    unfolding valid_rt_def
  proof (intro allI subsetI)
    fix \<alpha> p assume p: "p \<in> S \<alpha>"
    obtain v i where vi: "p = (v, i)" by (cases p)
    show "p \<in> complete_at \<pi> S \<alpha>"
      unfolding vi by (rule complete_atI) (use fr p vi in blast)
  qed
qed

section \<open>Members\<close>

text \<open>Every coherent family is valid, and so is the family the decided set induces.\<close>

theorem coherent_rt_valid:
  assumes coh: "coherent_rt \<pi> S"
  shows "valid_rt \<pi> S"
  unfolding valid_rt_def
proof (intro allI subsetI)
  fix \<alpha> p assume p: "p \<in> S \<alpha>"
  obtain v i where vi: "p = (v, i)" by (cases p)
  show "p \<in> complete_at \<pi> S \<alpha>"
    unfolding vi
  proof (rule complete_atI)
    fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and sat: "ooosat \<sigma> v i \<alpha>"
    show "ooomon_rt S \<pi> v i \<alpha>" by (rule ooomon_rt_complete[OF sat p[unfolded vi] emb coh])
  qed
qed

corollary compl_set_valid: "valid_rt (rt_of_ctrace \<pi>) (tp_settled (compl_set \<pi>))"
  by (rule coherent_rt_valid[OF compl_set_coherent_rt])

section \<open>Unions and the greatest valid family\<close>

text \<open>A family that contains valid families and settles only pairs at which one of them is
  complete is valid.  Valid families are therefore closed under unions, the union of all of
  them is the greatest valid family, and it settles exactly the pairs at which the semantics
  under it is complete.\<close>

theorem valid_rt_join:
  assumes val: "\<And>k. k \<in> K \<Longrightarrow> valid_rt \<pi> (S k)"
      and sub: "\<And>k \<beta>. k \<in> K \<Longrightarrow> S k \<beta> \<subseteq> U \<beta>"
      and cov: "\<And>\<beta>. U \<beta> \<subseteq> (\<Union>k\<in>K. complete_at \<pi> (S k) \<beta>)"
  shows "valid_rt \<pi> U"
  unfolding valid_rt_def
proof (intro allI subsetI)
  fix \<alpha> p assume u: "p \<in> U \<alpha>"
  obtain v i where p: "p = (v, i)" by (cases p)
  from cov u obtain k where k: "k \<in> K" and c: "(v, i) \<in> complete_at \<pi> (S k) \<alpha>"
    unfolding p by blast
  show "p \<in> complete_at \<pi> U \<alpha>"
    unfolding p
  proof (rule complete_atI)
    fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and sat: "ooosat \<sigma> v i \<alpha>"
    have "ooomon_rt (S k) \<pi> v i \<alpha>" by (rule complete_atD[OF c emb sat])
    thus "ooomon_rt U \<pi> v i \<alpha>" using valid_rt_lift[OF val sub cov emb, of v i \<alpha>] k by blast
  qed
qed

corollary valid_rt_SUP:
  assumes val: "\<And>k. k \<in> K \<Longrightarrow> valid_rt \<pi> (S k)"
  shows "valid_rt \<pi> (\<lambda>\<alpha>. \<Union>k\<in>K. S k \<alpha>)"
proof (rule valid_rt_join[OF val])
  show "\<And>k \<beta>. k \<in> K \<Longrightarrow> S k \<beta> \<subseteq> (\<Union>q\<in>K. S q \<beta>)" by blast
  show "\<And>\<beta>. (\<Union>q\<in>K. S q \<beta>) \<subseteq> (\<Union>q\<in>K. complete_at \<pi> (S q) \<beta>)"
    using val unfolding valid_rt_def by blast
qed

definition top_rt :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled" where
  "top_rt \<pi> = (\<lambda>\<alpha>. \<Union>S \<in> {S. valid_rt \<pi> S}. S \<alpha>)"

theorem valid_rt_top: "valid_rt \<pi> (top_rt \<pi>)"
  unfolding top_rt_def by (rule valid_rt_SUP) simp

lemma valid_rt_le_top: "valid_rt \<pi> S \<Longrightarrow> S \<alpha> \<subseteq> top_rt \<pi> \<alpha>"
  unfolding top_rt_def by blast

theorem top_rt_fixpoint: "top_rt \<pi> \<alpha> = complete_at \<pi> (top_rt \<pi>) \<alpha>"
proof
  show "top_rt \<pi> \<alpha> \<subseteq> complete_at \<pi> (top_rt \<pi>) \<alpha>"
    using valid_rt_top unfolding valid_rt_def by blast
next
  show "complete_at \<pi> (top_rt \<pi>) \<alpha> \<subseteq> top_rt \<pi> \<alpha>"
  proof
    fix p assume p: "p \<in> complete_at \<pi> (top_rt \<pi>) \<alpha>"
    define U where "U = (\<lambda>\<beta>. top_rt \<pi> \<beta> \<union> (if \<beta> = \<alpha> then {p} else {}))"
    have "valid_rt \<pi> U"
    proof (rule valid_rt_join[where K = "{()}" and S = "\<lambda>_. top_rt \<pi>"])
      show "\<And>k. k \<in> {()} \<Longrightarrow> valid_rt \<pi> (top_rt \<pi>)" by (rule valid_rt_top)
      show "\<And>k \<beta>. k \<in> {()} \<Longrightarrow> top_rt \<pi> \<beta> \<subseteq> U \<beta>" unfolding U_def by blast
      show "\<And>\<beta>. U \<beta> \<subseteq> (\<Union>k\<in>{()}. complete_at \<pi> (top_rt \<pi>) \<beta>)"
        using valid_rt_top p unfolding U_def valid_rt_def by auto
    qed
    hence "U \<alpha> \<subseteq> top_rt \<pi> \<alpha>" by (rule valid_rt_le_top)
    thus "p \<in> top_rt \<pi> \<alpha>" unfolding U_def by auto
  qed
qed

text \<open>The greatest valid family therefore settles exactly the pairs at which the semantics under
  it reports the formula and the pairs at which every completion refutes it.\<close>

corollary top_rt_iff:
  "(v, i) \<in> top_rt \<pi> \<alpha> \<longleftrightarrow>
     ooomon_rt (top_rt \<pi>) \<pi> v i \<alpha> \<or> (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> \<not> ooosat \<sigma> v i \<alpha>)"
proof -
  have "(v, i) \<in> top_rt \<pi> \<alpha> \<longleftrightarrow> (v, i) \<in> complete_at \<pi> (top_rt \<pi>) \<alpha>"
    by (simp only: top_rt_fixpoint[of \<pi> \<alpha>])
  thus ?thesis unfolding complete_at_def by auto
qed

text \<open>Every verdict under a valid family is a verdict under the greatest one.\<close>

theorem top_rt_verdicts:
  assumes val: "valid_rt \<pi> S" and mon: "ooomon_rt S \<pi> v i \<alpha>"
  shows "ooomon_rt (top_rt \<pi>) \<pi> v i \<alpha>"
proof -
  obtain \<sigma> where emb: "rembed \<pi> \<sigma>" using rembed_exists by blast
  have "(\<forall>\<sigma>'. rembed \<pi> \<sigma>' \<longrightarrow> ooomon_rt (top_rt \<pi>) \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma>' v i \<alpha>) \<and>
        (\<forall>k \<in> {S. valid_rt \<pi> S}. ooomon_rt k \<pi> v i \<alpha> \<longrightarrow> ooomon_rt (top_rt \<pi>) \<pi> v i \<alpha>)"
  proof (rule valid_rt_lift[where K = "{S. valid_rt \<pi> S}" and S = "\<lambda>S. S" and U = "top_rt \<pi>"
                               and \<rho> = \<sigma>])
    show "\<And>k. k \<in> {S. valid_rt \<pi> S} \<Longrightarrow> valid_rt \<pi> k" by simp
    show "\<And>k \<beta>. k \<in> {S. valid_rt \<pi> S} \<Longrightarrow> k \<beta> \<subseteq> top_rt \<pi> \<beta>"
      by (simp add: valid_rt_le_top)
    show "\<And>\<beta>. top_rt \<pi> \<beta> \<subseteq> (\<Union>k\<in>{S. valid_rt \<pi> S}. complete_at \<pi> k \<beta>)"
      unfolding top_rt_def valid_rt_def by blast
    show "rembed \<pi> \<sigma>" by (rule emb)
  qed
  thus ?thesis using val mon by blast
qed

section \<open>Validity constrains every trace\<close>

text \<open>Every refined trace has a completion (@{thm [source] rembed_exists}), so validity never
  holds for want of one.  On every trace a valid family may promise a predicate only where the
  fact is settled or present, which is the predicate condition of coherence.  The family that
  promises everything is therefore valid for no trace.\<close>

theorem valid_rt_Pred:
  assumes val: "valid_rt \<pi> S" and p: "(v, i) \<in> S (Pred r ts)"
  shows "((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
         (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i"
proof (rule ccontr)
  let ?x = "(r, map (Formula.eval_trm v) ts)"
  assume "\<not> ((?x, i) \<in> rsettled \<pi> \<or> ?x \<in> r\<Gamma> \<pi> i)"
  hence ns: "(?x, i) \<notin> rsettled \<pi>" and np: "?x \<notin> r\<Gamma> \<pi> i" by simp_all
  let ?E = "\<lambda>j. if j = i then {?x} else {}"
  have emb: "rembed \<pi> (rwit \<pi> ?E)"
    by (rule rembed_rwit) (auto simp: ns split: if_splits)
  have sat: "ooosat (rwit \<pi> ?E) v i (Pred r ts)" by (simp add: ooosat_def)
  have "ooomon_rt S \<pi> v i (Pred r ts)" by (rule valid_rtD[OF val emb p sat])
  thus False using np by simp
qed

corollary valid_rt_not_UNIV: "\<not> valid_rt \<pi> (\<lambda>_. UNIV)"
proof
  assume val: "valid_rt \<pi> (\<lambda>_. UNIV)"
  have "([] :: event_data list, rlength \<pi>) \<in> (\<lambda>_. UNIV) (Pred (STR ''p'') [])" by simp
  from valid_rt_Pred[OF val this] show False
    by (auto dest: rsettled_rlength simp: r\<Gamma>_ge_rlength)
qed

section \<open>A non-empty valid member\<close>

text \<open>The example trace has one time-point, which carries one fact, is decided and has a known
  time-stamp.  The trace has a completion, and the decided set settles the predicate at the
  time-point, so the family it induces is a non-empty valid member for a trace on which
  validity is not vacuous.\<close>

lift_definition ex_ctrace :: "(Formula.name \<times> event_data list) ctrace" is
  "([({(STR ''p'', [EInt 0])}, Some 0)], {0 :: nat})"
  by auto

lemma cdset_ex_ctrace [simp]: "cdset ex_ctrace = {0}"
  by transfer simp

lemma c\<Gamma>_ex_ctrace: "c\<Gamma> ex_ctrace i = (if i = 0 then {(STR ''p'', [EInt 0])} else {})"
  by transfer auto

lemma c\<tau>_ex_ctrace: "c\<tau> ex_ctrace i = (if i = 0 then Some 0 else None)"
  by transfer auto

lift_definition ex_sigma :: "(Formula.name \<times> event_data list) trace" is
  "smap (\<lambda>i. (if i = 0 then {(STR ''p'', [EInt 0])} else {}, i)) nats"
  by (auto simp: stream.map_comp stream.map_ident cong: stream.map_cong)

lemma \<Gamma>_ex_sigma: "\<Gamma> ex_sigma i = (if i = 0 then {(STR ''p'', [EInt 0])} else {})"
  by transfer simp

lemma \<tau>_ex_sigma: "\<tau> ex_sigma i = i"
  by transfer simp

theorem rembed_ex: "rembed (rt_of_ctrace ex_ctrace) ex_sigma"
  unfolding rembed_def
  by (auto simp: r\<Gamma>_rt_of_ctrace r\<tau>_rt_of_ctrace rsettled_rt_of_ctrace c\<Gamma>_ex_ctrace
                 c\<tau>_ex_ctrace \<Gamma>_ex_sigma \<tau>_ex_sigma split: option.splits if_splits)

theorem nonempty_valid_member:
  "valid_rt (rt_of_ctrace ex_ctrace) (tp_settled (compl_set ex_ctrace))"
  "rembed (rt_of_ctrace ex_ctrace) ex_sigma"
  "tp_settled (compl_set ex_ctrace) (Pred (STR ''p'') [Formula.Var 0]) = {(v, 0) | v. True}"
  using compl_set_valid rembed_ex by (auto simp: tp_settled_def)

end
