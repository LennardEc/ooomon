theory PEmbed
  imports PTrace
begin

section \<open>Every open-tail trace embeds into a complete trace\<close>

text \<open>The soundness and stability theorems of the specification are implications "true in every
  completion" over embeddings @{term "pembed \<pi> \<sigma>"}.  This theory shows the set of completions is
  never empty, for every trace and with no reachability hypothesis.  The witness keeps the
  trace's facts, gives each time-point the greatest known timestamp at or below it, and past the
  recorded length adds one per step so that the timestamps grow without bound.  Settled pairs
  beyond the data (open tails) are respected because the witness has no facts there.\<close>

lemma plower_dated:
  assumes "p\<tau> \<pi> i = Some u"
  shows "plower \<pi> i = u"
proof -
  let ?S = "insert 0 (Option.these (p\<tau> \<pi> ` {x. x \<le> i}))"
  have fin: "finite ?S" by (simp add: Option.these_def)
  have mem: "u \<in> ?S" using assms by (force simp: in_these_eq)
  have le: "y \<le> u" if "y \<in> ?S" for y
  proof -
    from that consider "y = 0" | x where "x \<le> i" "p\<tau> \<pi> x = Some y"
      by (auto simp: in_these_eq)
    then show ?thesis
    proof cases
      case 1 then show ?thesis by simp
    next
      case 2 then show ?thesis using p\<tau>_Some_mono[OF 2(2) assms 2(1)] by simp
    qed
  qed
  show ?thesis unfolding plower_def using fin mem le by (intro Max_eqI) auto
qed

lemma nats_snth [simp]: "nats !! n = n"
  by simp

definition pwit_stamp :: "'a ptrace \<Rightarrow> nat \<Rightarrow> nat" where
  "pwit_stamp \<pi> i = plower \<pi> i + (i - plength \<pi>)"

lemma pwit_stamp_mono: "i \<le> j \<Longrightarrow> pwit_stamp \<pi> i \<le> pwit_stamp \<pi> j"
  unfolding pwit_stamp_def using plower_mono_tp[of i j \<pi>] by (intro add_mono) auto

lemma pwit_stamp_unbounded: "\<exists>i. x < pwit_stamp \<pi> i"
  by (rule exI[of _ "plength \<pi> + Suc x"]) (simp add: pwit_stamp_def)

lift_definition pwit :: "'a ptrace \<Rightarrow> 'a trace" is
  "\<lambda>\<pi>. smap (\<lambda>i. (p\<Gamma> \<pi> i, pwit_stamp \<pi> i)) nats"
  by (simp add: ssorted_iff_mono sincreasing_def stream.map_comp o_def
      pwit_stamp_mono pwit_stamp_unbounded)

lemma \<Gamma>_pwit [simp]: "\<Gamma> (pwit \<pi>) i = p\<Gamma> \<pi> i"
  by transfer simp

lemma \<tau>_pwit [simp]: "\<tau> (pwit \<pi>) i = pwit_stamp \<pi> i"
  by transfer simp

lemma pembed_pwit: "pembed \<pi> (pwit \<pi>)"
  unfolding pembed_def
  by (auto split: option.splits simp: pwit_stamp_def plower_dated
        intro: less_imp_le[OF p\<tau>_plength])

theorem pembed_exists: "\<exists>\<sigma>. pembed \<pi> \<sigma>"
  using pembed_pwit by blast

end
