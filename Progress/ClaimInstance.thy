theory ClaimInstance
  imports ClaimGeneric
begin

section \<open>The tuple selectors are an instance of the top tier\<close>

text \<open>Discharging the nine remaining laws at @{typ asel} is exactly nine correctness lemmas the development
  already proves, which is the point: the interface is the interface the operators were already
  using, now named and graded.\<close>

lemma adenot_point: "adenot (ACell (map CIs v)) = {v}"
  by (auto simp: cell_match_CIs)

lemma settled_full_asel:
  "settled_full adenot asel_compl asel_inter asel_empty (\<lambda>v. ACell (map CIs v))
     (\<lambda>L. ACell (any_cell L)) asel_pre asel_relo acyl_exact"
proof
  show "\<And>s. asel_empty s = (adenot s = {})" by (rule asel_empty_correct)
  show "\<And>v. adenot (ACell (map CIs v)) = {v}" by (rule adenot_point)
  show "\<And>L. adenot (ACell (any_cell L)) = {t. length t = L}"
    by (auto simp: cell_match_def)
  show "\<And>a' xs ts a t. a' \<in> set (asel_pre xs ts a) \<Longrightarrow> t \<in> adenot a'
          \<Longrightarrow> length t = length xs"
    by (rule asel_pre_arity)
  show "\<And>ts xs t a. \<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm
          \<Longrightarrow> (\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set xs)
          \<Longrightarrow> distinct xs \<Longrightarrow> length t = length xs
          \<Longrightarrow> (\<exists>a' \<in> set (asel_pre xs ts a). t \<in> adenot a')
              = (tsubst xs ts t \<in> adenot a)"
    by (rule asel_pre_correct)
  show "\<And>a' xs zs a t. a' \<in> set (asel_relo xs zs a) \<Longrightarrow> t \<in> adenot a'
          \<Longrightarrow> length t = length zs"
    by (rule asel_relo_arity)
  show "\<And>xs zs t a. set xs \<subseteq> set zs \<Longrightarrow> distinct xs \<Longrightarrow> distinct zs
          \<Longrightarrow> length t = length zs
          \<Longrightarrow> (\<exists>a' \<in> set (asel_relo xs zs a). t \<in> adenot a')
              = (map (\<lambda>x. t ! index zs x) xs \<in> adenot a)"
    by (rule asel_relo_correct)
  show "\<And>xs N c. distinct xs \<Longrightarrow> A.claimd (acyl_exact N xs c)
          = {(u, i). length u = length (nz_cols xs) \<and> i < N \<and>
               (\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> A.claimd c)}"
    by (rule claimd_acyl_exact)
  show "\<And>N xs c. bclaim N (acyl_exact N xs c)" by (rule bclaim_acyl_exact)
qed


text \<open>One command materialises the instance.  Every locale constant becomes a global one whose
  defining equation is a code equation, so the network the interface proves correct is also the
  network that runs.  Naming them by hand, which an assumption-bearing locale would otherwise
  force, is what this replaces.\<close>

global_interpretation TA: settled_full
  adenot asel_compl asel_inter asel_empty "\<lambda>v. ACell (map CIs v)"
  "\<lambda>L. ACell (any_cell L)" asel_pre asel_relo acyl_exact
  defines a_tpure = TA.tpure
      and a_smem = TA.smem
      and a_sfulls = TA.sfulls
      and a_claim_mem = TA.claim_mem
      and a_claim_points = TA.claim_points
      and a_sels_inter = TA.sels_inter
      and a_sels_cover = TA.sels_cover
      and a_claim_relo = TA.claim_relo
      and a_gfdenot = TA.gfdenot
      and a_gfclaimd = TA.gfclaimd
      and a_grout_of = TA.grout_of
      and a_grin_of = TA.grin_of
      and a_gpin_of = TA.gpin_of
      and a_gcsim = TA.gcsim
      and a_ginP = TA.ginP
      and a_geq_batch_c = TA.geq_batch_c
      and a_geq_step_c = TA.geq_step_c
      and a_gequality_op_c = TA.gequality_op_c
      and a_gpred_slice = TA.gpred_slice
      and a_gpred_step_c = TA.gpred_step_c
      and a_gpred_op_c = TA.gpred_op_c
      and a_gfeq_step_c = TA.gfeq_step_c
      and a_gfiltereq_op_c = TA.gfiltereq_op_c
      and a_gclaim_prev_o = TA.gclaim_prev_o
      and a_gclaim_next_o = TA.gclaim_next_o
      and a_gprev_step_c = TA.gprev_step_c
      and a_gprev_op_c = TA.gprev_op_c
      and a_gnext_step_c = TA.gnext_step_c
      and a_gnext_op_c = TA.gnext_op_c
      and a_gunion_step_c = TA.gunion_step_c
      and a_gunion_op_c = TA.gunion_op_c
      and a_gclaim_join = TA.gclaim_join
      and a_gjoin_step_c = TA.gjoin_step_c
      and a_gjoin_op_c = TA.gjoin_op_c
      and a_gclaim_full_at = TA.gclaim_full_at
      and a_gantijoin_step_c = TA.gantijoin_step_c
      and a_gantijoin_op_c = TA.gantijoin_op_c
      and a_gexeq_step_c = TA.gexeq_step_c
      and a_gextendeq_op_c = TA.gextendeq_op_c
      and a_gesc1 = TA.gesc1
      and a_gescl = TA.gescl
      and a_gantijoin_atom_step_c = TA.gantijoin_atom_step_c
      and a_gantijoin_atom_op_c = TA.gantijoin_atom_op_c
      and a_sden = TA.sden
      and a_gtregion = TA.gtregion
      and a_gtbranches = TA.gtbranches
      and a_gclaim_sweep = TA.gclaim_sweep
      and a_gclaim_since = TA.gclaim_since
      and a_gclaim_until = TA.gclaim_until
      and a_gclaim_since_o = TA.gclaim_since_o
      and a_gclaim_until_o = TA.gclaim_until_o
      and a_gsince_step_c = TA.gsince_step_c
      and a_gsince_op_c = TA.gsince_op_c
      and a_guntil_step_c = TA.guntil_step_c
      and a_guntil_op_c = TA.guntil_op_c
      and a_gclaim_neg_o = TA.gclaim_neg_o
      and a_gnemit = TA.gnemit
      and a_gneg_step_c = TA.gneg_step_c
      and a_gneg_op_c = TA.gneg_op_c
      and a_snot_points = TA.snot_points
      and a_gnkill_claim = TA.gnkill_claim
      and a_gnsn_claim = TA.gnsn_claim
      and a_gneg_atom_step_c = TA.gneg_atom_step_c
      and a_gneg_atom_op_c = TA.gneg_atom_op_c
      and a_gexists_step_c = TA.gexists_step_c
      and a_gexists_op_c = TA.gexists_op_c
      and a_gcoi = TA.gcoi
      and a_gcii = TA.gcii
      and a_gcomp_op_c = TA.gcomp_op_c
      and a_gco_relo = TA.gco_relo
      and a_grelayout_op_c = TA.grelayout_op_c
      and a_gbuild_c = TA.gbuild_c
  by (rule settled_full_asel)

section \<open>A conformance battery\<close>



text \<open>These are the checks worth running against a new instance BEFORE attempting the laws,
  because every one of them is a consequence of a law and a mistake shows up here as a failed
  @{method eval} rather than as a stuck proof.  Copy them and re-point them at your own type.\<close>

text \<open>A singleton contains its own tuple and nothing else.\<close>

lemma conformance_point_self: "a_smem [EInt 1] (ACell (map CIs [EInt 1]))"
  by eval

lemma conformance_point_other: "\<not> a_smem [EInt 2] (ACell (map CIs [EInt 1]))"
  by eval

text \<open>A point claim is settled exactly at its own tuple and its own time-point.\<close>

lemma conformance_points_hit: "a_claim_mem [EInt 1] 0 (a_claim_points 0 [[EInt 1]])"
  by eval

lemma conformance_points_other_tp: "\<not> a_claim_mem [EInt 1] 1 (a_claim_points 0 [[EInt 1]])"
  by eval

lemma conformance_points_other_tuple: "\<not> a_claim_mem [EInt 2] 0 (a_claim_points 0 [[EInt 1]])"
  by eval

text \<open>The top covers, a single point does not, and a point together with its complement does.\<close>

lemma conformance_cover_top: "a_sels_cover [AAny]"
  by eval

lemma conformance_cover_point: "\<not> a_sels_cover [ACell (map CIs [EInt 1])]"
  by eval

lemma conformance_cover_split:
  "a_sels_cover (ACell (map CIs [EInt 1]) # asel_compl (ACell (map CIs [EInt 1])))"
  by eval

text \<open>Relocation is a preimage: widening a one-column claim to two columns keeps the tuples whose
  first column matches and leaves the second free.\<close>

lemma conformance_relo_hit:
  "a_claim_mem [EInt 1, EInt 9] 0
     (a_claim_relo [0] [0, 1] (a_claim_points 0 [[EInt 1]]))"
  by eval

lemma conformance_relo_miss:
  "\<not> a_claim_mem [EInt 2, EInt 9] 0
        (a_claim_relo [0] [0, 1] (a_claim_points 0 [[EInt 1]]))"
  by eval

text \<open>A language whose preimages are not representable cannot be an instance, and this is the
  cheapest place to find that out.  Finite-or-cofinite sets of tuples, for example, satisfy the
  two algebra laws and have singletons, yet fail here: the preimage of a finite set under a
  column map that drops a column is infinite and not cofinite.  Closure under the preimage laws
  is what forces a selector language to be built column-wise rather than tuple-wise.\<close>


section \<open>What the instance is\<close>

text \<open>The erasures at the tuple selectors, and the monitor.  The theorem is the generic
  capstone with nothing added, which is the whole claim: discharging the laws yields the
  monitor rather than a starting point for one.\<close>

lemma TA_grout_GoAdv: "TA.grout_of (GoAdv c) = routput.Adv (A.claimd c)"
  by simp

lemma TA_grin_GrAdv: "TA.grin_of (GrAdv k c) = rinput.Adv k (A.claimd c)"
  by simp

lemma TA_gpin_GAdv: "TA.gpin_of (GAdv c) = rpin.Adv (TA.gfclaimd c)"
  by simp

theorem instance_monitor_correct:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_rts (map TA.gpin_of ms) rempty = Some \<pi>"
      and run: "steps (a_gbuild_c \<phi>) ms = (out, M')"
  shows "{(v, i). GoVal i v \<in> set out} = rverdicts (RSS \<pi>) \<pi> \<phi>"
  by (rule TA.gmonitor_correct_build_c[OF wf leg run])

end
