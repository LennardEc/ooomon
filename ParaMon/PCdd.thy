theory PCdd
  imports PPred PRuns
begin

section \<open>Pair claims as column decision diagrams (wave W1, step 4)\<close>

subsection \<open>Term substitution on tuples\<close>

text \<open>Transcribed from Progress (@{text tsubst}, @{text tsubst_nth}, @{text fv_Var_mem} and
  @{text tsubst_eval_gen} in ClaimLang; @{text pred_match_tsubst} in ClaimGeneric) with the
  prefix @{text p}, so that ParaMon does not import the claim language.  The fact tuple of a
  node tuple @{term u} under the pattern @{term ts}: a variable reads its column, a constant is
  itself.\<close>

definition ptsubst :: "nat list \<Rightarrow> Formula.trm list \<Rightarrow> event_data list \<Rightarrow> event_data list" where
  "ptsubst xs ts t = map (\<lambda>tm. case tm of Formula.Var x \<Rightarrow> t ! index xs x
                               | Formula.Const c \<Rightarrow> c | _ \<Rightarrow> undefined) ts"

lemma ptsubst_length [simp]: "length (ptsubst xs ts t) = length ts"
  by (simp add: ptsubst_def)

lemma ptsubst_nth: "p < length ts \<Longrightarrow> ptsubst xs ts t ! p
    = (case ts ! p of Formula.Var x \<Rightarrow> t ! index xs x | Formula.Const c \<Rightarrow> c | _ \<Rightarrow> undefined)"
  by (simp add: ptsubst_def)

lemma pset_fv_Pred: "set (fv_ptra (PPred r ts)) = (\<Union>tm \<in> set ts. Formula.fv_trm tm)"
  by auto

lemma pfv_Var_mem:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
      and x: "x \<in> set (fv_ptra (PPred p ts))"
  shows "Formula.Var x \<in> set ts"
proof -
  from x obtain tm where tm: "tm \<in> set ts" and xf: "x \<in> Formula.fv_trm tm"
    unfolding pset_fv_Pred by auto
  show ?thesis
  proof (cases tm)
    case (Var y)
    thus ?thesis using tm xf by simp
  next
    case (Const c)
    thus ?thesis using xf by simp
  qed (use wf tm in auto)
qed

lemma pVar_fv_mem: "Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set (fv_ptra (PPred p ts))"
  unfolding pset_fv_Pred by force

lemma ptsubst_eval_gen:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
      and vx: "\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> the (v x) = t ! index xs x"
  shows "map (eval_trm v) ts = ptsubst xs ts t"
  unfolding ptsubst_def
proof (rule map_cong[OF refl])
  fix tm assume tm: "tm \<in> set ts"
  show "eval_trm v tm = (case tm of Formula.Var x \<Rightarrow> t ! index xs x
         | Formula.Const c \<Rightarrow> c | _ \<Rightarrow> undefined)"
  proof (cases tm)
    case (Var x) thus ?thesis using vx tm by simp
  next
    case (Const c) thus ?thesis by simp
  qed (use wf tm in auto)
qed

lemma ppred_match_tsubst:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "(length t = length (fv_ptra (PPred p ts))
            \<and> ((p, ptsubst (fv_ptra (PPred p ts)) ts t), i) \<in> FC)
         \<longleftrightarrow> (\<exists>w f. ((p, w), i) \<in> FC \<and> Monitor.match ts w = Some f
               \<and> t = map (the \<circ> f) (fv_ptra (PPred p ts)))"
proof -
  let ?xs = "fv_ptra (PPred p ts)"
  have wfd: "\<forall>tm \<in> set ts. Formula.is_Var tm \<or> Formula.is_Const tm" using wf by blast
  have fvs: "\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set ?xs"
    by (rule pVar_fv_mem)
  have fvn: "FV_tra (Pred STR '''' ts) = set ?xs" by simp
  show ?thesis
  proof
    assume a: "length t = length ?xs \<and> ((p, ptsubst ?xs ts t), i) \<in> FC"
    hence lt: "length t = length ?xs" and mem: "((p, ptsubst ?xs ts t), i) \<in> FC"
      by simp_all
    define f0 where "f0 = (\<lambda>x. if x \<in> set ?xs then Some (t ! index ?xs x) else None)"
    have dom0: "dom f0 = set ?xs" unfolding f0_def dom_def by auto
    have vx0: "the (f0 x) = t ! index ?xs x" if "Formula.Var x \<in> set ts" for x
      using fvs[OF that] by (simp add: f0_def)
    have ev0: "map (eval_trm f0) ts = ptsubst ?xs ts t"
      by (rule ptsubst_eval_gen[OF wf vx0])
    have mne: "Monitor.match ts (ptsubst ?xs ts t) \<noteq> None"
    proof
      assume n: "Monitor.match ts (ptsubst ?xs ts t) = None"
      from match_NoneD[OF n wfd]
      consider "length ts \<noteq> length (ptsubst ?xs ts t)"
        | "\<forall>f. FV_tra (Pred STR '''' ts) \<subseteq> dom f \<longrightarrow> map (eval_trm f) ts \<noteq> ptsubst ?xs ts t"
        by blast
      thus False
      proof cases
        case 1 thus False by simp
      next
        case 2
        have "FV_tra (Pred STR '''' ts) \<subseteq> dom f0" unfolding fvn dom0 by simp
        thus False using 2 ev0 by blast
      qed
    qed
    then obtain f where mf: "Monitor.match ts (ptsubst ?xs ts t) = Some f" by blast
    have evf: "map (eval_trm f) ts = ptsubst ?xs ts t"
      using match_SomeD[OF mf wfd] by simp
    have tf: "map (the \<circ> f) ?xs = t"
    proof (rule nth_equalityI)
      show "length (map (the \<circ> f) ?xs) = length t" using lt by simp
      fix q assume "q < length (map (the \<circ> f) ?xs)"
      hence q: "q < length ?xs" by simp
      have xm: "?xs ! q \<in> set ?xs" using q by (rule nth_mem)
      have vm: "Formula.Var (?xs ! q) \<in> set ts" by (rule pfv_Var_mem[OF wf xm])
      then obtain p' where p': "p' < length ts" and tsp: "ts ! p' = Formula.Var (?xs ! q)"
        by (auto simp: in_set_conv_nth)
      have "map (eval_trm f) ts ! p' = ptsubst ?xs ts t ! p'" using evf by simp
      hence "the (f (?xs ! q)) = t ! index ?xs (?xs ! q)"
        using p' tsp by (simp add: ptsubst_nth)
      thus "map (the \<circ> f) ?xs ! q = t ! q"
        using q index_nth_id[OF distinct_fv_ptra q] by simp
    qed
    show "\<exists>w f. ((p, w), i) \<in> FC \<and> Monitor.match ts w = Some f
            \<and> t = map (the \<circ> f) ?xs"
      using mem mf tf by (intro exI[of _ "ptsubst ?xs ts t"]) auto
  next
    assume "\<exists>w f. ((p, w), i) \<in> FC \<and> Monitor.match ts w = Some f
              \<and> t = map (the \<circ> f) ?xs"
    then obtain w f where memw: "((p, w), i) \<in> FC"
      and mf: "Monitor.match ts w = Some f" and te: "t = map (the \<circ> f) ?xs" by blast
    have evf: "map (eval_trm f) ts = w" using match_SomeD[OF mf wfd] by simp
    have lt: "length t = length ?xs" using te by simp
    have vxf: "the (f x) = t ! index ?xs x" if v: "Formula.Var x \<in> set ts" for x
    proof -
      have x: "x \<in> set ?xs" by (rule fvs[OF v])
      have il: "index ?xs x < length ?xs" using x by (simp add: index_less_size_conv)
      have "t ! index ?xs x = the (f (?xs ! index ?xs x))" using te il by simp
      thus ?thesis using x by simp
    qed
    have "map (eval_trm f) ts = ptsubst ?xs ts t" by (rule ptsubst_eval_gen[OF wf vxf])
    hence "w = ptsubst ?xs ts t" using evf by simp
    thus "length t = length ?xs \<and> ((p, ptsubst ?xs ts t), i) \<in> FC"
      using memw lt by simp
  qed
qed

text \<open>The pull-back of ANY set of facts, read through the substitution: a node pair is in it
  exactly when its tuple has the node's arity and its substituted fact is in the set.\<close>

lemma ppre_tsubst:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "ppre p ts A = {(u, i). length u = length (fv_ptra (PPred p ts)) \<and>
                          ((p, ptsubst (fv_ptra (PPred p ts)) ts u), i) \<in> A}"
  using ppred_match_tsubst[OF wf, of _ p _ A] unfolding ppre_def by blast

subsection \<open>The diagram (decision C6)\<close>

text \<open>A node tests one column of the tuple: a value map to sub-diagrams plus a default branch,
  which is exact for every value the map does not list.  A leaf is a run set of time-points
  (with an optional open tail, decision D03a).  A node whose column lies beyond the tuple takes
  its default, so membership is total without a well-formedness side condition.  Columns are
  keys, not depths: a test may be skipped (level skipping) and the same column may be tested
  twice on a path (a repeated variable).\<close>

datatype 'a cdd = CLeaf runs | CNode nat "('a \<times> 'a cdd) list" "'a cdd"

lemma cdd_branch_size: "(v, b) \<in> set bs \<Longrightarrow> size b < size (CNode c bs d)"
  by (induct bs) auto

lemma cdd_mem_size:
  "(v, b) \<in> set bs \<Longrightarrow> size b < Suc (size_list (size_prod (\<lambda>x. 0) size) bs + size d)"
  by (induct bs) auto

lemma cdd_map_of_size:
  "map_of bs v = Some b \<Longrightarrow> size b < Suc (size_list (size_prod (\<lambda>x. 0) size) bs + size d)"
  by (induct bs) (auto split: if_splits)

function cmem :: "'a cdd \<Rightarrow> 'a list \<Rightarrow> nat \<Rightarrow> bool" where
  "cmem (CLeaf r) u i = (i \<in> runs_set r)"
| "cmem (CNode c bs d) u i = (if c < length u
      then (case map_of bs (u ! c) of Some b \<Rightarrow> cmem b u i | None \<Rightarrow> cmem d u i)
      else cmem d u i)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(C, u, i). size C)") (auto dest: cdd_map_of_size)

definition csem :: "nat \<Rightarrow> 'a cdd \<Rightarrow> ('a list \<times> nat) set" where
  "csem n C = {(u, i). length u = n \<and> cmem C u i}"

lemma map_of_map_snd: "map_of (map (\<lambda>p. (fst p, g (snd p))) bs) v = map_option g (map_of bs v)"
  by (induct bs) auto

subsection \<open>The preimage under a predicate pattern\<close>

text \<open>The input diagram tests ARGUMENT positions.  Pulling it back along the pattern
  @{term ts} with free-variable list @{term xs}: a constant argument selects its branch (or the
  default), a variable argument becomes a test of the variable's node column, and an argument
  beyond the pattern takes the default.  A repeated variable becomes two tests of the same
  column, which is "descend both positions with one value".\<close>

function cpull :: "Formula.trm list \<Rightarrow> nat list \<Rightarrow> event_data cdd \<Rightarrow> event_data cdd" where
  "cpull ts xs (CLeaf r) = CLeaf r"
| "cpull ts xs (CNode j bs d) = (if j < length ts then
      (case ts ! j of
         Formula.Const c \<Rightarrow> (case map_of bs c of Some b \<Rightarrow> cpull ts xs b | None \<Rightarrow> cpull ts xs d)
       | Formula.Var x \<Rightarrow> CNode (index xs x) (map (\<lambda>p. (fst p, cpull ts xs (snd p))) bs) (cpull ts xs d)
       | _ \<Rightarrow> cpull ts xs d)
    else cpull ts xs d)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(ts, xs, C). size C)")
     (auto dest: cdd_map_of_size cdd_mem_size)

lemma cmem_cpull:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
      and xs: "\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set xs"
      and lu: "length u = length xs"
  shows "cmem (cpull ts xs C) u i \<longleftrightarrow> cmem C (ptsubst xs ts u) i"
  using wf xs lu
proof (induct ts xs C rule: cpull.induct)
  case (1 ts xs r)
  then show ?case by simp
next
  case (2 ts xs j bs d)
  note ih = "2.hyps" and pr = "2.prems"
  let ?w = "ptsubst xs ts u"
  show ?case
  proof (cases "j < length ts")
    case False
    thus ?thesis using ih(13)[OF False pr] by simp
  next
    case True
    have "Formula.is_Const (ts ! j) \<or> Formula.is_Var (ts ! j)" using pr(1) True by simp
    then consider (C) c where "ts ! j = Formula.Const c" | (V) x where "ts ! j = Formula.Var x"
      by (auto simp: trm.is_Const_def trm.is_Var_def)
    thus ?thesis
    proof cases
      case (C c)
      note c = C
      have wj: "?w ! j = c" using True c by (simp add: ptsubst_nth)
      show ?thesis
      proof (cases "map_of bs c")
        case None
        thus ?thesis using ih(3)[OF True c None pr] True c wj by simp
      next
        case (Some b)
        thus ?thesis using ih(4)[OF True c Some pr] True c wj by simp
      qed
    next
      case (V x)
      note x = V
      have xm: "x \<in> set xs" using pr(2)[of x] True x nth_mem[OF True] by simp
      have k: "index xs x < length u" using xm pr(3) by (simp add: index_less_size_conv)
      have wj: "?w ! j = u ! index xs x" using True x by (simp add: ptsubst_nth)
      show ?thesis
      proof (cases "map_of bs (u ! index xs x)")
        case None
        thus ?thesis using ih(2)[OF True x pr] True x wj k by (simp add: map_of_map_snd)
      next
        case (Some b)
        hence bm: "(u ! index xs x, b) \<in> set bs" by (rule map_of_SomeD)
        show ?thesis using ih(1)[OF True x bm pr] Some True x wj k by (simp add: map_of_map_snd)
      qed
    qed
  qed
qed

subsection \<open>The fact diagram (decision L3)\<close>

text \<open>Input claims settle FACTS.  Two levels sit above the argument columns, the predicate
  name and then the arity, each a value map plus a default; below them a diagram over the
  argument positions.\<close>

type_synonym 'a acdd = "(nat \<times> 'a cdd) list \<times> 'a cdd"
type_synonym 'a fcdd = "(Formula.name \<times> 'a acdd) list \<times> 'a acdd"

definition alook :: "'a acdd \<Rightarrow> nat \<Rightarrow> 'a cdd" where
  "alook A m = (case map_of (fst A) m of Some C \<Rightarrow> C | None \<Rightarrow> snd A)"

definition flook :: "'a fcdd \<Rightarrow> Formula.name \<Rightarrow> 'a acdd" where
  "flook F p = (case map_of (fst F) p of Some A \<Rightarrow> A | None \<Rightarrow> snd F)"

definition frestrict :: "'a fcdd \<Rightarrow> Formula.name \<Rightarrow> nat \<Rightarrow> 'a cdd" where
  "frestrict F p m = alook (flook F p) m"

definition fsem :: "'a fcdd \<Rightarrow> ((Formula.name \<times> 'a list) \<times> nat) set" where
  "fsem F = {((p, w), i). cmem (frestrict F p (length w)) w i}"

text \<open>The predicate leaf's claim, computed on the representation: restrict the fact diagram to
  the predicate's name and arity, then pull it back along the pattern.  The result denotes the
  pull-back @{const ppre} of the claimed facts exactly.\<close>

theorem ppre_fsem:
  assumes wf: "wf_ptra (PPred p ts)"
  shows "ppre p ts (fsem F) = csem (length (fv_ptra (PPred p ts)))
           (cpull ts (fv_ptra (PPred p ts)) (frestrict F p (length ts)))"
proof -
  have wf': "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm" using wf by simp
  note pull = cmem_cpull[OF wf' pVar_fv_mem[of _ ts p]]
  show ?thesis
    unfolding ppre_tsubst[OF wf'] csem_def fsem_def
    using pull by auto
qed

subsection \<open>The diagram as the executable carrier (decision D17)\<close>

text \<open>The two abstract carriers get the diagram as their code representation.  A pair claim
  records its arity, because a diagram's denotation is cut to the tuples of that length.  Each
  carrier operation used by a station receives a code equation on these constructors; the
  station definitions and proofs never mention them.\<close>

lift_definition FCl :: "'a fcdd \<Rightarrow> 'a fclaim" is fsem .

lift_definition PC :: "nat \<Rightarrow> event_data cdd \<Rightarrow> pclaim" is csem .

code_datatype FCl

code_datatype PC

lemma pc_empty_code [code]: "pc_empty = PC 0 (CLeaf runs_empty)"
  by (simp add: pcset_inject[symmetric] PC.rep_eq csem_def)

lemma pc_pre_code [code]:
  "pc_pre p ts (FCl F) = (if \<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t
     then PC (length (fv_ptra (PPred p ts))) (cpull ts (fv_ptra (PPred p ts)) (frestrict F p (length ts)))
     else Code.abort STR ''pc_pre: argument neither variable nor constant'' (\<lambda>_. pc_pre p ts (FCl F)))"
proof (cases "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t")
  case True
  have wf: "wf_ptra (PPred p ts)" using True by auto
  show ?thesis using True ppre_fsem[OF wf, of F]
    by (simp add: pcset_inject[symmetric] PC.rep_eq FCl.rep_eq del: fv_ptra_simps)
next
  case False
  thus ?thesis by auto
qed

text \<open>A single tuple at a single time-point is one path that tests every column in order; every
  default is empty.\<close>

fun cpath :: "nat \<Rightarrow> 'a list \<Rightarrow> runs \<Rightarrow> 'a cdd" where
  "cpath k [] r = CLeaf r"
| "cpath k (v # vs) r = CNode k [(v, cpath (Suc k) vs r)] (CLeaf runs_empty)"

lemma cmem_cpath:
  "length u = k + length vs \<Longrightarrow> cmem (cpath k vs r) u i \<longleftrightarrow> drop k u = vs \<and> i \<in> runs_set r"
proof (induct vs arbitrary: k)
  case Nil thus ?case by simp
next
  case (Cons v vs)
  have k: "k < length u" using Cons.prems by simp
  have d: "drop k u = u ! k # drop (Suc k) u" using k by (simp add: Cons_nth_drop_Suc)
  show ?case using Cons.hyps[of "Suc k"] Cons.prems k by (auto simp: d)
qed

lemma csem_cpath_single:
  "csem (length u) (cpath 0 u (runs_ins i (Suc i) runs_empty)) = {(u, i)}"
  by (auto simp: csem_def cmem_cpath dest: arg_cong[of _ _ length])

lemma pc_new_code [code]:
  "pc_new p ts w i = (case Monitor.match ts w of None \<Rightarrow> pc_empty
     | Some f \<Rightarrow> PC (length (fv_ptra (PPred p ts)))
                  (cpath 0 (map (the \<circ> f) (fv_ptra (PPred p ts))) (runs_ins i (Suc i) runs_empty)))"
proof (cases "Monitor.match ts w")
  case None
  thus ?thesis by (simp add: pcset_inject[symmetric] pred_new_def pmatch_def)
next
  case (Some f)
  let ?u = "map (the \<circ> f) (fv_ptra (PPred p ts))"
  have "pred_new p ts w i = {(?u, i)}" using Some by (simp add: pred_new_def pmatch_def del: fv_ptra_simps)
  moreover have "csem (length (fv_ptra (PPred p ts))) (cpath 0 ?u (runs_ins i (Suc i) runs_empty)) = {(?u, i)}"
    using csem_cpath_single[of ?u i] by simp
  ultimately show ?thesis using Some
    by (simp add: pcset_inject[symmetric] PC.rep_eq del: fv_ptra_simps)
qed

subsection \<open>Leafwise combination by grafting\<close>

text \<open>Every tuple reaches exactly one leaf, and membership asks that leaf.  Grafting the
  second diagram under every leaf of the first makes each tuple reach a pair of leaves, which is
  combined by a run-set operation.  This is exact for every column order, repeated tests
  included; the ordered apply on the canonical form is a later refinement step (decision D38).\<close>

function cleaf :: "'a cdd \<Rightarrow> 'a list \<Rightarrow> runs" where
  "cleaf (CLeaf r) u = r"
| "cleaf (CNode c bs d) u = (if c < length u
      then (case map_of bs (u ! c) of Some b \<Rightarrow> cleaf b u | None \<Rightarrow> cleaf d u)
      else cleaf d u)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(C, u). size C)") (auto dest: cdd_map_of_size)

lemma cmem_cleaf: "cmem C u i \<longleftrightarrow> i \<in> runs_set (cleaf C u)"
  by (induct C u rule: cleaf.induct) (auto split: option.splits)

function cbind :: "(runs \<Rightarrow> 'a cdd) \<Rightarrow> 'a cdd \<Rightarrow> 'a cdd" where
  "cbind k (CLeaf r) = k r"
| "cbind k (CNode c bs d) = CNode c (map (\<lambda>p. (fst p, cbind k (snd p))) bs) (cbind k d)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(k, C). size C)") (auto dest: cdd_mem_size)

lemma cleaf_cbind: "cleaf (cbind k C) u = cleaf (k (cleaf C u)) u"
proof (induct k C rule: cbind.induct)
  case (1 k r) thus ?case by simp
next
  case (2 k c bs d)
  show ?case
  proof (cases "c < length u")
    case True
    show ?thesis
    proof (cases "map_of bs (u ! c)")
      case None thus ?thesis using True 2 by (simp add: map_of_map_snd)
    next
      case (Some b)
      hence "(u ! c, b) \<in> set bs" by (rule map_of_SomeD)
      thus ?thesis using True Some 2(1)[of "(u ! c, b)"] by (simp add: map_of_map_snd)
    qed
  next
    case False thus ?thesis using 2 by simp
  qed
qed

definition capply :: "(runs \<Rightarrow> runs \<Rightarrow> runs) \<Rightarrow> 'a cdd \<Rightarrow> 'a cdd \<Rightarrow> 'a cdd" where
  "capply f C1 C2 = cbind (\<lambda>r. cbind (\<lambda>r'. CLeaf (f r r')) C2) C1"

lemma cleaf_capply: "cleaf (capply f C1 C2) u = f (cleaf C1 u) (cleaf C2 u)"
  by (simp add: capply_def cleaf_cbind)

lemma csem_union: "csem n (capply runs_union C1 C2) = csem n C1 \<union> csem n C2"
  by (auto simp: csem_def cmem_cleaf cleaf_capply)

lemma csem_minus: "csem n (capply runs_minus C1 C2) = csem n C1 - csem n C2"
  by (auto simp: csem_def cmem_cleaf cleaf_capply)

text \<open>A diagram with only empty leaves denotes nothing, at every arity.\<close>

function cnull :: "'a cdd \<Rightarrow> bool" where
  "cnull (CLeaf r) = runs_null r"
| "cnull (CNode c bs d) = (list_all (\<lambda>p. cnull (snd p)) bs \<and> cnull d)"
  by pat_completeness auto
termination
  by (relation "measure size") (auto dest: cdd_mem_size)

lemma cnull_cleaf: "cnull C \<Longrightarrow> runs_set (cleaf C u) = {}"
proof (induct C u rule: cleaf.induct)
  case (1 r u) thus ?case by (simp add: runs_null_iff)
next
  case (2 c bs d u)
  have nb: "cnull b" if "map_of bs v = Some b" for v b
    using "2.prems" map_of_SomeD[OF that] by (auto simp: list_all_iff)
  show ?case using 2 nb by (auto split: option.splits)
qed

lemma csem_cnull: "cnull C \<Longrightarrow> csem n C = {}"
  by (auto simp: csem_def cmem_cleaf dest: cnull_cleaf)

lemma pc_union_code [code]:
  "pc_union (PC n C1) (PC m C2) = (if n = m then PC n (capply runs_union C1 C2)
     else if cnull C1 then PC m C2 else if cnull C2 then PC n C1
     else Code.abort STR ''pc_union: arities differ'' (\<lambda>_. pc_union (PC n C1) (PC m C2)))"
  by (auto simp: pcset_inject[symmetric] PC.rep_eq csem_union csem_cnull)

lemma pc_minus_code [code]:
  "pc_minus (PC n C1) (PC m C2) = (if n = m then PC n (capply runs_minus C1 C2) else PC n C1)"
proof (cases "n = m")
  case True thus ?thesis by (simp add: pcset_inject[symmetric] PC.rep_eq csem_minus)
next
  case False thus ?thesis by (auto simp: pcset_inject[symmetric] PC.rep_eq csem_def)
qed

end
