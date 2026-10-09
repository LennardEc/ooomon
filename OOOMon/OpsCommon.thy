(*  Shared operator infrastructure for the range-token correctness proofs.

    Everything here is used by more than one operator: the announced-set lemmas, the completion
    predicate, the ooomon congruence behind every spec-level verdict law, and the buffer/JOIN
    helpers behind the two binary operators.  Each operator then lives in its own theory
    (FilterEq, ExtendEq, ..., Join, AntiJoin) importing this one.
*)

theory OpsCommon
  imports Spec
begin

section \<open>The completion obligation and the announced-set lemmas\<close>

section \<open>The obligation, split out\<close>

definition completion_ok ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow>
   event_data output list \<Rightarrow> tra \<Rightarrow> bool" where
  "completion_ok \<pi> \<pi>' out \<phi> \<longleftrightarrow> announced out = compl_set \<pi>' \<phi> - compl_set \<pi> \<phi>"


text \<open>Verdict outputs announce nothing: a fact decides no time-point.\<close>

lemma announced_map_Val [simp]: "announced (map (oVal i) xs) = {}"
  by (induct xs) auto


text \<open>A batch of released verdicts announces nothing, so an operator that both releases and
  claims in the same step announces exactly its claim.\<close>

lemma announced_concat_map_Val [simp]:
  "announced (concat (map (\<lambda>i. map (oVal i) (f i)) is)) = {}"
  by (induct "is") auto

section \<open>The ooomon congruence (behind every spec-level verdict law)\<close>

lemma ooomon_cong: 
  "\<forall>x \<in> FV_tra \<alpha>. v ! x = v' ! x \<Longrightarrow>
  ooomon \<pi> v i \<alpha> = ooomon \<pi> v' i \<alpha>"
proof (induct \<alpha> arbitrary: v v' i)
  case (Pred r ts)
  have "map (Formula.eval_trm v) ts = map (Formula.eval_trm v') ts"
    using Pred by (intro list.map_cong0 Formula.eval_trm_fv_cong) auto
  then show ?case by (simp del: map_eq_conv)
next
  case (Equality t1 t2)
  have "Formula.eval_trm v t1 = Formula.eval_trm v' t1" "Formula.eval_trm v t2 = Formula.eval_trm v' t2"
    using Equality by (auto intro!: Formula.eval_trm_fv_cong)
  then show ?case by simp
next
  case (ExtendEq \<alpha> x t)
  have "Formula.eval_trm v t = Formula.eval_trm v' t" "v ! x = v' ! x"
    using ExtendEq.prems by (auto intro!: Formula.eval_trm_fv_cong)
  moreover have "ooomon \<pi> v i \<alpha> = ooomon \<pi> v' i \<alpha>"
    using ExtendEq.prems by (intro ExtendEq.hyps) auto
  ultimately show ?case by simp
next
  case (FilterEq \<alpha> neg t1 t2)
  have "Formula.eval_trm v t1 = Formula.eval_trm v' t1" "Formula.eval_trm v t2 = Formula.eval_trm v' t2"
    using FilterEq.prems by (auto intro!: Formula.eval_trm_fv_cong)
  moreover have "ooomon \<pi> v i \<alpha> = ooomon \<pi> v' i \<alpha>"
    using FilterEq.prems by (intro FilterEq.hyps) auto
  ultimately show ?case by simp
next
  case (Union \<alpha> \<beta>)
  have "ooomon \<pi> v j \<alpha> = ooomon \<pi> v' j \<alpha>" "ooomon \<pi> v j \<beta> = ooomon \<pi> v' j \<beta>" for j
    using Union.prems by (intro Union.hyps; auto)+
  then show ?case by simp
next
  case (Join \<alpha> \<beta>)
  have "ooomon \<pi> v j \<alpha> = ooomon \<pi> v' j \<alpha>" "ooomon \<pi> v j \<beta> = ooomon \<pi> v' j \<beta>" for j
    using Join.prems by (intro Join.hyps; auto)+
  then show ?case by simp
next
  case (AntiJoin \<alpha> \<beta>)
  have "ooomon \<pi> v j \<alpha> = ooomon \<pi> v' j \<alpha>" "ooomon \<pi> v j \<beta> = ooomon \<pi> v' j \<beta>" for j
    using AntiJoin.prems by (intro AntiJoin.hyps; auto)+
  then show ?case by simp
next
  case (Exists \<alpha>)
  have "ooomon \<pi> (z # v) j \<alpha> = ooomon \<pi> (z # v') j \<alpha>" for z j
    using Exists.prems by (intro Exists.hyps) (auto simp: Ball_def fvi_Suc nth_Cons split: nat.splits)
  then show ?case by simp
next
  case (Prev I \<beta>)
  have "ooomon \<pi> v j \<beta> = ooomon \<pi> v' j \<beta>" for j
    using Prev.prems by (intro Prev.hyps) auto
  then show ?case by (simp split: nat.splits)
next
  case (Next I \<beta>)
  have "ooomon \<pi> v j \<beta> = ooomon \<pi> v' j \<beta>" for j
    using Next.prems by (intro Next.hyps) auto
  then show ?case by simp
next
  case (Since \<alpha> I \<beta>)
  have "ooomon \<pi> v j \<alpha> = ooomon \<pi> v' j \<alpha>" "ooomon \<pi> v j \<beta> = ooomon \<pi> v' j \<beta>" for j
    using Since.prems by (intro Since.hyps; auto)+
  then show ?case by simp
next
  case (Until \<alpha> I \<beta>)
  have "ooomon \<pi> v j \<alpha> = ooomon \<pi> v' j \<alpha>" "ooomon \<pi> v j \<beta> = ooomon \<pi> v' j \<beta>" for j
    using Until.prems by (intro Until.hyps; auto)+
  then show ?case by simp
next
  case (NegSince \<alpha> I \<beta>)
  have "ooomon \<pi> v j \<alpha> = ooomon \<pi> v' j \<alpha>" "ooomon \<pi> v j \<beta> = ooomon \<pi> v' j \<beta>" for j
    using NegSince.prems by (intro NegSince.hyps; auto)+
  then show ?case by simp
next
  case (NegUntil \<alpha> I \<beta>)
  have "ooomon \<pi> v j \<alpha> = ooomon \<pi> v' j \<alpha>" "ooomon \<pi> v j \<beta> = ooomon \<pi> v' j \<beta>" for j
    using NegUntil.prems by (intro NegUntil.hyps; auto)+
  then show ?case by simp
qed

section \<open>From the implementation's partial environments to valuation lists\<close>

text \<open>The specification evaluates over valuation lists, as \<^const>\<open>Formula.sat\<close> does; the
  operators build tuples from partial environments (\<^const>\<open>Monitor.match\<close>, map updates).  A
  total environment read off a list evaluates like the list, and a partial environment is read
  back into a list that agrees with it on any given variables.\<close>

lemma mem_oooverdicts: "(u, i) \<in> oooverdicts \<pi> \<alpha> \<longleftrightarrow> (\<exists>v. map ((!) v) (fv_tra \<alpha>) = u \<and> ooomon \<pi> v i \<alpha>)"
  unfolding oooverdicts_def by blast

lemma eval_trm_Some_nth[simp]: "eval_trm (Some \<circ> (!) v) t = Formula.eval_trm v t"
  by (induct t) auto

lemma eval_trm_nth: "\<forall>x\<in>Formula.fv_trm t. v ! x = the (f x) \<Longrightarrow> Formula.eval_trm v t = eval_trm f t"
  by (induct t) auto

definition lval :: "(nat \<rightharpoonup> 'a) \<Rightarrow> nat list \<Rightarrow> 'a list" where
  "lval f xs = map (the \<circ> f) [0..<Suc (Max (insert 0 (set xs)))]"

lemma nth_lval[simp]: "x \<in> set xs \<Longrightarrow> lval f xs ! x = the (f x)"
proof -
  assume "x \<in> set xs"
  then have "x < Suc (Max (insert 0 (set xs)))" by (simp add: less_Suc_eq_le)
  then show ?thesis unfolding lval_def by (simp del: upt_Suc)
qed

lemma map_nth_lval[simp]: "set ys \<subseteq> set xs \<Longrightarrow> map ((!) (lval f xs)) ys = map (the \<circ> f) ys"
  by auto

text \<open>Every tuple over distinct variables is the projection of some valuation list.\<close>

lemma tuple_lval: "distinct xs \<Longrightarrow> length xs = length u \<Longrightarrow> map ((!) (lval [xs [\<mapsto>] u] xs)) xs = u"
  by (simp add: map_upds_map_same)

text \<open>A tuple projected from a valuation list, read back into an environment, recovers the
  list on its variables, and evaluates a term over them like the list.\<close>

lemma recon_nth: "a \<in> set xs \<Longrightarrow> (Map.empty(xs [\<mapsto>] map ((!) v) xs)) a = Some (v ! a)"
  by (auto simp: map_upds_map_conv restrict_map_def)

lemma eval_trm_tuple_nth:
  assumes "Formula.fv_trm t \<subseteq> set attrs"
  shows "eval_trm (Map.empty(attrs [\<mapsto>] map ((!) v) attrs)) t = Formula.eval_trm v t"
proof -
  have "eval_trm (Map.empty(attrs [\<mapsto>] map ((!) v) attrs)) t = eval_trm (Some \<circ> (!) v) t"
    using assms by (intro eval_trm_cong) (auto simp: map_upds_map_conv restrict_map_def)
  then show ?thesis by simp
qed

section \<open>A settling claim announces no verdicts\<close>

lemma no_oVal_settle_set: "{(u, j). oVal j u \<in> set (settle J)} = {}"
  by simp

section \<open>State\<close>

text \<open>\<^item> \<open>dn k\<close> the time-points channel \<open>k\<close> has declared decided,
      \<^item> \<open>bufs k\<close> the tuples seen on channel \<open>k\<close>, per time-point.
  The alpha buffer holds exactly the tuples whose verdict is still pending, i.e. those at
  time-points not yet decided by beta.\<close>

type_synonym 'a bufs = "2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)"

definition buf_at :: "'a bufs \<Rightarrow> 2 \<Rightarrow> tp \<Rightarrow> 'a list list" where
  "buf_at bufs k i = (case bufs k i of Some vs \<Rightarrow> vs | None \<Rightarrow> [])"

definition buf_add :: "2 \<Rightarrow> tp \<Rightarrow> 'a list \<Rightarrow> 'a bufs \<Rightarrow> 'a bufs" where
  "buf_add k i v bufs = bufs(k := (bufs k)(i \<mapsto> v # buf_at bufs k i))"

definition buf_clear :: "2 \<Rightarrow> tp \<Rightarrow> 'a bufs \<Rightarrow> 'a bufs" where
  "buf_clear k i bufs = bufs(k := (bufs k)(i := None))"

section \<open>Buffered-tuple sets and the dedup history\<close>

definition emitted :: "(tp \<rightharpoonup> event_data list set) \<Rightarrow> (event_data list \<times> tp) set" where
  "emitted bufs = {(w, j). w \<in> (case bufs j of Some s \<Rightarrow> s | None \<Rightarrow> {})}"

definition buf_set :: "'a bufs \<Rightarrow> 2 \<Rightarrow> ('a list \<times> tp) set" where
  "buf_set bufs k = {(v, i). v \<in> set (buf_at bufs k i)}"

lemma buf_at_mem: "(w \<in> set (buf_at bufs k i)) = ((w, i) \<in> buf_set bufs k)"
  by (simp add: buf_set_def)

lemma buf_set_add_same: "buf_set (buf_add k i v bufs) k = insert (v, i) (buf_set bufs k)"
  by (auto simp: buf_set_def buf_add_def buf_at_def split: if_splits option.splits)

lemma buf_set_add_other: "k \<noteq> k' \<Longrightarrow> buf_set (buf_add k i v bufs) k' = buf_set bufs k'"
  by (auto simp: buf_set_def buf_add_def buf_at_def)

text \<open>Clearing a time-point drops exactly the entries there and touches nothing else.  This is
  the collection step of the binary operators: a channel's entries at a time-point are dropped
  once the OTHER channel has settled it, since nothing can pair with them any more.\<close>

lemma buf_at_clear:
  "buf_at (buf_clear k i bufs) k' j = (if k = k' \<and> i = j then [] else buf_at bufs k' j)"
  by (simp add: buf_clear_def buf_at_def)

lemma buf_set_clear:
  "buf_set (buf_clear k c bufs) k'
   = (if k = k' then {(v, i) \<in> buf_set bufs k'. i \<notin> {c}} else buf_set bufs k')"
  by (auto simp: buf_set_def buf_at_clear)

text \<open>Adding one tuple to one time-point's dedup entry adds exactly that pair to the emitted
  history.  Proved once, deterministically, because the naive route (\<open>auto\<close> with both
  \<open>option.splits\<close> and \<open>if_splits\<close> over a set comprehension on an option-valued map)
  does not terminate: the two split rules feed each other.\<close>

lemma emitted_upd:
  "emitted (X(i \<mapsto> insert w (case X i of Some s \<Rightarrow> s | None \<Rightarrow> {})))
   = insert (w, i) (emitted X)"
proof (intro equalityI subsetI)
  fix p
  assume "p \<in> emitted (X(i \<mapsto> insert w (case X i of Some s \<Rightarrow> s | None \<Rightarrow> {})))"
  then obtain u j where p: "p = (u, j)"
    and mem: "u \<in> (case (X(i \<mapsto> insert w (case X i of Some s \<Rightarrow> s | None \<Rightarrow> {}))) j of
                     Some s \<Rightarrow> s | None \<Rightarrow> {})"
    unfolding emitted_def by (cases p) auto
  show "p \<in> insert (w, i) (emitted X)"
  proof (cases "j = i")
    case True
    with mem have "u \<in> insert w (case X i of Some s \<Rightarrow> s | None \<Rightarrow> {})" by simp
    thus ?thesis unfolding p True emitted_def by (cases "u = w") auto
  next
    case False
    with mem have "u \<in> (case X j of Some s \<Rightarrow> s | None \<Rightarrow> {})" by simp
    thus ?thesis unfolding p emitted_def by simp
  qed
next
  fix p assume "p \<in> insert (w, i) (emitted X)"
  thus "p \<in> emitted (X(i \<mapsto> insert w (case X i of Some s \<Rightarrow> s | None \<Rightarrow> {})))"
  proof (rule insertE)
    assume "p = (w, i)"
    thus ?thesis unfolding emitted_def by simp
  next
    assume "p \<in> emitted X"
    then obtain u j where p: "p = (u, j)"
      and mem: "u \<in> (case X j of Some s \<Rightarrow> s | None \<Rightarrow> {})"
      unfolding emitted_def by (cases p) auto
    show ?thesis
    proof (cases "j = i")
      case True with mem show ?thesis unfolding p emitted_def by simp
    next
      case False with mem show ?thesis unfolding p emitted_def by simp
    qed
  qed
qed

lemma emitted_mem: "((u, j) \<in> emitted X) = (u \<in> (case X j of Some s \<Rightarrow> s | None \<Rightarrow> {}))"
  unfolding emitted_def by simp

section \<open>The abstract JOIN set and the tuple-level join\<close>

text \<open>The set-level join, the tuple-level join that computes it, and the buffer wrappers the
  operator runs.  All of it is pure combinatorics on attribute lists: no trace, no progress notion,
  no wire.  It lives here rather than in \<open>Join.thy\<close> because \<open>JOIN_single_L\<close>
  and \<open>JOIN_single_R\<close> below are proved from \<open>join_tuple_Some\<close>, and AntiJoin needs
  \<open>JOIN\<close> too.\<close>

fun join_keys where "join_keys kvs (x, c) s = (case_option None (\<lambda>v.
            case kvs x of None \<Rightarrow> Some (c # v) | Some d \<Rightarrow> if c = d then Some v else None) s)"

definition join_tuple :: "nat list \<Rightarrow> 'a list \<Rightarrow> nat list \<Rightarrow> 'a list \<Rightarrow> 'a list option" where
  "join_tuple a1 v1 a2 v2 =
     (let kvs = map_of (filter (\<lambda>(x, v). x \<in> set a2) (zip a1 v1));
          rhs = fold (join_keys kvs) (zip a2 v2) (Some [])
     in map_option (\<lambda>v. v1 @ rev v) rhs)"

definition join_with_buffer_lhs :: "nat list \<Rightarrow> 'a list list \<Rightarrow> nat list \<Rightarrow> 'a list \<Rightarrow> 'a list list" where 
  "join_with_buffer_lhs a1 vs a2 v2 = these (map (\<lambda>v1. join_tuple a1 v1 a2 v2) vs)"

definition join_with_buffer_rhs :: "nat list \<Rightarrow> 'a list \<Rightarrow> nat list \<Rightarrow> 'a list list \<Rightarrow> 'a list list" where 
  "join_with_buffer_rhs a1 v1 a2 vs = these (map (\<lambda>v2. join_tuple a1 v1 a2 v2) vs)"

definition JOIN :: "(2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "JOIN attrs A B = {(u, i). length u = length (sane_union (attrs 1) (attrs 2)) \<and>
    (\<exists>v w. (v, i) \<in> A \<and> (w, i) \<in> B \<and>
    Map.empty(attrs 1 [\<mapsto>] v) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 1)) \<and>
    Map.empty(attrs 2 [\<mapsto>] w) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 2)))}"

lemma join_with_buffer_Nil[simp]:
  "join_with_buffer_rhs a v b [] = []" "join_with_buffer_lhs a [] b v = []"
  by (auto simp: join_with_buffer_rhs_def join_with_buffer_lhs_def)

lemma join_tuple_id: "length a = length b \<Longrightarrow> distinct a \<Longrightarrow> 
  join_tuple a b [] [] = Some b" 
  by (induction a b rule: list_induct2) (auto simp: join_tuple_def)

lemma join_keys_None[simp]:  "fold (join_keys kvs) xys None = None"
  by (induct xys) auto

lemma fold_join_keys_cong: "xys = xys' \<Longrightarrow> acc = acc' \<Longrightarrow> \<forall>x \<in> fst ` set xys. m x = m' x \<Longrightarrow>
 fold (join_keys m) xys acc = fold (join_keys m') xys' acc'"
  by (induction xys arbitrary: xys' acc acc') (auto split: option.splits)

lemma map_of_filter_fst: "map_of (filter (\<lambda>(k, v). P k) l) x = (if P x then map_of l x else None)"
  by (induction l) auto

lemma map_upds_eq_map_of_zip:
  "distinct xs \<Longrightarrow> length xs = length ys \<Longrightarrow> [xs [\<mapsto>] ys] = map_of (zip xs ys)"
  by (simp add: map_upds_def distinct_map_of_rev)

lemma fold_join_keys_acc_append:
  "fold (join_keys m) xys (Some (zs @ zs'))
     = map_option (\<lambda>r. r @ zs') (fold (join_keys m) xys (Some zs))"
proof (induction xys arbitrary: zs)
  case Nil then show ?case by simp
next
  case (Cons xy xys) obtain x c where xy: "xy = (x, c)" by (cases xy)
  have "join_keys m (x, c) (Some (zs @ zs')) = map_option (\<lambda>r. r @ zs') (join_keys m (x, c) (Some zs))"
    by (auto split: option.splits if_splits)
  then show ?case using Cons.IH by (auto simp: xy split: option.splits) (metis append_Cons)
qed

lemma join_tuple_Cons: "length a = length v \<Longrightarrow> length xs = length ys \<Longrightarrow>
  distinct a \<Longrightarrow> distinct (x # xs) \<Longrightarrow>
  join_tuple a v (x # xs) (y # ys) = Some u \<longleftrightarrow>
  (x \<in> set a \<longrightarrow> [a [\<mapsto>] v] x = Some y) \<and>
  join_tuple (if x \<in> set a then a else a @ [x]) (if x \<in> set a then v else v @ [y]) xs ys = Some u"
proof -
  assume la: "length a = length v" and lxy: "length xs = length ys"
    and da: "distinct a" and dx: "distinct (x # xs)"
  from dx have xxs: "x \<notin> set xs" and dxs: "distinct xs" by auto
  define kvs where "kvs = map_of (filter (\<lambda>(z, vz). z \<in> set (x # xs)) (zip a v))"
  define kvst where "kvst = map_of (filter (\<lambda>(z, vz). z \<in> set xs) (zip a v))"
  have cong: "fold (join_keys kvs) (zip xs ys) acc = fold (join_keys kvst) (zip xs ys) acc" for acc
    by (rule fold_join_keys_cong[OF refl refl]) (auto simp: kvs_def kvst_def map_of_filter_fst dest: set_zip_leftD)
  have kvsx: "kvs x = [a [\<mapsto>] v] x" by (simp add: kvs_def map_of_filter_fst map_upds_eq_map_of_zip[OF da la])
  have dom: "([a [\<mapsto>] v] x = None) = (x \<notin> set a)"
  proof -
    have "dom [a [\<mapsto>] v] = set a" using la by simp
    then show ?thesis by blast
  qed
  have head: "join_keys kvs (x, y) (Some []) =
      (if x \<in> set a then (if [a [\<mapsto>] v] x = Some y then Some [] else None) else Some [y])"
    using dom by (auto simp: kvsx split: option.splits)
  have lhs: "join_tuple a v (x # xs) (y # ys)
      = map_option (\<lambda>r. v @ rev r) (fold (join_keys kvst) (zip xs ys) (join_keys kvs (x, y) (Some [])))"
    using kvs_def local.cong by (simp add: join_tuple_def Let_def kvs_def[symmetric] cong) 
  have rhs_kvs: "map_of (filter (\<lambda>(z, vz). z \<in> set xs)
        (zip (if x \<in> set a then a else a @ [x]) (if x \<in> set a then v else v @ [y]))) = kvst"
  proof (cases "x \<in> set a")
    case True then show ?thesis by (simp add: kvst_def)
  next
    case False
    have "zip (a @ [x]) (v @ [y]) = zip a v @ [(x, y)]" using la by simp
    then show ?thesis using xxs False by (simp add: kvst_def)
  qed
  have rhs: "join_tuple (if x \<in> set a then a else a @ [x]) (if x \<in> set a then v else v @ [y]) xs ys
      = map_option (\<lambda>r. (if x \<in> set a then v else v @ [y]) @ rev r)
          (fold (join_keys kvst) (zip xs ys) (Some []))"
    by (simp add: join_tuple_def Let_def rhs_kvs)
  show ?thesis
  proof (cases "x \<in> set a")
    case True
    have baseT: "join_tuple a v xs ys
        = map_option (\<lambda>r. v @ rev r) (fold (join_keys kvst) (zip xs ys) (Some []))"
      using rhs True by simp
    from True show ?thesis
      by (cases "[a [\<mapsto>] v] x = Some y") (simp_all add: lhs baseT head del: join_keys.simps)
  next
    case False
    have base: "join_tuple a v (x # xs) (y # ys)
        = map_option (\<lambda>r. v @ rev r) (fold (join_keys kvst) (zip xs ys) (Some [y]))"
      using False by (simp add: lhs head del: join_keys.simps)
    have rhsF: "join_tuple (a @ [x]) (v @ [y]) xs ys
        = map_option (\<lambda>r. (v @ [y]) @ rev r) (fold (join_keys kvst) (zip xs ys) (Some []))" using rhs False by simp
    from base have "join_tuple a v (x # xs) (y # ys) = join_tuple (a @ [x]) (v @ [y]) xs ys"
      by (simp add: rhsF fold_join_keys_acc_append[where zs="[]" and zs'="[y]", simplified] option.map_comp o_def)
    then show ?thesis using False by simp
  qed
qed

lemma map_upds_snoc:
  "length xs = length ys \<Longrightarrow> m(xs @ [x] [\<mapsto>] ys @ [y]) = (m(xs [\<mapsto>] ys))(x \<mapsto> y)"
  by (induction xs ys arbitrary: m rule: list_induct2) (auto)

lemma join_tuple_Some: "length a = length v
   \<Longrightarrow> length b = length w
   \<Longrightarrow> distinct a \<Longrightarrow> distinct b \<Longrightarrow>
  join_tuple a v b w = Some u \<longleftrightarrow>
  length u = length (sane_union a b) \<and>
  Map.empty(a [\<mapsto>] v) = (Map.empty(sane_union a b [\<mapsto>] u) |` set a) \<and>
  Map.empty(b [\<mapsto>] w) = (Map.empty(sane_union a b [\<mapsto>] u) |` set b)"
proof -
  assume la: "length a = length v" and lbw: "length b = length w"
    and da: "distinct a" and db: "distinct b"
  from lbw la da db show ?thesis
  proof (induction b w arbitrary: a v u rule: list_induct2)
    case Nil
    then show ?case by (auto simp: join_tuple_id sane_union_Cons map_upds_eqD)
  next
    case (Cons x xs y ys)
    from Cons.prems have la0: "length a = length v" and da0: "distinct a"
      and dxxs: "distinct (x # xs)" by auto
    from dxxs have xxs: "x \<notin> set xs" and dxs: "distinct xs" by auto
    define a' where "a' = (if x \<in> set a then a else a @ [x])"
    define v' where "v' = (if x \<in> set a then v else v @ [y])"
    define SU where "SU = sane_union a' xs"
    have la': "length a' = length v'" using la0 by (simp add: a'_def v'_def)
    have da': "distinct a'" using da0 by (simp add: a'_def)
    have su: "sane_union a (x # xs) = SU"
      unfolding SU_def a'_def by (rule sane_union_Cons[OF xxs dxs])
    have peel: "(join_tuple a v (x # xs) (y # ys) = Some u)
        = ((x \<in> set a \<longrightarrow> [a [\<mapsto>] v] x = Some y) \<and> join_tuple a' v' xs ys = Some u)"
      unfolding a'_def v'_def by (rule join_tuple_Cons[OF la0 Cons.hyps da0 dxxs])
    have IH: "(join_tuple a' v' xs ys = Some u)
        = (length u = length SU \<and> [a' [\<mapsto>] v'] = [SU [\<mapsto>] u] |` set a' \<and> [xs [\<mapsto>] ys] = [SU [\<mapsto>] u] |` set xs)"
      unfolding SU_def by (rule Cons.IH[OF la' da' dxs])
    have nx1: "[xs [\<mapsto>] ys] x = None" and nx2: "([SU [\<mapsto>] u] |` set xs) x = None"
      using xxs by (simp_all)
    have mapbC: "([x # xs [\<mapsto>] y # ys] = [SU [\<mapsto>] u] |` set (x # xs))
        = ([SU [\<mapsto>] u] x = Some y \<and> [xs [\<mapsto>] ys] = [SU [\<mapsto>] u] |` set xs)"
      unfolding list.set map_upds_Cons map_upds_twist[OF xxs] restrict_map_insert
      using nx1 nx2 by (metis fun_upd_same fun_upd_triv fun_upd_upd)
    show ?case
    proof (cases "x \<in> set a")
      case True
      then have a'a: "a' = a" "v' = v" by (simp_all add: a'_def v'_def)
      have keyx: "[a [\<mapsto>] v] = [SU [\<mapsto>] u] |` set a \<Longrightarrow> [SU [\<mapsto>] u] x = [a [\<mapsto>] v] x"
        using True by simp
      show ?thesis
        unfolding peel IH su a'a using keyx True using IH a'a(1,2) mapbC by auto
    next
      case False
      then have a'a: "a' = a @ [x]" "v' = v @ [y]" by (simp_all add: a'_def v'_def)
      have na1: "[a [\<mapsto>] v] x = None" and na2: "([SU [\<mapsto>] u] |` set a) x = None"
        using False by (simp_all)
      have seta: "set (a @ [x]) = insert x (set a)" by simp
      have mapaC: "([a @ [x] [\<mapsto>] v @ [y]] = [SU [\<mapsto>] u] |` set (a @ [x]))
          = ([SU [\<mapsto>] u] x = Some y \<and> [a [\<mapsto>] v] = [SU [\<mapsto>] u] |` set a)"
        unfolding seta map_upds_snoc[OF la0] restrict_map_insert
        using na1 na2 by auto (metis fun_upd_eqD fun_upd_triv fun_upd_upd)+
      note peel' = peel[unfolded a'a] and IH' = IH[unfolded a'a]
      show ?thesis
        unfolding peel' IH' su using False mapaC mapbC by linarith
    qed
  qed
qed

lemma set_join_with_buffer_rhs:
  "set (join_with_buffer_rhs a1 v1 a2 vs) = {u. \<exists>v2 \<in> set vs. join_tuple a1 v1 a2 v2 = Some u}"
  by (force simp: join_with_buffer_rhs_def in_these_eq image_iff)

lemma set_join_with_buffer_lhs:
  "set (join_with_buffer_lhs a1 vs a2 v2) = {u. \<exists>v1 \<in> set vs. join_tuple a1 v1 a2 v2 = Some u}"
  by (force simp: join_with_buffer_lhs_def in_these_eq image_iff)

lemma JOIN_empty[simp]: "JOIN attrs A {} = {}" "JOIN attrs {} B = {}"
  by (auto simp: JOIN_def)

lemma JOIN_insert[simp]:
  "NO_MATCH {} A \<Longrightarrow> JOIN attrs (insert x A) B = JOIN attrs {x} B \<union> JOIN attrs A B"
  "NO_MATCH {} B \<Longrightarrow> JOIN attrs A (insert x B) = JOIN attrs A {x} \<union> JOIN attrs A B"
  by (auto simp: JOIN_def)

lemma JOIN_union[simp]:
  "JOIN attrs (A \<union> B) C = JOIN attrs A C \<union> JOIN attrs B C"
  "JOIN attrs A (B \<union> C) = JOIN attrs A B \<union> JOIN attrs A C"
  by (auto simp: JOIN_def)

lemma JOIN_DiffL:
  assumes A: "\<forall>(v,i) \<in> A. length v = length (attrs 1)"
    and B: "\<forall>(v,i) \<in> B. length v = length (attrs 1)"
    and dist: "distinct (attrs 1)"
  shows "JOIN attrs (A - B) C = JOIN attrs A C - JOIN attrs B C"
proof -
  have key: "v = v'" if "(v, i) \<in> A" and "(v', i) \<in> B" and "[attrs 1 [\<mapsto>] v] = [attrs 1 [\<mapsto>] v']" for v v' i
  proof -
    have "length v = length (attrs 1)" using A that(1) by auto
    moreover have "length v' = length (attrs 1)" using B that(2) by auto
    ultimately show ?thesis using that(3) dist by (metis map_upds_eqD)
  qed
  have fwd: "(u, i) \<in> JOIN attrs A C - JOIN attrs B C" if uv: "(u, i) \<in> JOIN attrs (A - B) C" for u i
  proof -
    from uv obtain v w where
      len: "length u = length (sane_union (attrs 1) (attrs 2))"
      and vAB: "(v, i) \<in> A - B" and wC: "(w, i) \<in> C"
      and P1: "[attrs 1 [\<mapsto>] v] = [sane_union (attrs 1) (attrs 2) [\<mapsto>] u] |` set (attrs 1)"
      and P2: "[attrs 2 [\<mapsto>] w] = [sane_union (attrs 1) (attrs 2) [\<mapsto>] u] |` set (attrs 2)"
      unfolding JOIN_def by auto
    have inAC: "(u, i) \<in> JOIN attrs A C" using len vAB wC P1 P2 by (fastforce simp: JOIN_def)
    have "(u, i) \<notin> JOIN attrs B C"
    proof
      assume "(u, i) \<in> JOIN attrs B C"
      then obtain v' w' where vB: "(v', i) \<in> B"
        and P1': "[attrs 1 [\<mapsto>] v'] = [sane_union (attrs 1) (attrs 2) [\<mapsto>] u] |` set (attrs 1)"
        unfolding JOIN_def by auto
      have vA': "(v, i) \<in> A" using vAB by simp
      from P1 P1' have "[attrs 1 [\<mapsto>] v] = [attrs 1 [\<mapsto>] v']" by simp
      from key[OF vA' vB this] have "v = v'" .
      with vAB vB show False by auto
    qed with inAC show ?thesis by simp
  qed
  have bwd: "(u, i) \<in> JOIN attrs (A - B) C" if uv: "(u, i) \<in> JOIN attrs A C - JOIN attrs B C" for u i
  proof -
    from uv have inAC: "(u, i) \<in> JOIN attrs A C" and notBC: "(u, i) \<notin> JOIN attrs B C" by auto
    from inAC obtain v w where
      len: "length u = length (sane_union (attrs 1) (attrs 2))"
      and vA: "(v, i) \<in> A" and wC: "(w, i) \<in> C"
      and P1: "[attrs 1 [\<mapsto>] v] = [sane_union (attrs 1) (attrs 2) [\<mapsto>] u] |` set (attrs 1)"
      and P2: "[attrs 2 [\<mapsto>] w] = [sane_union (attrs 1) (attrs 2) [\<mapsto>] u] |` set (attrs 2)"
      unfolding JOIN_def by auto
    have "(v, i) \<notin> B"
    proof
      assume "(v, i) \<in> B" then have "(u, i) \<in> JOIN attrs B C" using len wC P1 P2 by (fastforce simp: JOIN_def)
      with notBC show False by simp
    qed
    with vA have "(v, i) \<in> A - B" by simp
    then show ?thesis using len wC P1 P2 by (fastforce simp: JOIN_def)
  qed show ?thesis
  proof (rule set_eqI)
    fix x show "(x \<in> JOIN attrs (A - B) C) = (x \<in> JOIN attrs A C - JOIN attrs B C)"
    proof (cases x)
      case (Pair u i) show ?thesis unfolding Pair using fwd[of u i] bwd[of u i] by blast
    qed
  qed
qed

lemma JOIN_DiffR:
  assumes A: "\<forall>(v,i) \<in> A. length v = length (attrs 2)"
    and B: "\<forall>(v,i) \<in> B. length v = length (attrs 2)"
    and dist: "distinct (attrs 2)"
  shows "JOIN attrs C (A - B) = JOIN attrs C A - JOIN attrs C B"
proof -
  have key: "w = w'" if "(w, i) \<in> A" and "(w', i) \<in> B" and "[attrs 2 [\<mapsto>] w] = [attrs 2 [\<mapsto>] w']" for w w' i
  proof -
    have "length w = length (attrs 2)" using A that(1) by auto
    moreover have "length w' = length (attrs 2)" using B that(2) by auto
    ultimately show ?thesis using that(3) dist by (metis map_upds_eqD)
  qed
  have fwd: "(u, i) \<in> JOIN attrs C A - JOIN attrs C B" if uv: "(u, i) \<in> JOIN attrs C (A - B)" for u i
  proof -
    from uv obtain v w where
      len: "length u = length (sane_union (attrs 1) (attrs 2))"
      and vC: "(v, i) \<in> C" and wAB: "(w, i) \<in> A - B"
      and P1: "[attrs 1 [\<mapsto>] v] = [sane_union (attrs 1) (attrs 2) [\<mapsto>] u] |` set (attrs 1)"
      and P2: "[attrs 2 [\<mapsto>] w] = [sane_union (attrs 1) (attrs 2) [\<mapsto>] u] |` set (attrs 2)"
      unfolding JOIN_def by auto
    have inCA: "(u, i) \<in> JOIN attrs C A" using len vC wAB P1 P2 by (fastforce simp: JOIN_def)
    have "(u, i) \<notin> JOIN attrs C B"
    proof
      assume "(u, i) \<in> JOIN attrs C B"
      then obtain v' w' where wB: "(w', i) \<in> B"
        and P2': "[attrs 2 [\<mapsto>] w'] = [sane_union (attrs 1) (attrs 2) [\<mapsto>] u] |` set (attrs 2)"
        unfolding JOIN_def by auto
      have wA': "(w, i) \<in> A" using wAB by simp
      from P2 P2' have "[attrs 2 [\<mapsto>] w] = [attrs 2 [\<mapsto>] w']" by simp
      from key[OF wA' wB this] have "w = w'" .
      with wAB wB show False by auto
    qed with inCA show ?thesis by simp
  qed
  have bwd: "(u, i) \<in> JOIN attrs C (A - B)"
    if uv: "(u, i) \<in> JOIN attrs C A - JOIN attrs C B" for u i
  proof -
    from uv have inCA: "(u, i) \<in> JOIN attrs C A" and notCB: "(u, i) \<notin> JOIN attrs C B" by auto
    from inCA obtain v w where
      len: "length u = length (sane_union (attrs 1) (attrs 2))"
      and vC: "(v, i) \<in> C" and wA: "(w, i) \<in> A"
      and P1: "[attrs 1 [\<mapsto>] v] = [sane_union (attrs 1) (attrs 2) [\<mapsto>] u] |` set (attrs 1)"
      and P2: "[attrs 2 [\<mapsto>] w] = [sane_union (attrs 1) (attrs 2) [\<mapsto>] u] |` set (attrs 2)"
      unfolding JOIN_def by auto
    have "(w, i) \<notin> B"
    proof
      assume "(w, i) \<in> B"
      then have "(u, i) \<in> JOIN attrs C B" using len vC P1 P2 by (fastforce simp: JOIN_def)
      with notCB show False by simp
    qed
    with wA have "(w, i) \<in> A - B" by simp
    then show ?thesis using len vC P1 P2 by (fastforce simp: JOIN_def)
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "(x \<in> JOIN attrs C (A - B)) = (x \<in> JOIN attrs C A - JOIN attrs C B)"
    proof (cases x)
      case (Pair u i) show ?thesis unfolding Pair using fwd[of u i] bwd[of u i] by blast
    qed
  qed
qed


section \<open>The join transform on singletons\<close>

lemma JOIN_single_L:
  assumes "length v = length (attrs 1)" "distinct (attrs 1)" "distinct (attrs 2)"
      and "\<And>w j. (w, j) \<in> B \<Longrightarrow> length w = length (attrs 2)"
  shows "JOIN attrs {(v, i)} B
       = {(u, i) |u w. (w, i) \<in> B \<and> join_tuple (attrs 1) v (attrs 2) w = Some u}"
  using assms by (fastforce simp: JOIN_def join_tuple_Some)

lemma JOIN_single_R:
  assumes "length v = length (attrs 2)" "distinct (attrs 1)" "distinct (attrs 2)"
      and "\<And>w j. (w, j) \<in> A \<Longrightarrow> length w = length (attrs 1)"
  shows "JOIN attrs A {(v, i)}
       = {(u, i) |u w. (w, i) \<in> A \<and> join_tuple (attrs 1) w (attrs 2) v = Some u}"
  using assms by (fastforce simp: JOIN_def join_tuple_Some)

section \<open>Per-time-point GC is verdict-neutral\<close>

text \<open>The GC only clears settled time-points, and \<^const>\<open>valid_inputs\<close> guarantees every
  incoming tuple sits at a time-point not yet settled on its channel.  So nothing the operator
  still emits is ever cleared.\<close>

lemma emitted_clear: "emitted (X(c := None)) = {(v, i) \<in> emitted X. i \<noteq> c}"
  by (auto simp: emitted_def split: option.splits)
lemma not_covered_ge_hull: "\<not> covered t i \<Longrightarrow> hull_of t \<le> i"
  using covered_hull by (meson leI)

lemma valid_inputs_Val_uncovered:
  "valid_inputs dn attrs is \<Longrightarrow> Val k i v \<in> set is \<Longrightarrow> \<not> covered (dn k) i"
proof (induct "is" arbitrary: dn)
  case Nil thus ?case by simp
next
  case (Cons a "is")
  show ?case
  proof (cases a)
    case (Val k' i' v')
    show ?thesis
    proof (cases "a = Val k i v")
      case True with Val Cons.prems(1) show ?thesis by simp
    next
      case False with Cons.prems(2) have "Val k i v \<in> set is" by auto
      moreover from Cons.prems(1) Val have "valid_inputs dn attrs is" by simp
      ultimately show ?thesis using Cons.hyps by blast
    qed
  next
    case (TS i' t')
    from Cons.prems(2) TS have "Val k i v \<in> set is" by auto
    moreover from Cons.prems(1) TS have "valid_inputs dn attrs is" by simp
    ultimately show ?thesis using Cons.hyps by blast
  next
    case (Stl k'' c)
    define dn' where "dn' = dn(k'' := tps_insert c (dn k''))"
    from Cons.prems(2) Stl have inis: "Val k i v \<in> set is" by auto
    from Cons.prems(1) Stl have "valid_inputs dn' attrs is" by (simp add: dn'_def)
    from Cons.hyps[OF this inis] have nc: "\<not> covered (dn' k) i" .
    have "set_of (dn k) \<subseteq> set_of (dn' k)"
      unfolding dn'_def using tps_insert_mono by (cases "k = k''") auto
    with nc show ?thesis unfolding covered_def by blast
  qed
qed

section \<open>The completed sets a binary operator ends a batch with\<close>

text \<open>A binary operator's completion behaviour over a whole batch is a TELESCOPING statement: each
  claim announces the time-points that just became jointly decided, and the announcements sum to
  the delta of the intersection.  To state that, name the per-channel sets the batch ends with.\<close>

primrec final_dn :: "(2 \<Rightarrow> tpset) \<Rightarrow> (2, 'a) input list \<Rightarrow> (2 \<Rightarrow> tpset)" where
  "final_dn dn [] = dn"
| "final_dn dn (x # xs) =
     (case x of Stl k c \<Rightarrow> final_dn (dn(k := tps_insert c (dn k))) xs
      | _ \<Rightarrow> final_dn dn xs)"

lemma final_dn_mono: "set_of (dn k) \<subseteq> set_of (final_dn dn is k)"
proof (induct "is" arbitrary: dn)
  case Nil thus ?case by simp
next
  case (Cons a "is")
  show ?case
  proof (cases a)
    case (Val k' i v) thus ?thesis using Cons.hyps by simp
  next
    case (TS i t) thus ?thesis using Cons.hyps by simp
  next
    case (Stl k' c)
    have "set_of (dn k) \<subseteq> set_of ((dn(k' := tps_insert c (dn k'))) k)"
      using tps_insert_mono by (cases "k = k'") auto
    also have "\<dots> \<subseteq> set_of (final_dn (dn(k' := tps_insert c (dn k'))) is k)"
      by (rule Cons.hyps)
    finally show ?thesis using Stl by simp
  qed
qed

lemma covered_final_dn: "covered (dn k) j \<Longrightarrow> covered (final_dn dn is k) j"
  using final_dn_mono unfolding covered_def by blast

text \<open>The intersection delta a batch of claims produces, in the additive form that telescopes:
  what was already jointly decided, plus what the batch announced, is what is jointly decided at
  the end.  Stated additively so no freshness hypothesis is needed; the subtractive form follows
  from \<^const>\<open>valid_inputs\<close> where a proof needs it.\<close>

lemma newly_joint_dn_step:
  "newly_joint_dn k c dn
     \<union> (set_of (dn 1) \<inter> set_of (dn 2))
   = set_of ((dn(k := tps_insert c (dn k))) 1)
       \<inter> set_of ((dn(k := tps_insert c (dn k))) 2)"
proof -
  have k12: "k = 1 \<or> k = 2" using exhaust_2' by blast
  show ?thesis
  proof (cases "k = 1")
    case True
    hence o: "other k = 2" by (simp add: other_def)
    show ?thesis using True unfolding newly_joint_dn_def o covered_def by auto
  next
    case False
    hence k2: "k = 2" using k12 by simp
    hence o: "other k = 1" by (simp add: other_def)
    show ?thesis using k2 unfolding newly_joint_dn_def o covered_def by auto
  qed
qed

section \<open>A settling claim batch is legal\<close>

text \<open>The batch has to be legal token by token: each \<^const>\<open>oStl\<close> must be fresh against
  everything announced before it.  Listing the set in SORTED order is what makes that true, since
  a sorted distinct list never repeats a point.\<close>

lemma valid_outputs_points:
  "distinct xs \<Longrightarrow> set xs \<inter> D = {} \<Longrightarrow> valid_outputs (D \<union> set xs) n os \<Longrightarrow>
   valid_outputs D n (map oStl xs @ os)"
proof (induct xs arbitrary: D)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  from Cons.prems(1) have xnot: "x \<notin> set xs" and dxs: "distinct xs" by simp_all
  from Cons.prems(2) have xD: "x \<notin> D" and xsD: "set xs \<inter> D = {}" by auto
  have "set xs \<inter> insert x D = {}" using xsD xnot by auto
  moreover have "valid_outputs (insert x D \<union> set xs) n os" using Cons.prems(3) by simp
  ultimately have "valid_outputs (insert x D) n (map oStl xs @ os)"
    using Cons.hyps[OF dxs] by blast
  thus ?case using xD by simp
qed

lemma settle_legal:
  assumes fin: "finite J" and fresh: "J \<inter> D = {}"
      and rest: "valid_outputs (D \<union> J) n os"
  shows "valid_outputs D n (settle J @ os)"
proof -
  have d: "distinct (sorted_list_of_set J)" by simp
  have s: "set (sorted_list_of_set J) = J" using fin by simp
  show ?thesis unfolding settle_def using valid_outputs_points[OF d] fresh rest s by simp
qed
text \<open>A block of verdict tokens in front of a legal tail is legal, provided each has the right
  width and sits outside the announced set.  Verdicts do not change that set, so the tail's
  obligation is untouched.  Used by every operator that emits several verdicts for one input.\<close>

lemma valid_outputs_Val_block:
  assumes tail: "valid_outputs D n os"
      and vals: "\<And>j u. oVal j u \<in> set vs \<Longrightarrow> j \<notin> D \<and> length u = n"
      and novs: "\<And>c. oStl c \<notin> set vs"
  shows "valid_outputs D n (vs @ os)"
  using vals novs
proof (induct vs)
  case Nil thus ?case using tail by simp
next
  case (Cons b vs)
  show ?case
  proof (cases b)
    case (oVal j u)
    from Cons.prems(1) oVal have "j \<notin> D" "length u = n" by auto
    moreover have "valid_outputs D n (vs @ os)"
      using Cons.hyps Cons.prems by auto
    ultimately show ?thesis using oVal by simp
  next
    case (oStl c)
    with Cons.prems(2) show ?thesis by auto
  qed
qed

text \<open>The bridge between a child's ANNOUNCED set and the parent's per-channel completed set: the
  parent learns exactly what the child announced, on that child's channel, and nothing on the
  other.  This is what turns the children's completion obligations into the binary operators'
  \<open>fin1\<close>/\<open>fin2\<close> side conditions.\<close>

lemma set_of_final_dn_map_oi_same:
  "set_of (final_dn dn (map (oi k) os) k) = set_of (dn k) \<union> announced os"
proof (induct os arbitrary: dn)
  case Nil thus ?case by simp
next
  case (Cons a os)
  show ?case
  proof (cases a)
    case (oVal i v) thus ?thesis using Cons.hyps by simp
  next
    case (oStl c)
    have "set_of (final_dn (dn(k := tps_insert c (dn k))) (map (oi k) os) k)
        = set_of ((dn(k := tps_insert c (dn k))) k) \<union> announced os"
      by (rule Cons.hyps)
    thus ?thesis using oStl by auto
  qed
qed

lemma set_of_final_dn_map_oi_other:
  "k \<noteq> k' \<Longrightarrow> set_of (final_dn dn (map (oi k) os) k') = set_of (dn k')"
proof (induct os arbitrary: dn)
  case Nil thus ?case by simp
next
  case (Cons a os)
  show ?case
  proof (cases a)
    case (oVal i v) thus ?thesis using Cons by simp
  next
    case (oStl c)
    have "set_of (final_dn (dn(k := tps_insert c (dn k))) (map (oi k) os) k')
        = set_of ((dn(k := tps_insert c (dn k))) k')"
      by (rule Cons.hyps[OF Cons.prems])
    thus ?thesis using oStl Cons.prems by simp
  qed
qed

text \<open>Appending token lists composes the per-channel completed sets, which is what lets a
  binary case treat the wire's three separate \<open>steps\<close> calls as one.\<close>

lemma final_dn_append:
  "final_dn dn (xs @ ys) = final_dn (final_dn dn xs) ys"
  by (induct xs arbitrary: dn) (auto split: input.splits)

section \<open>A child's legal OUTPUT batch is a legal INPUT batch on its channel\<close>

text \<open>The last piece a binary case needs.  The two contracts are deliberately mirror images
  (\<^const>\<open>valid_outputs\<close> threads a set, \<^const>\<open>valid_inputs\<close> threads the per-channel
  \<open>dn\<close>), so relaying a child's batch onto its channel preserves legality.  Freshness on the
  verdict side is exactly what makes the \<^const>\<open>Val\<close> case go through, which is the second
  place the strengthened output contract earns its keep.\<close>

lemma valid_inputs_map_oi:
  "valid_outputs (set_of (dn k)) (length (attrs k)) os \<Longrightarrow>
   valid_inputs dn attrs (map (oi k) os)"
proof (induct os arbitrary: dn)
  case Nil thus ?case by simp
next
  case (Cons a os)
  show ?case
  proof (cases a)
    case (oVal i v)
    from Cons.prems oVal have "i \<notin> set_of (dn k)" and "length v = length (attrs k)"
      and "valid_outputs (set_of (dn k)) (length (attrs k)) os" by simp_all
    thus ?thesis using Cons.hyps oVal by (simp add: covered_def)
  next
    case (oStl c)
    from Cons.prems oStl have dj: "c \<notin> set_of (dn k)"
      and rest: "valid_outputs (insert c (set_of (dn k))) (length (attrs k)) os" by simp_all
    have upd: "valid_outputs (set_of ((dn(k := tps_insert c (dn k))) k))
            (length (attrs k)) os" using rest by simp
    have "valid_inputs (dn(k := tps_insert c (dn k))) attrs (map (oi k) os)"
      by (rule Cons.hyps[where dn = "dn(k := tps_insert c (dn k))", OF upd])
    thus ?thesis using dj oStl by simp
  qed
qed

text \<open>And legality composes along an append, provided the second part is read against the sets the
  first part has already grown.  Together with \<open>final_dn_append\<close> this is what makes the
  three-call wire unfolding usable as a single batch.\<close>

lemma valid_inputs_append:
  "valid_inputs dn attrs xs \<Longrightarrow> valid_inputs (final_dn dn xs) attrs ys \<Longrightarrow>
   valid_inputs dn attrs (xs @ ys)"
proof (induct xs arbitrary: dn)
  case Nil thus ?case by simp
next
  case (Cons a xs)
  show ?case
  proof (cases a)
    case (Val k i v) with Cons show ?thesis by simp
  next
    case (TS i t) with Cons show ?thesis by simp
  next
    case (Stl k c)
    from Cons.prems(1) Stl have dj: "c \<notin> set_of (dn k)"
      and rest: "valid_inputs (dn(k := tps_insert c (dn k))) attrs xs" by simp_all
    text \<open>State the conclusion with the update written as \<^const>\<open>fun_upd\<close>: simp
      eta-expands it to a lambda on the way in and will not fold it back, so an implicit
      \<open>?thesis\<close> here fails on a purely syntactic difference.  The tail fact is NAMED rather
      than left as \<open>this\<close>, because an intervening prose block clears \<open>this\<close>.\<close>
    from Cons.prems(2) Stl
    have tail: "valid_inputs (final_dn (dn(k := tps_insert c (dn k))) xs) attrs ys"
      by simp
    have "valid_inputs (dn(k := tps_insert c (dn k))) attrs (xs @ ys)"
      by (rule Cons.hyps[OF rest tail])
    thus ?thesis using dj Stl by simp
  qed
qed

section \<open>A join against garbage-collected entries loses nothing\<close>

text \<open>The fact that makes a CUT buffer invariant workable.  A JOIN pairs tuples at the SAME
  time-point, so entries of one side at time-points the other side never mentions are invisible to
  it: the entries the GC removed sit at time-points the other channel has settled, and every tuple
  still arriving on that channel avoids them (freshness).  Without this the cut invariant would be
  incompatible with the verdict equation; with it the two are equivalent.\<close>
lemma JOIN_restrict_R:
  assumes "\<And>u j. (u, j) \<in> X \<Longrightarrow> P j"
  shows "JOIN attrs X {(v, i) \<in> Y. P i} = JOIN attrs X Y"
  using assms unfolding JOIN_def by (auto split: prod.splits)

lemma JOIN_restrict_L:
  assumes "\<And>u j. (u, j) \<in> Y \<Longrightarrow> P j"
  shows "JOIN attrs {(v, i) \<in> X. P i} Y = JOIN attrs X Y"
  using assms unfolding JOIN_def by (auto split: prod.splits)

lemma JOIN_insert_L_disj:
  assumes "\<And>u j. (u, j) \<in> Y \<Longrightarrow> j \<noteq> i"
  shows "JOIN attrs (insert (v, i) X) Y = JOIN attrs X Y"
  using assms unfolding JOIN_def by blast

lemma JOIN_insert_R_disj:
  assumes "\<And>u j. (u, j) \<in> X \<Longrightarrow> j \<noteq> i"
  shows "JOIN attrs X (insert (v, i) Y) = JOIN attrs X Y"
  using assms unfolding JOIN_def by blast

text \<open>What \<^const>\<open>oi\<close> writes: a relayed batch contributes tokens on ITS channel only, and the
  verdicts among them are exactly the batch's verdicts.  This is what lets a binary case read the
  merged stream's per-channel content straight off the two children's batches.\<close>

text \<open>Both orientations: a rewrite rule only fires on the equation as WRITTEN, and the goals
  produced by \<open>auto\<close> put the constructor on either side depending on where the membership
  came from.\<close>


lemma Val_eq_roi [simp]: "(Val k i v = oi k' x) = (k' = k \<and> x = oVal i v)"
  by (cases x) auto

lemma Val_in_map_roi:
  "(Val k i v \<in> set (map (oi k') os)) = (k = k' \<and> oVal i v \<in> set os)"
  by auto

text \<open>Also in the IMAGE form, since \<open>auto\<close> rewrites \<open>set (map f xs)\<close> to
  \<open>f ` set xs\<close> before a set-map-shaped rule can fire.\<close>

lemma Val_in_roi_image:
  "(Val k i v \<in> oi k' ` set os) = (k = k' \<and> oVal i v \<in> set os)"
  by (auto simp: image_iff)

end
