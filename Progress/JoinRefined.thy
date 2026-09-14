theory JoinRefined
  imports BaseRefined
begin

section \<open>Pure join combinatorics (decoupled copy from the frozen Join theory)\<close>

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

text \<open>\<open>x\<close> is absent from the key list, so no entry of \<open>zip a v\<close> carries it as a
  key and the two filter predicates agree on EVERY entry.  The three lemmas below are then a single
  \<open>filter_cong\<close> apart, which is what their \<open>smt\<close> calls each reconstructed.\<close>

lemma join_filter_drop_absent:
  "x \<notin> set a \<Longrightarrow>
   filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)
 = filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)"
  by (intro filter_cong[OF refl]) (auto simp: in_set_zip)

lemma with_some_acc: "distinct a \<Longrightarrow>  x \<notin> set xs \<Longrightarrow> distinct xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
fold (join_keys (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [y])
= fold (join_keys (map_of (filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [y])"
  by (simp add: join_filter_drop_absent)

lemma without_some_acc:  "distinct a \<Longrightarrow>  x \<notin> set xs \<Longrightarrow> distinct xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
fold (join_keys (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [])
= fold (join_keys (map_of (filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [])"
  by (simp add: join_filter_drop_absent)

lemma fold_dangling_same_acc:  "distinct a \<Longrightarrow> x \<notin> set xs \<Longrightarrow> distinct xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
fold (join_keys (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)))) (zip xs ys) acc
= fold (join_keys (map_of (filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)))) (zip xs ys) acc"
  by (simp add: join_filter_drop_absent)

lemma fold_join_keys_some_acc: "fold (join_keys m) xys (Some (zs @ zs')) = Some z \<Longrightarrow> 
  \<exists>z'. fold (join_keys m) xys (Some zs) = Some z' \<and> z = z' @ zs'"
  by (induction xys arbitrary: zs z) (auto split: option.splits)

lemma fold_join_keys_some_acc_rev: "fold (join_keys m) xys (Some zs) = Some z \<Longrightarrow> 
  \<exists>z'. fold (join_keys m) xys (Some (zs @ zs')) = Some z' \<and> z @ zs' = z'" 
proof (induction xys arbitrary: zs z)
  case Nil
  then show ?case by fastforce
next
  case (Cons xy xys)
  obtain x c where xy: "xy = (x, c)" by (cases xy)
  from Cons.prems have "fold (join_keys m) xys (join_keys m (x, c) (Some zs)) = Some z"
    by (simp add: xy)
  then obtain a where a: "join_keys m (x, c) (Some zs) = Some a"
    and fold_a: "fold (join_keys m) xys (Some a) = Some z"
    by (cases "join_keys m (x, c) (Some zs)") auto
  have shift: "join_keys m (x, c) (Some (zs @ zs')) = Some (a @ zs')"
    using a by (auto split: option.splits if_splits)
  from Cons.IH[OF fold_a] obtain z' where
    "fold (join_keys m) xys (Some (a @ zs')) = Some z'" "z @ zs' = z'"
    by blast
  then show ?case using shift by (auto simp: xy)
qed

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

lemma add_to_buf_contents:
  "{(w, tp). w \<in> case_option {} set (add_to_buf k i v bufs k tp)} =
   insert (v, i) {(w, tp). w \<in> case_option {} set (bufs k tp)}"
  by (auto simp: add_to_buf_alt split: option.splits)

section \<open>The join operator on per-valuation progress\<close>

text \<open>The positive conjunction \<open>\<alpha> \<and> \<beta>\<close> at pair granularity, reusing the pure tuple combinatorics
  (\<open>join_tuple\<close>, \<open>join_with_buffer_lhs/rhs\<close>, \<open>JOIN\<close>) of the frozen \<open>Join\<close> theory.  A combined
  tuple \<open>u\<close> is a verdict when its \<open>\<alpha>\<close>-projection is an \<open>\<alpha>\<close>-verdict and its \<open>\<beta>\<close>-projection a
  \<open>\<beta>\<close>-verdict; it is SETTLED when both projections are settled — i.e. the settled combined set is
  \<open>JOIN attrs dn\<alpha> dn\<beta>\<close>.  A claim on an incoming \<open>Adv A\<close> is the fresh slice of that join.\<close>

definition "SSJ dn\<alpha> dn\<beta> attrs = JOIN attrs dn\<alpha> dn\<beta>"

lemma JOIN_Un_left: "JOIN attrs (A \<union> A') B = JOIN attrs A B \<union> JOIN attrs A' B"
  by (auto simp: JOIN_def)

lemma JOIN_Un_right: "JOIN attrs A (B \<union> B') = JOIN attrs A B \<union> JOIN attrs A B'"
  by (auto simp: JOIN_def)

lemma JOIN_mono_left: "A \<subseteq> A' \<Longrightarrow> JOIN attrs A B \<subseteq> JOIN attrs A' B"
  by (auto simp: JOIN_def)

lemma JOIN_mono_right: "B \<subseteq> B' \<Longrightarrow> JOIN attrs A B \<subseteq> JOIN attrs A B'"
  by (auto simp: JOIN_def)

lemma JOIN_proj_left_unique:
  assumes dA: "distinct (attrs 1)"
  assumes u1: "(u, i) \<in> JOIN attrs A dn\<beta>" and u2: "(u, i) \<in> JOIN attrs A' dn\<beta>'"
  assumes lA: "\<And>v tp. (v, tp) \<in> A \<Longrightarrow> length v = length (attrs 1)"
  assumes lA': "\<And>v tp. (v, tp) \<in> A' \<Longrightarrow> length v = length (attrs 1)"
  shows "\<exists>v. (v, i) \<in> A \<and> (v, i) \<in> A'"
proof -
  from u1 obtain v w where vA: "(v, i) \<in> A"
    and mv: "Map.empty(attrs 1 [\<mapsto>] v) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 1))"
    by (auto simp: JOIN_def)
  from u2 obtain v' w' where vA': "(v', i) \<in> A'"
    and mv': "Map.empty(attrs 1 [\<mapsto>] v') = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 1))"
    by (auto simp: JOIN_def)
  have "v = v'"
  proof (rule map_upds_eqD[of "attrs 1" v v'])
    show "length (attrs 1) = length v" using lA[OF vA] by simp
    show "length v = length v'" using lA[OF vA] lA'[OF vA'] by simp
    show "distinct (attrs 1)" by (rule dA)
    show "[attrs 1 [\<mapsto>] v] = [attrs 1 [\<mapsto>] v']" using mv mv' by simp
  qed
  then show ?thesis using vA vA' by auto
qed

lemma JOIN_delta_left:
  assumes fresh: "A \<inter> dn\<alpha> = {}" and dA: "distinct (attrs 1)"
  assumes lA: "\<And>v tp. (v, tp) \<in> A \<Longrightarrow> length v = length (attrs 1)"
  assumes ldn\<alpha>: "\<And>v tp. (v, tp) \<in> dn\<alpha> \<Longrightarrow> length v = length (attrs 1)"
  shows "JOIN attrs (dn\<alpha> \<union> A) dn\<beta> - JOIN attrs dn\<alpha> dn\<beta> = JOIN attrs A dn\<beta>"
proof -
  have disj: "JOIN attrs A dn\<beta> \<inter> JOIN attrs dn\<alpha> dn\<beta> = {}"
  proof (rule ccontr)
    assume "JOIN attrs A dn\<beta> \<inter> JOIN attrs dn\<alpha> dn\<beta> \<noteq> {}"
    then obtain u i where c1: "(u, i) \<in> JOIN attrs A dn\<beta>" and c2: "(u, i) \<in> JOIN attrs dn\<alpha> dn\<beta>" by auto
    obtain v where vA: "(v, i) \<in> A"
      and mv: "Map.empty(attrs 1 [\<mapsto>] v) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 1))"
      using c1 by (auto simp: JOIN_def)
    obtain v' where vd: "(v', i) \<in> dn\<alpha>"
      and mv': "Map.empty(attrs 1 [\<mapsto>] v') = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 1))"
      using c2 by (auto simp: JOIN_def)
    have "v = v'"
    proof (rule map_upds_eqD[of "attrs 1" v v'])
      show "length (attrs 1) = length v" using lA[OF vA] by simp
      show "length v = length v'" using lA[OF vA] ldn\<alpha>[OF vd] by simp
      show "distinct (attrs 1)" by (rule dA)
      show "[attrs 1 [\<mapsto>] v] = [attrs 1 [\<mapsto>] v']" using mv mv' by simp
    qed
    then show False using vA vd fresh by auto
  qed
  show ?thesis using JOIN_Un_left[of attrs dn\<alpha> A dn\<beta>] disj by auto
qed

lemma JOIN_delta_right:
  assumes fresh: "A \<inter> dn\<beta> = {}" and dB: "distinct (attrs 2)"
  assumes lA: "\<And>v tp. (v, tp) \<in> A \<Longrightarrow> length v = length (attrs 2)"
  assumes ldn\<beta>: "\<And>v tp. (v, tp) \<in> dn\<beta> \<Longrightarrow> length v = length (attrs 2)"
  shows "JOIN attrs dn\<alpha> (dn\<beta> \<union> A) - JOIN attrs dn\<alpha> dn\<beta> = JOIN attrs dn\<alpha> A"
proof -
  have disj: "JOIN attrs dn\<alpha> A \<inter> JOIN attrs dn\<alpha> dn\<beta> = {}"
  proof (rule ccontr)
    assume "JOIN attrs dn\<alpha> A \<inter> JOIN attrs dn\<alpha> dn\<beta> \<noteq> {}"
    then obtain u i where c1: "(u, i) \<in> JOIN attrs dn\<alpha> A" and c2: "(u, i) \<in> JOIN attrs dn\<alpha> dn\<beta>" by auto
    obtain w where wA: "(w, i) \<in> A"
      and mw: "Map.empty(attrs 2 [\<mapsto>] w) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 2))"
      using c1 by (auto simp: JOIN_def)
    obtain w' where wd: "(w', i) \<in> dn\<beta>"
      and mw': "Map.empty(attrs 2 [\<mapsto>] w') = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 2))"
      using c2 by (auto simp: JOIN_def)
    have "w = w'"
    proof (rule map_upds_eqD[of "attrs 2" w w'])
      show "length (attrs 2) = length w" using lA[OF wA] by simp
      show "length w = length w'" using lA[OF wA] ldn\<beta>[OF wd] by simp
      show "distinct (attrs 2)" by (rule dB)
      show "[attrs 2 [\<mapsto>] w] = [attrs 2 [\<mapsto>] w']" using mw mw' by simp
    qed
    then show False using wA wd fresh by auto
  qed
  show ?thesis using JOIN_Un_right[of attrs dn\<alpha> dn\<beta> A] disj by auto
qed

lemma JOIN_empty_left[simp]: "JOIN attrs {} B = {}"
  by (auto simp: JOIN_def)

lemma JOIN_empty_right[simp]: "JOIN attrs A {} = {}"
  by (auto simp: JOIN_def)

primcorec join_op_r ::
  "(2 \<Rightarrow> ('a list \<times> nat) set) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> 'a rbinary_operator" where
  "join_op_r dn attrs bufs = Op (\<lambda>x. case x of
    rinput.Val k i v \<Rightarrow>
      (let k' = (if k = 1 then 2 else 1);
           join_res = (if k = 1
             then join_with_buffer_rhs (attrs k) v (attrs k') (get_buf_epoch k' i bufs)
             else join_with_buffer_lhs (attrs k') (get_buf_epoch k' i bufs) (attrs k) v)
       in (if v \<in> case_option {} set (bufs k i) then [] else map (\<lambda>val. routput.Val i val) join_res,
           join_op_r dn attrs (add_to_buf k i v bufs)))
   | rinput.Adv k A \<Rightarrow>
       ([routput.Adv (JOIN attrs ((dn(k := dn k \<union> A)) 1) ((dn(k := dn k \<union> A)) 2) - JOIN attrs (dn 1) (dn 2))],
        join_op_r (dn(k := dn k \<union> A)) attrs bufs)
   | rinput.TS i t \<Rightarrow> ([], join_op_r dn attrs bufs))"

section \<open>The invariant\<close>

text \<open>Each side's buffer holds exactly that side's verdicts (kept in full, so a later verdict on
  the other side can still join with them).\<close>

definition "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs \<longleftrightarrow>
  dn (1 :: 2) = dn\<alpha> \<and>
  dn (2 :: 2) = dn\<beta> \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  (\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1)) \<and>
  (\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2)) \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} = ooov\<alpha> \<and>
  {(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} = ooov\<beta>"

lemma wf_joini_r_cong:
  assumes "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs"
  assumes "ooov\<alpha>' = ooov\<alpha>" "ooov\<beta>' = ooov\<beta>"
  shows "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha>' ooov\<beta>' \<alpha> \<beta> dn attrs bufs"
  unfolding assms(2) assms(3) by (rule assms(1))

section \<open>The timestamp step\<close>

lemma join_op_r_step_TS:
  "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs \<Longrightarrow>
   step (join_op_r dn attrs bufs) (rinput.TS i ts) = (out, M) \<Longrightarrow>
   M = join_op_r dn attrs bufs \<and> wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs \<and> out = []"
  unfolding join_op_r.simps rinput.case by blast

section \<open>The verdict step\<close>

lemma join_op_r_step_Val:
  assumes wf: "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs"
  assumes len_v: "length v = length (attrs k)"
  assumes step: "step (join_op_r dn attrs bufs) (rinput.Val k i v) = (out, M)"
  shows "\<exists>bufs'. M = join_op_r dn attrs bufs' \<and>
     wf_joini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn attrs bufs' \<and>
     set out = (\<lambda>(u, j). routput.Val j u) `
       (if k = 1 then JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - JOIN attrs ooov\<alpha> ooov\<beta>
                  else JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - JOIN attrs ooov\<alpha> ooov\<beta>) \<and>
     claims_of out = {}"
proof -
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" and at1: "attrs 1 = fv_tra \<alpha>" and at2: "attrs 2 = fv_tra \<beta>"
    and dist1: "distinct (attrs 1)" and dist2: "distinct (attrs 2)"
    and b1: "{(w, tp). w \<in> case_option {} set (bufs 1 tp)} = ooov\<alpha>"
    and b2: "{(w, tp). w \<in> case_option {} set (bufs 2 tp)} = ooov\<beta>"
    using wf unfolding wf_joini_r_def by auto
  have l\<alpha>: "\<forall>(w,_) \<in> ooov\<alpha>. length w = length (attrs 1)"
    using wf unfolding wf_joini_r_def by (elim conjE) blast
  have l\<beta>: "\<forall>(w,_) \<in> ooov\<beta>. length w = length (attrs 2)"
    using wf unfolding wf_joini_r_def by (elim conjE) blast
  show ?thesis
  proof (cases "k = 1")
    case k1: True
    define bufs' where "bufs' = add_to_buf 1 i v bufs"
    have res: "step (join_op_r dn attrs bufs) (rinput.Val k i v)
             = (if v \<in> case_option {} set (bufs 1 i) then []
                else map (routput.Val i) (join_with_buffer_rhs (attrs 1) v (attrs 2) (get_buf_epoch 2 i bufs)),
                join_op_r dn attrs (add_to_buf 1 i v bufs))"
      unfolding join_op_r.simps rinput.case Let_def by (simp add: k1)
    have M: "M = join_op_r dn attrs bufs'" using step res by (simp add: bufs'_def)
    have staleq: "(v \<in> case_option {} set (bufs 1 i)) = ((v, i) \<in> ooov\<alpha>)"
      using b1[THEN eqset_imp_iff, of "(v, i)"] by auto
    have new_wf: "wf_joini_r dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> dn attrs bufs'"
      unfolding wf_joini_r_def
    proof (intro conjI)
      show "dn 1 = dn\<alpha>" "dn 2 = dn\<beta>" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "distinct (attrs 1)" "distinct (attrs 2)"
        by (rule dn1, rule dn2, rule at1, rule at2, rule dist1, rule dist2)
      show "\<forall>(w,_) \<in> insert (v, i) ooov\<alpha>. length w = length (attrs 1)" using l\<alpha> len_v k1 by auto
      show "\<forall>(w,_) \<in> ooov\<beta>. length w = length (attrs 2)" by (rule l\<beta>)
      show "{(w, tp). w \<in> case_option {} set (bufs' 1 tp)} = insert (v, i) ooov\<alpha>"
        unfolding bufs'_def using add_to_buf_contents[of 1 i v bufs] b1 by simp
      show "{(w, tp). w \<in> case_option {} set (bufs' 2 tp)} = ooov\<beta>"
        unfolding bufs'_def using b2 by (simp add: add_to_buf_set_other_r)
    qed
    have setout: "set out = (\<lambda>(u, j). routput.Val j u) ` (JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - JOIN attrs ooov\<alpha> ooov\<beta>)"
    proof (cases "(v, i) \<in> ooov\<alpha>")
      case True
      have "out = []" using step res staleq True by simp
      moreover have "JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - JOIN attrs ooov\<alpha> ooov\<beta> = {}"
        using True by (simp add: insert_absorb)
      ultimately show ?thesis by simp
    next
      case False
      have out_eq: "out = map (routput.Val i) (join_with_buffer_rhs (attrs 1) v (attrs 2) (get_buf_epoch 2 i bufs))"
        using step res staleq False by simp
      have gbe: "set (get_buf_epoch 2 i bufs) = {w. (w, i) \<in> ooov\<beta>}"
      proof -
        have mem: "w \<in> case_option {} set (bufs 2 i) \<longleftrightarrow> (w, i) \<in> ooov\<beta>" for w
          using b2[THEN eqset_imp_iff, of "(w, i)"] by auto
        have "set (get_buf_epoch 2 i bufs) = case_option {} set (bufs 2 i)"
          by (simp add: get_buf_epoch_def split: option.splits)
        also have "... = {w. (w, i) \<in> ooov\<beta>}" using mem by auto
        finally show ?thesis .
      qed
      have joinres: "set (join_with_buffer_rhs (attrs 1) v (attrs 2) (get_buf_epoch 2 i bufs))
                   = {u. \<exists>w. (w, i) \<in> ooov\<beta> \<and> join_tuple (attrs 1) v (attrs 2) w = Some u}"
        by (auto simp: set_join_with_buffer_rhs gbe)
      have JOINeq: "JOIN attrs {(v, i)} ooov\<beta> = {(u, i) |u w. (w, i) \<in> ooov\<beta> \<and> join_tuple (attrs 1) v (attrs 2) w = Some u}"
        using len_v k1 l\<beta> dist1 dist2 by (fastforce simp: JOIN_def join_tuple_Some)
      have raw: "set out = (\<lambda>(u, j). routput.Val j u) ` JOIN attrs {(v, i)} ooov\<beta>"
        unfolding out_eq JOINeq by (auto simp: joinres image_iff)
      have delta: "JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - JOIN attrs ooov\<alpha> ooov\<beta> = JOIN attrs {(v, i)} ooov\<beta>"
      proof -
        have "JOIN attrs (ooov\<alpha> \<union> {(v, i)}) ooov\<beta> - JOIN attrs ooov\<alpha> ooov\<beta> = JOIN attrs {(v, i)} ooov\<beta>"
        proof (rule JOIN_delta_left)
          show "{(v, i)} \<inter> ooov\<alpha> = {}" using False by auto
          show "distinct (attrs 1)" by (rule dist1)
          show "\<And>v' tp. (v', tp) \<in> {(v, i)} \<Longrightarrow> length v' = length (attrs 1)" using len_v k1 by auto
          show "\<And>v' tp. (v', tp) \<in> ooov\<alpha> \<Longrightarrow> length v' = length (attrs 1)" using l\<alpha> by auto
        qed
        then show ?thesis by auto
      qed
      show ?thesis unfolding delta using raw by simp
    qed
    have cl: "claims_of out = {}"
    proof (cases "(v, i) \<in> ooov\<alpha>")
      case True
      then have "out = []" using step res staleq by simp
      then show ?thesis by simp
    next
      case False
      then have oo: "out = map (routput.Val i) (join_with_buffer_rhs (attrs 1) v (attrs 2) (get_buf_epoch 2 i bufs))"
        using step res staleq by simp
      show ?thesis unfolding oo by (rule claims_of_all_Val_list) auto
    qed
    show ?thesis using M new_wf setout cl k1 by (intro exI[of _ bufs']) simp
  next
    case False
    then have k2: "k = 2" using not1_2_eq_2 by blast
    define bufs' where "bufs' = add_to_buf 2 i v bufs"
    have res: "step (join_op_r dn attrs bufs) (rinput.Val k i v)
             = (if v \<in> case_option {} set (bufs 2 i) then []
                else map (routput.Val i) (join_with_buffer_lhs (attrs 1) (get_buf_epoch 1 i bufs) (attrs 2) v),
                join_op_r dn attrs (add_to_buf 2 i v bufs))"
      unfolding join_op_r.simps rinput.case Let_def by (simp add: k2)
    have M: "M = join_op_r dn attrs bufs'" using step res by (simp add: bufs'_def)
    have staleq: "(v \<in> case_option {} set (bufs 2 i)) = ((v, i) \<in> ooov\<beta>)"
      using b2[THEN eqset_imp_iff, of "(v, i)"] by auto
    have new_wf: "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> dn attrs bufs'"
      unfolding wf_joini_r_def
    proof (intro conjI)
      show "dn 1 = dn\<alpha>" "dn 2 = dn\<beta>" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "distinct (attrs 1)" "distinct (attrs 2)"
        by (rule dn1, rule dn2, rule at1, rule at2, rule dist1, rule dist2)
      show "\<forall>(w,_) \<in> ooov\<alpha>. length w = length (attrs 1)" by (rule l\<alpha>)
      show "\<forall>(w,_) \<in> insert (v, i) ooov\<beta>. length w = length (attrs 2)" using l\<beta> len_v k2 by auto
      show "{(w, tp). w \<in> case_option {} set (bufs' 1 tp)} = ooov\<alpha>"
        unfolding bufs'_def using b1 by (simp add: add_to_buf_set_other_r)
      show "{(w, tp). w \<in> case_option {} set (bufs' 2 tp)} = insert (v, i) ooov\<beta>"
        unfolding bufs'_def using add_to_buf_contents[of 2 i v bufs] b2 by simp
    qed
    have setout: "set out = (\<lambda>(u, j). routput.Val j u) ` (JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - JOIN attrs ooov\<alpha> ooov\<beta>)"
    proof (cases "(v, i) \<in> ooov\<beta>")
      case True
      have "out = []" using step res staleq True by simp
      moreover have "JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - JOIN attrs ooov\<alpha> ooov\<beta> = {}"
        using True by (simp add: insert_absorb)
      ultimately show ?thesis by simp
    next
      case False
      have out_eq: "out = map (routput.Val i) (join_with_buffer_lhs (attrs 1) (get_buf_epoch 1 i bufs) (attrs 2) v)"
        using step res staleq False by simp
      have gbe: "set (get_buf_epoch 1 i bufs) = {w. (w, i) \<in> ooov\<alpha>}"
      proof -
        have mem: "w \<in> case_option {} set (bufs 1 i) \<longleftrightarrow> (w, i) \<in> ooov\<alpha>" for w
          using b1[THEN eqset_imp_iff, of "(w, i)"] by auto
        have "set (get_buf_epoch 1 i bufs) = case_option {} set (bufs 1 i)"
          by (simp add: get_buf_epoch_def split: option.splits)
        also have "... = {w. (w, i) \<in> ooov\<alpha>}" using mem by auto
        finally show ?thesis .
      qed
      have joinres: "set (join_with_buffer_lhs (attrs 1) (get_buf_epoch 1 i bufs) (attrs 2) v)
                   = {u. \<exists>w. (w, i) \<in> ooov\<alpha> \<and> join_tuple (attrs 1) w (attrs 2) v = Some u}"
        by (auto simp: set_join_with_buffer_lhs gbe)
      have JOINeq: "JOIN attrs ooov\<alpha> {(v, i)} = {(u, i) |u w. (w, i) \<in> ooov\<alpha> \<and> join_tuple (attrs 1) w (attrs 2) v = Some u}"
        using len_v k2 l\<alpha> dist1 dist2 by (fastforce simp: JOIN_def join_tuple_Some)
      have raw: "set out = (\<lambda>(u, j). routput.Val j u) ` JOIN attrs ooov\<alpha> {(v, i)}"
        unfolding out_eq JOINeq by (auto simp: joinres image_iff)
      have delta: "JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - JOIN attrs ooov\<alpha> ooov\<beta> = JOIN attrs ooov\<alpha> {(v, i)}"
      proof -
        have "JOIN attrs ooov\<alpha> (ooov\<beta> \<union> {(v, i)}) - JOIN attrs ooov\<alpha> ooov\<beta> = JOIN attrs ooov\<alpha> {(v, i)}"
        proof (rule JOIN_delta_right)
          show "{(v, i)} \<inter> ooov\<beta> = {}" using False by auto
          show "distinct (attrs 2)" by (rule dist2)
          show "\<And>v' tp. (v', tp) \<in> {(v, i)} \<Longrightarrow> length v' = length (attrs 2)" using len_v k2 by auto
          show "\<And>v' tp. (v', tp) \<in> ooov\<beta> \<Longrightarrow> length v' = length (attrs 2)" using l\<beta> by auto
        qed
        then show ?thesis by auto
      qed
      show ?thesis unfolding delta using raw by simp
    qed
    have cl: "claims_of out = {}"
    proof (cases "(v, i) \<in> ooov\<beta>")
      case True
      then have "out = []" using step res staleq by simp
      then show ?thesis by simp
    next
      case False
      then have oo: "out = map (routput.Val i) (join_with_buffer_lhs (attrs 1) (get_buf_epoch 1 i bufs) (attrs 2) v)"
        using step res staleq by simp
      show ?thesis unfolding oo by (rule claims_of_all_Val_list) auto
    qed
    show ?thesis using M new_wf setout cl False k2 by (intro exI[of _ bufs']) simp
  qed
qed

section \<open>The completion step\<close>

lemma join_op_r_step_Adv:
  assumes wf: "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs"
  assumes fresh: "A \<inter> dn k = {}"
  assumes step: "step (join_op_r dn attrs bufs) (rinput.Adv k A) = (out, M)"
  shows "M = join_op_r (dn(k := dn k \<union> A)) attrs bufs \<and>
     wf_joini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta>
       (dn(k := dn k \<union> A)) attrs bufs \<and>
     out = [routput.Adv (SSJ (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs
                          - SSJ dn\<alpha> dn\<beta> attrs)] \<and>
     claims_of out = SSJ (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs - SSJ dn\<alpha> dn\<beta> attrs"
proof -
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" using wf unfolding wf_joini_r_def by simp_all
  have dnup1: "(dn(k := dn k \<union> A)) 1 = (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>)"
    using dn1 by (cases "k = 1") (auto dest: not1_2_eq_2)
  have dnup2: "(dn(k := dn k \<union> A)) 2 = (if k = 2 then dn\<beta> \<union> A else dn\<beta>)"
    using dn2 by (cases "k = 2") (auto dest: not1_2_eq_2)
  have step': "([routput.Adv (JOIN attrs ((dn(k := dn k \<union> A)) 1) ((dn(k := dn k \<union> A)) 2) - JOIN attrs (dn 1) (dn 2))],
                join_op_r (dn(k := dn k \<union> A)) attrs bufs) = (out, M)"
    using step unfolding join_op_r.simps rinput.case by simp
  have claimeq: "JOIN attrs ((dn(k := dn k \<union> A)) 1) ((dn(k := dn k \<union> A)) 2) - JOIN attrs (dn 1) (dn 2)
               = SSJ (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs - SSJ dn\<alpha> dn\<beta> attrs"
    unfolding SSJ_def dnup1 dnup2 dn1 dn2 by (rule refl)
  have out_eq: "out = [routput.Adv (SSJ (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs
                          - SSJ dn\<alpha> dn\<beta> attrs)]"
    using step'[unfolded claimeq] by simp
  have M_eq: "M = join_op_r (dn(k := dn k \<union> A)) attrs bufs" using step' by simp
  have wf': "wf_joini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta>
       (dn(k := dn k \<union> A)) attrs bufs"
    unfolding wf_joini_r_def
  proof (intro conjI)
    show "(dn(k := dn k \<union> A)) (1::2) = (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>)"
      using dn1 by (cases "k = 1") (auto dest: not1_2_eq_2)
    show "(dn(k := dn k \<union> A)) (2::2) = (if k = 2 then dn\<beta> \<union> A else dn\<beta>)"
      using dn2 by (cases "k = 2") (auto dest: not1_2_eq_2)
    show "attrs (1::2) = fv_tra \<alpha>" "attrs (2::2) = fv_tra \<beta>" "distinct (attrs 1)" "distinct (attrs 2)"
      "{(v, tp). v \<in> case_option {} set (bufs (1::2) tp)} = ooov\<alpha>"
      "{(v, tp). v \<in> case_option {} set (bufs (2::2) tp)} = ooov\<beta>"
      using wf unfolding wf_joini_r_def by auto
    show "\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1)"
      using wf unfolding wf_joini_r_def by (elim conjE) blast
    show "\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2)"
      using wf unfolding wf_joini_r_def by (elim conjE) blast
  qed
  show ?thesis using M_eq wf' out_eq by (simp add: claims_of_append)
qed

section \<open>The completion capstone: state evolution\<close>

lemma join_op_r_steps_state:
  "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs \<Longrightarrow> rvalid_inputs dn attrs is \<Longrightarrow>
   steps (join_op_r dn attrs bufs) is = (out, M) \<Longrightarrow>
   \<exists>dn' bufs'. M = join_op_r dn' attrs bufs' \<and>
     wf_joini_r (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) (ooov\<alpha> \<union> InV 1 is) (ooov\<beta> \<union> InV 2 is) \<alpha> \<beta> dn' attrs bufs'"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> dn bufs out M)
  case Nil
  then have "M = join_op_r dn attrs bufs" by simp
  then show ?case using Nil.prems(1) by (intro exI[of _ dn] exI[of _ bufs]) simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (join_op_r dn attrs bufs) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (join_op_r dn attrs bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have MM: "M = M2" using Cons.prems(3) decomp by simp
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    from join_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = join_op_r dn attrs bufs1" and
      wf1: "wf_joini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn attrs bufs1" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' bufs' where
      IH: "M2 = join_op_r dn' attrs bufs'"
      "wf_joini_r (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs)
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> InV 1 xs)
         ((if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> InV 2 xs) \<alpha> \<beta> dn' attrs bufs'" by auto
    have sets: "(if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> InV 1 xs = ooov\<alpha> \<union> InV 1 (x # xs)"
      "(if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> InV 2 xs = ooov\<beta> \<union> InV 2 (x # xs)"
      "dn\<alpha> \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)" "dn\<beta> \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      unfolding Val by (auto simp: InV_Cons_Val)
    show ?thesis using IH unfolding MM sets by (intro exI[of _ dn'] exI[of _ bufs']) simp
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from join_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = join_op_r (dn(k := dn k \<union> A)) attrs bufs" and
      wf1: "wf_joini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
              ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(k := dn k \<union> A)) attrs bufs" by blast+
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' bufs' where
      IH: "M2 = join_op_r dn' attrs bufs'"
      "wf_joini_r ((if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs) ((if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs)
         (ooov\<alpha> \<union> InV 1 xs) (ooov\<beta> \<union> InV 2 xs) \<alpha> \<beta> dn' attrs bufs'" by auto
    have sets: "(if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)"
      "(if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      "ooov\<alpha> \<union> InV 1 xs = ooov\<alpha> \<union> InV 1 (x # xs)" "ooov\<beta> \<union> InV 2 xs = ooov\<beta> \<union> InV 2 (x # xs)"
      unfolding Adv by (auto simp: InA_Cons_Adv)
    show ?thesis using IH unfolding MM sets by (intro exI[of _ dn'] exI[of _ bufs']) simp
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from join_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = join_op_r dn attrs bufs" and
      wf1: "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs" by blast+
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' bufs' where
      IH: "M2 = join_op_r dn' attrs bufs'"
      "wf_joini_r (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) (ooov\<alpha> \<union> InV 1 xs) (ooov\<beta> \<union> InV 2 xs) \<alpha> \<beta> dn' attrs bufs'" by auto
    show ?thesis using IH unfolding MM TS by (intro exI[of _ dn'] exI[of _ bufs']) simp
  qed
qed

section \<open>The completion capstone: claim delta\<close>

lemma join_op_r_steps_claims:
  "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs \<Longrightarrow> rvalid_inputs dn attrs is \<Longrightarrow>
   steps (join_op_r dn attrs bufs) is = (out, M) \<Longrightarrow>
   rvalid_claims (claims_of out) (SSJ dn\<alpha> dn\<beta> attrs) (SSJ (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) attrs)"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> dn bufs out M)
  case Nil then have "out = []" by simp
  then show ?case by (simp add: rvalid_claims_empty)
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (join_op_r dn attrs bufs) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (join_op_r dn attrs bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    from join_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = join_op_r dn attrs bufs1" and
      wf1: "wf_joini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn attrs bufs1" and
      cl1: "claims_of o1 = {}" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2) (SSJ dn\<alpha> dn\<beta> attrs) (SSJ (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) attrs)" .
    have step_claim: "rvalid_claims (claims_of (o1 @ o2)) (SSJ dn\<alpha> dn\<beta> attrs) (SSJ (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) attrs)"
      unfolding claims_of_append cl1 using IH by simp
    show ?thesis unfolding OUT Val using step_claim by simp
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from join_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = join_op_r (dn(k := dn k \<union> A)) attrs bufs" and
      wf1: "wf_joini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(k := dn k \<union> A)) attrs bufs" and
      cl1: "claims_of o1 = SSJ (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs - SSJ dn\<alpha> dn\<beta> attrs" by blast+
    have psc: "rvalid_claims (claims_of o1) (SSJ dn\<alpha> dn\<beta> attrs)
                 (SSJ (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs)"
      unfolding cl1 rvalid_claims_def SSJ_def by (cases "k = 1") (auto simp: JOIN_def)
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2)
                (SSJ (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs)
                (SSJ ((if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs) ((if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs) attrs)" .
    have trans: "rvalid_claims (claims_of o1 \<union> claims_of o2) (SSJ dn\<alpha> dn\<beta> attrs)
                (SSJ ((if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs) ((if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs) attrs)"
      by (rule rvalid_claims_trans[OF psc IH])
    have sets: "(if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)"
      "(if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      unfolding Adv by (auto simp: InA_Cons_Adv)
    show ?thesis unfolding OUT claims_of_append sets[symmetric] by (rule trans)
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from join_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = join_op_r dn attrs bufs" and o1e: "o1 = []" by blast+
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2) (SSJ dn\<alpha> dn\<beta> attrs) (SSJ (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) attrs)" .
    show ?thesis unfolding OUT TS o1e using IH by (simp add: claims_of_append)
  qed
qed

section \<open>Join-specific input validity: Adv claims are verdict-shaped\<close>

fun jvalid_inputs :: "(2 \<Rightarrow> ('a list \<times> nat) set) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (2, 'a) rinput list \<Rightarrow> bool" where
  "jvalid_inputs D attrs [] = True"
| "jvalid_inputs D attrs (rinput.Val k i v # is) = ((v, i) \<notin> D k \<and> length v = length (attrs k) \<and> jvalid_inputs D attrs is)"
| "jvalid_inputs D attrs (rinput.Adv k A # is) =
     (A \<inter> D k = {} \<and> (\<forall>(v,_) \<in> A. length v = length (attrs k)) \<and> jvalid_inputs (D(k := D k \<union> A)) attrs is)"
| "jvalid_inputs D attrs (rinput.TS tp ts # is) = jvalid_inputs D attrs is"

lemma jvalid_inputs_rvalid: "jvalid_inputs D attrs is \<Longrightarrow> rvalid_inputs D attrs is"
  by (induct D attrs "is" rule: jvalid_inputs.induct) auto

lemma JOIN_proj_right_unique:
  assumes dB: "distinct (attrs 2)"
  assumes u1: "(u, i) \<in> JOIN attrs C B" and u2: "(u, i) \<in> JOIN attrs C' B'"
  assumes lB: "\<And>w tp. (w, tp) \<in> B \<Longrightarrow> length w = length (attrs 2)"
  assumes lB': "\<And>w tp. (w, tp) \<in> B' \<Longrightarrow> length w = length (attrs 2)"
  shows "\<exists>w. (w, i) \<in> B \<and> (w, i) \<in> B'"
proof -
  from u1 obtain w where wB: "(w, i) \<in> B"
    and mw: "Map.empty(attrs 2 [\<mapsto>] w) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 2))"
    by (auto simp: JOIN_def)
  from u2 obtain w' where wB': "(w', i) \<in> B'"
    and mw': "Map.empty(attrs 2 [\<mapsto>] w') = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 2))"
    by (auto simp: JOIN_def)
  have "w = w'"
  proof (rule map_upds_eqD[of "attrs 2" w w'])
    show "length (attrs 2) = length w" using lB[OF wB] by simp
    show "length w = length w'" using lB[OF wB] lB'[OF wB'] by simp
    show "distinct (attrs 2)" by (rule dB)
    show "[attrs 2 [\<mapsto>] w] = [attrs 2 [\<mapsto>] w']" using mw mw' by simp
  qed
  then show ?thesis using wB wB' by auto
qed

section \<open>The completion capstone: output validity\<close>

lemma join_op_r_steps_vo:
  "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs \<Longrightarrow> jvalid_inputs dn attrs is \<Longrightarrow>
   (\<forall>(v,_) \<in> dn\<alpha>. length v = length (attrs 1)) \<Longrightarrow> (\<forall>(v,_) \<in> dn\<beta>. length v = length (attrs 2)) \<Longrightarrow>
   steps (join_op_r dn attrs bufs) is = (out, M) \<Longrightarrow>
   rvalid_outputs (SSJ dn\<alpha> dn\<beta> attrs) (length (sane_union (attrs 1) (attrs 2))) out"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> dn bufs out M)
  case Nil then have "out = []" by simp
  then show ?case by simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (join_op_r dn attrs bufs) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (join_op_r dn attrs bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(5) decomp by simp
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" and dist1: "distinct (attrs 1)" and dist2: "distinct (attrs 2)"
    using Cons.prems(1) unfolding wf_joini_r_def by simp_all
  note ldn\<alpha> = Cons.prems(3) and ldn\<beta> = Cons.prems(4)
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and notin: "(v, i) \<notin> dn k" and vit: "jvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    from join_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = join_op_r dn attrs bufs1" and
      wf1: "wf_joini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn attrs bufs1" and      setout1: "set o1 = (\<lambda>(u, j). routput.Val j u) `
                 (if k = 1 then JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - JOIN attrs ooov\<alpha> ooov\<beta>
                            else JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - JOIN attrs ooov\<alpha> ooov\<beta>)" by auto
    have sub1: "set o1 \<subseteq> (\<lambda>(u, j). routput.Val j u) `
                 (if k = 1 then JOIN attrs {(v, i)} ooov\<beta> else JOIN attrs ooov\<alpha> {(v, i)})"
    proof -
      have "(if k = 1 then JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - JOIN attrs ooov\<alpha> ooov\<beta>
                       else JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - JOIN attrs ooov\<alpha> ooov\<beta>)
          \<subseteq> (if k = 1 then JOIN attrs {(v, i)} ooov\<beta> else JOIN attrs ooov\<alpha> {(v, i)})"
      proof (cases "k = 1")
        case True
        have "JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta> = JOIN attrs ooov\<alpha> ooov\<beta> \<union> JOIN attrs {(v, i)} ooov\<beta>"
          using JOIN_Un_left[of attrs ooov\<alpha> "{(v, i)}" ooov\<beta>] by auto
        then show ?thesis using True by auto
      next
        case False
        have "JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>) = JOIN attrs ooov\<alpha> ooov\<beta> \<union> JOIN attrs ooov\<alpha> {(v, i)}"
          using JOIN_Un_right[of attrs ooov\<alpha> ooov\<beta> "{(v, i)}"] by auto
        then show ?thesis using False by auto
      qed
      then show ?thesis unfolding setout1 by (rule image_mono)
    qed
    have vo1:
"rvalid_outputs (SSJ dn\<alpha> dn\<beta> attrs) (length (sane_union (attrs 1) (attrs 2))) o1"
    proof (rule rvalid_outputs_all_Val_gen, clarify)
      fix xo assume "xo \<in> set o1"
      then obtain u j where uj: "(u, j) \<in> (if k = 1 then JOIN attrs {(v, i)} ooov\<beta> else JOIN attrs ooov\<alpha> {(v, i)})"
        and xoeq: "xo = routput.Val j u" using sub1 by auto
      have lenu: "length u = length (sane_union (attrs 1) (attrs 2))" using uj by (auto simp: JOIN_def split: if_splits)
      have ji: "j = i" using uj by (auto simp: JOIN_def split: if_splits)
      have notSS: "(u, j) \<notin> SSJ dn\<alpha> dn\<beta> attrs"
      proof (cases "k = 1")
        case True
        then have uJ: "(u, i) \<in> JOIN attrs {(v, i)} ooov\<beta>" using uj ji by simp
        have "(v, i) \<notin> dn\<alpha>" using notin dn1 True by simp
        moreover have "(u, i) \<in> JOIN attrs dn\<alpha> dn\<beta> \<Longrightarrow> (v, i) \<in> dn\<alpha>"
        proof -
          assume uD: "(u, i) \<in> JOIN attrs dn\<alpha> dn\<beta>"
          have "\<exists>v''. (v'', i) \<in> {(v, i)} \<and> (v'', i) \<in> dn\<alpha>"
          proof (rule JOIN_proj_left_unique[OF dist1 uJ uD])
            fix v' tp assume "(v', tp) \<in> {(v, i)}" then show "length v' = length (attrs 1)" using len_v True by auto
          next
            fix v' tp assume "(v', tp) \<in> dn\<alpha>" then show "length v' = length (attrs 1)" using ldn\<alpha> by auto
          qed
          then show "(v, i) \<in> dn\<alpha>" by auto
        qed
        ultimately show ?thesis unfolding SSJ_def using ji by auto
      next
        case False
        then have k2: "k = 2" using not1_2_eq_2 by blast
        then have uJ: "(u, i) \<in> JOIN attrs ooov\<alpha> {(v, i)}" using uj ji by simp
        have "(v, i) \<notin> dn\<beta>" using notin dn2 k2 by simp
        moreover have "(u, i) \<in> JOIN attrs dn\<alpha> dn\<beta> \<Longrightarrow> (v, i) \<in> dn\<beta>"
        proof -
          assume uD: "(u, i) \<in> JOIN attrs dn\<alpha> dn\<beta>"
          have "\<exists>w''. (w'', i) \<in> {(v, i)} \<and> (w'', i) \<in> dn\<beta>"
          proof (rule JOIN_proj_right_unique[OF dist2 uJ uD])
            fix w' tp assume "(w', tp) \<in> {(v, i)}" then show "length w' = length (attrs 2)" using len_v k2 by auto
          next
            fix w' tp assume "(w', tp) \<in> dn\<beta>" then show "length w' = length (attrs 2)" using ldn\<beta> by auto
          qed
          then show "(v, i) \<in> dn\<beta>" by auto
        qed
        ultimately show ?thesis unfolding SSJ_def using ji by auto
      qed
      show "\<exists>j w. xo = routput.Val j w \<and> (w, j) \<notin> SSJ dn\<alpha> dn\<beta> attrs \<and> length w = length (sane_union (attrs 1) (attrs 2))"
        using xoeq lenu notSS by blast
    qed
    from Cons.hyps[OF wf1 vit Cons.prems(3) Cons.prems(4) s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSJ dn\<alpha> dn\<beta> attrs) (length (sane_union (attrs 1) (attrs 2))) o2" .
    have cl1: "claims_of o1 = {}"
      using join_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] by auto
    show ?thesis unfolding OUT rvalid_outputs_append_iff using vo1 vo2 cl1 by (simp add: rout_D_conv)
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and lenA: "\<forall>(v,_) \<in> A. length v = length (attrs k)"
      and vit: "jvalid_inputs (dn(k := dn k \<union> A)) attrs xs" using Cons.prems(2) unfolding Adv by auto
    from join_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = join_op_r (dn(k := dn k \<union> A)) attrs bufs" and
      wf1: "wf_joini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(k := dn k \<union> A)) attrs bufs" and
      out1: "o1 = [routput.Adv (SSJ (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs - SSJ dn\<alpha> dn\<beta> attrs)]" and
      cl1: "claims_of o1 = SSJ (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs - SSJ dn\<alpha> dn\<beta> attrs" by blast+
    have vo1: "rvalid_outputs (SSJ dn\<alpha> dn\<beta> attrs) (length (sane_union (attrs 1) (attrs 2))) o1"
      unfolding out1 by auto
    have psc: "rvalid_claims (claims_of o1) (SSJ dn\<alpha> dn\<beta> attrs) (SSJ (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs)"
      unfolding cl1 rvalid_claims_def SSJ_def by (cases "k = 1") (auto simp: JOIN_def)
    have len\<alpha>': "\<forall>(v,_) \<in> (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>). length v = length (attrs 1)"
      using ldn\<alpha> lenA dn1 by (cases "k = 1") (auto dest: not1_2_eq_2)
    have len\<beta>': "\<forall>(v,_) \<in> (if k = 2 then dn\<beta> \<union> A else dn\<beta>). length v = length (attrs 2)"
      using ldn\<beta> lenA dn2 by (cases "k = 2") (auto dest: not1_2_eq_2)
    from Cons.hyps[OF wf1 vit len\<alpha>' len\<beta>' s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSJ (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs) (length (sane_union (attrs 1) (attrs 2))) o2" .
    show ?thesis unfolding OUT rvalid_outputs_append_iff rout_D_rvalid_claims[OF psc] using vo1 vo2 by blast
  next
    case (TS i t)
    have vit: "jvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from join_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = join_op_r dn attrs bufs" and o1e: "o1 = []" by blast+
    from Cons.hyps[OF Cons.prems(1) vit Cons.prems(3) Cons.prems(4) s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSJ dn\<alpha> dn\<beta> attrs) (length (sane_union (attrs 1) (attrs 2))) o2" .
    show ?thesis unfolding OUT TS o1e using vo2 by simp
  qed
qed

section \<open>Join input validity with per-verdict freshness (no re-arrival)\<close>

fun jok_inputs :: "(2 \<Rightarrow> ('a list \<times> nat) set) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
     \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (2, 'a) rinput list \<Rightarrow> bool" where
  "jok_inputs dn ooov\<alpha> ooov\<beta> attrs [] = True"
| "jok_inputs dn ooov\<alpha> ooov\<beta> attrs (rinput.Val k i v # is) =
     ((v, i) \<notin> dn k \<and> length v = length (attrs k) \<and> (if k = 1 then (v, i) \<notin> ooov\<alpha> else (v, i) \<notin> ooov\<beta>) \<and>
      jok_inputs dn (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) attrs is)"
| "jok_inputs dn ooov\<alpha> ooov\<beta> attrs (rinput.Adv k A # is) =
     (A \<inter> dn k = {} \<and> (\<forall>(v,_) \<in> A. length v = length (attrs k)) \<and> jok_inputs (dn(k := dn k \<union> A)) ooov\<alpha> ooov\<beta> attrs is)"
| "jok_inputs dn ooov\<alpha> ooov\<beta> attrs (rinput.TS tp ts # is) = jok_inputs dn ooov\<alpha> ooov\<beta> attrs is"

lemma jok_inputs_jvalid: "jok_inputs dn ooov\<alpha> ooov\<beta> attrs is \<Longrightarrow> jvalid_inputs dn attrs is"
  by (induct dn ooov\<alpha> ooov\<beta> attrs "is" rule: jok_inputs.induct) auto

lemma jok_inputs_rvalid: "jok_inputs dn ooov\<alpha> ooov\<beta> attrs is \<Longrightarrow> rvalid_inputs dn attrs is"
  using jok_inputs_jvalid jvalid_inputs_rvalid by blast

lemma JOIN_disjoint_singleton_left:
  assumes dA: "distinct (attrs 1)" and lv: "length v = length (attrs 1)"
  assumes lA: "\<And>v' tp. (v', tp) \<in> A \<Longrightarrow> length v' = length (attrs 1)"
  assumes notin: "(v, i) \<notin> A"
  shows "JOIN attrs {(v, i)} B \<inter> JOIN attrs A B' = {}"
proof (rule ccontr)
  assume "JOIN attrs {(v, i)} B \<inter> JOIN attrs A B' \<noteq> {}"
  then obtain u j where c1: "(u, j) \<in> JOIN attrs {(v, i)} B" and c2: "(u, j) \<in> JOIN attrs A B'" by auto
  have "j = i" using c1 by (auto simp: JOIN_def)
  then have c1': "(u, i) \<in> JOIN attrs {(v, i)} B" and c2': "(u, i) \<in> JOIN attrs A B'" using c1 c2 by auto
  have "\<exists>v''. (v'', i) \<in> {(v, i)} \<and> (v'', i) \<in> A"
  proof (rule JOIN_proj_left_unique[OF dA c1' c2'])
    fix v' tp assume "(v', tp) \<in> {(v, i)}" then show "length v' = length (attrs 1)" using lv by auto
  next
    fix v' tp assume "(v', tp) \<in> A" then show "length v' = length (attrs 1)" using lA by auto
  qed
  then show False using notin by auto
qed

lemma JOIN_disjoint_singleton_right:
  assumes dB: "distinct (attrs 2)" and lv: "length v = length (attrs 2)"
  assumes lB: "\<And>w' tp. (w', tp) \<in> B \<Longrightarrow> length w' = length (attrs 2)"
  assumes notin: "(v, i) \<notin> B"
  shows "JOIN attrs C {(v, i)} \<inter> JOIN attrs C' B = {}"
proof (rule ccontr)
  assume "JOIN attrs C {(v, i)} \<inter> JOIN attrs C' B \<noteq> {}"
  then obtain u j where c1: "(u, j) \<in> JOIN attrs C {(v, i)}" and c2: "(u, j) \<in> JOIN attrs C' B" by auto
  have "j = i" using c1 by (auto simp: JOIN_def)
  then have c1': "(u, i) \<in> JOIN attrs C {(v, i)}" and c2': "(u, i) \<in> JOIN attrs C' B" using c1 c2 by auto
  have "\<exists>w''. (w'', i) \<in> {(v, i)} \<and> (w'', i) \<in> B"
  proof (rule JOIN_proj_right_unique[OF dB c1' c2'])
    fix w' tp assume "(w', tp) \<in> {(v, i)}" then show "length w' = length (attrs 2)" using lv by auto
  next
    fix w' tp assume "(w', tp) \<in> B" then show "length w' = length (attrs 2)" using lB by auto
  qed
  then show False using notin by auto
qed

section \<open>The completion capstone: verdict delta\<close>

lemma join_op_r_steps_vd:
  "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs \<Longrightarrow> rvalid_inputs dn attrs is \<Longrightarrow>
   steps (join_op_r dn attrs bufs) is = (out, M) \<Longrightarrow>
   {(w, j). routput.Val j w \<in> set out} = JOIN attrs (ooov\<alpha> \<union> InV 1 is) (ooov\<beta> \<union> InV 2 is) - JOIN attrs ooov\<alpha> ooov\<beta>"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> dn bufs out M)
  case Nil then have "out = []" by simp
  then show ?case by (simp add: JOIN_def)
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (join_op_r dn attrs bufs) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (join_op_r dn attrs bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have setout: "{(w, j). routput.Val j w \<in> set out}
      = {(w, j). routput.Val j w \<in> set o1} \<union> {(w, j). routput.Val j w \<in> set o2}"
    unfolding OUT by auto
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    from join_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = join_op_r dn attrs bufs1" and
      wf1: "wf_joini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn attrs bufs1" and
      setout1: "set o1 = (\<lambda>(u, j). routput.Val j u) `
                 (if k = 1 then JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - JOIN attrs ooov\<alpha> ooov\<beta>
                            else JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - JOIN attrs ooov\<alpha> ooov\<beta>)" by auto
    show ?thesis
    proof (cases "k = 1")
      case True
      have v1: "{(w, j). routput.Val j w \<in> set o1}
              = JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - JOIN attrs ooov\<alpha> ooov\<beta>"
        using setout1 True by (force simp: image_iff)
      from Cons.hyps[OF wf1 vit s2[unfolded M1]] True
      have ih: "{(w, j). routput.Val j w \<in> set o2}
              = JOIN attrs (insert (v, i) ooov\<alpha> \<union> InV 1 xs) (ooov\<beta> \<union> InV 2 xs) - JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta>"
        by simp
      have m0: "JOIN attrs ooov\<alpha> ooov\<beta> \<subseteq> JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta>" by (auto simp: JOIN_def)
      have m1: "JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta> \<subseteq> JOIN attrs (insert (v, i) ooov\<alpha> \<union> InV 1 xs) (ooov\<beta> \<union> InV 2 xs)"
        by (auto simp: JOIN_def)
      have argeq: "insert (v, i) ooov\<alpha> \<union> InV 1 xs = ooov\<alpha> \<union> InV 1 (x # xs)"
                  "ooov\<beta> \<union> InV 2 xs = ooov\<beta> \<union> InV 2 (x # xs)"
        unfolding Val True by (auto simp: InV_Cons_Val)
      have "{(w, j). routput.Val j w \<in> set out}
          = (JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - JOIN attrs ooov\<alpha> ooov\<beta>)
            \<union> (JOIN attrs (insert (v, i) ooov\<alpha> \<union> InV 1 xs) (ooov\<beta> \<union> InV 2 xs) - JOIN attrs (insert (v, i) ooov\<alpha>) ooov\<beta>)"
        unfolding setout v1 ih by simp
      also have "\<dots> = JOIN attrs (insert (v, i) ooov\<alpha> \<union> InV 1 xs) (ooov\<beta> \<union> InV 2 xs) - JOIN attrs ooov\<alpha> ooov\<beta>"
        using m0 m1 by blast
      finally show ?thesis unfolding argeq .
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      have v1: "{(w, j). routput.Val j w \<in> set o1}
              = JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - JOIN attrs ooov\<alpha> ooov\<beta>"
        using setout1 k2 by (force simp: image_iff)
      from Cons.hyps[OF wf1 vit s2[unfolded M1]] k2
      have ih: "{(w, j). routput.Val j w \<in> set o2}
              = JOIN attrs (ooov\<alpha> \<union> InV 1 xs) (insert (v, i) ooov\<beta> \<union> InV 2 xs) - JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>)"
        by simp
      have m0: "JOIN attrs ooov\<alpha> ooov\<beta> \<subseteq> JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>)" by (auto simp: JOIN_def)
      have m1: "JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>) \<subseteq> JOIN attrs (ooov\<alpha> \<union> InV 1 xs) (insert (v, i) ooov\<beta> \<union> InV 2 xs)"
        by (auto simp: JOIN_def)
      have argeq: "ooov\<alpha> \<union> InV 1 xs = ooov\<alpha> \<union> InV 1 (x # xs)"
                  "insert (v, i) ooov\<beta> \<union> InV 2 xs = ooov\<beta> \<union> InV 2 (x # xs)"
        unfolding Val k2 by (auto simp: InV_Cons_Val)
      have "{(w, j). routput.Val j w \<in> set out}
          = (JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - JOIN attrs ooov\<alpha> ooov\<beta>)
            \<union> (JOIN attrs (ooov\<alpha> \<union> InV 1 xs) (insert (v, i) ooov\<beta> \<union> InV 2 xs) - JOIN attrs ooov\<alpha> (insert (v, i) ooov\<beta>))"
        unfolding setout v1 ih by simp
      also have "\<dots> = JOIN attrs (ooov\<alpha> \<union> InV 1 xs) (insert (v, i) ooov\<beta> \<union> InV 2 xs) - JOIN attrs ooov\<alpha> ooov\<beta>"
        using m0 m1 by blast
      finally show ?thesis unfolding argeq .
    qed
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from join_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = join_op_r (dn(k := dn k \<union> A)) attrs bufs" and
      wf1: "wf_joini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(k := dn k \<union> A)) attrs bufs" and
      out1: "o1 = [routput.Adv (SSJ (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs - SSJ dn\<alpha> dn\<beta> attrs)]" by blast+
    have v1: "{(w, j). routput.Val j w \<in> set o1} = {}" unfolding out1 by simp
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have ih: "{(w, j). routput.Val j w \<in> set o2} = JOIN attrs (ooov\<alpha> \<union> InV 1 xs) (ooov\<beta> \<union> InV 2 xs) - JOIN attrs ooov\<alpha> ooov\<beta>" .
    show ?thesis unfolding setout v1 Adv using ih by simp
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from join_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = join_op_r dn attrs bufs" and o1e: "o1 = []" by blast+
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have ih: "{(w, j). routput.Val j w \<in> set o2} = JOIN attrs (ooov\<alpha> \<union> InV 1 xs) (ooov\<beta> \<union> InV 2 xs) - JOIN attrs ooov\<alpha> ooov\<beta>" .
    show ?thesis unfolding setout TS o1e using ih by simp
  qed
qed

section \<open>The completion capstone\<close>

lemma join_op_r_steps:
  assumes wf: "wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs"
  assumes ji: "jvalid_inputs dn attrs is"
  assumes ldn\<alpha>: "\<forall>(v,_) \<in> dn\<alpha>. length v = length (attrs 1)"
  assumes ldn\<beta>: "\<forall>(v,_) \<in> dn\<beta>. length v = length (attrs 2)"
  assumes step: "steps (join_op_r dn attrs bufs) is = (out, M)"
  shows "rvalid_outputs (SSJ dn\<alpha> dn\<beta> attrs) (length (sane_union (attrs 1) (attrs 2))) out \<and>
    (\<exists>dn' bufs'. M = join_op_r dn' attrs bufs' \<and>
      wf_joini_r (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) (ooov\<alpha> \<union> InV 1 is) (ooov\<beta> \<union> InV 2 is) \<alpha> \<beta> dn' attrs bufs') \<and>
    {(w, j). routput.Val j w \<in> set out} = JOIN attrs (ooov\<alpha> \<union> InV 1 is) (ooov\<beta> \<union> InV 2 is) - JOIN attrs ooov\<alpha> ooov\<beta> \<and>
    rvalid_claims (claims_of out) (SSJ dn\<alpha> dn\<beta> attrs) (SSJ (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) attrs)"
  using join_op_r_steps_vo[OF wf ji ldn\<alpha> ldn\<beta> step]
        join_op_r_steps_state[OF wf jvalid_inputs_rvalid[OF ji] step]
        join_op_r_steps_vd[OF wf jvalid_inputs_rvalid[OF ji] step]
        join_op_r_steps_claims[OF wf jvalid_inputs_rvalid[OF ji] step]
  by blast

end
