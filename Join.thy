theory Join
  imports
    Base
    "HOL-ex.Sketch_and_Explore"
begin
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

primcorec join_op :: "(2 \<Rightarrow> tp) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> 'a binary_operator" where
  "join_op f attrs bufs = Op (\<lambda>i. case i of 
    input.Val k i v \<Rightarrow> (
     let k' = (if k = 1 then 2 else 1);
         join_res = if k=1
           then join_with_buffer_rhs (attrs k) v (attrs k') (get_buf_epoch k' i bufs)
           else join_with_buffer_lhs (attrs k') (get_buf_epoch k' i bufs) (attrs k) v;
         bufs' = (if i \<ge> f k' then add_to_buf k i v bufs else bufs)
     in
      ((map (\<lambda>val. output.Val i val) join_res), join_op f attrs bufs'))
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2)
       in (if min (f 1) (f 2) < m then [output.Adv m] else [], join_op f' attrs (clean_up_buffer2 bufs (\<lambda>k'. if k = k' then 0 else i)))
   | input.TS i t \<Rightarrow> ([], join_op f attrs bufs))"

definition "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<longleftrightarrow>
  f (1 :: 2) = wm_\<alpha> \<and>
  f (2 :: 2) = wm_\<beta> \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  (\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1)) \<and>
  (\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2)) \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} = {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta>} \<and>
  {(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} = {(v, tp) \<in> ooov\<beta>. tp \<ge> wm_\<alpha>}"

lemma wf_joini_clean:
   "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow>
    wm_\<alpha>' = wm_\<alpha> \<Longrightarrow>
    wm_\<beta>' = wm_\<beta> \<Longrightarrow>
    (length o fst) ` ooov\<alpha>' \<subseteq> {length (fv_tra \<alpha>)} \<Longrightarrow>
    (length o fst) ` ooov\<beta>' \<subseteq> {length (fv_tra \<beta>)} \<Longrightarrow>
    \<forall>tp. tp \<ge> wm_\<alpha> \<longrightarrow> (\<forall>v. (v, tp) \<in> ooov\<beta> \<longleftrightarrow> (v, tp) \<in> ooov\<beta>') \<Longrightarrow>
    \<forall>tp. tp \<ge> wm_\<beta> \<longrightarrow> (\<forall>v. (v, tp) \<in> ooov\<alpha> \<longleftrightarrow> (v, tp) \<in> ooov\<alpha>') \<Longrightarrow>
   wf_joini wm_\<alpha>' wm_\<beta>' ooov\<alpha>' ooov\<beta>' \<alpha> \<beta> f attrs bufs"
  by (auto simp add: wf_joini_def)

definition "wf_join \<pi> \<alpha> \<beta> f attrs bufs \<longleftrightarrow>
  f (1 :: 2) = wm \<pi> \<alpha> \<and>
  f (2 :: 2) = wm \<pi> \<beta> \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} = {(v, tp) \<in> oooverdicts \<pi> \<alpha>. tp \<ge> wm \<pi> \<beta>} \<and>
  {(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} = {(v, tp) \<in> oooverdicts \<pi> \<beta>. tp \<ge> wm \<pi> \<alpha>}"

definition JOIN :: "(2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "JOIN attrs A B = {(u, i). length u = length (sane_union (attrs 1) (attrs 2)) \<and>
    (\<exists>v w. (v, i) \<in> A \<and> (w, i) \<in> B \<and>
    Map.empty(attrs 1 [\<mapsto>] v) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 1)) \<and>
    Map.empty(attrs 2 [\<mapsto>] w) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 2)))}"

lemma wf_joini_init: "wf_join \<pi> \<alpha> \<beta> f attrs bufs \<Longrightarrow>
  wf_joini (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f attrs bufs"
  unfolding wf_joini_def wf_join_def by (auto simp: oooverdicts_def)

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

lemma with_some_acc: "distinct a \<Longrightarrow>  x \<notin> set xs \<Longrightarrow> distinct xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
fold (join_keys (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [y])
= fold (join_keys (map_of (filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [y])"
  by (smt (verit, ccfv_threshold) filter_cong in_set_zip nth_mem split_beta)

lemma without_some_acc:  "distinct a \<Longrightarrow>  x \<notin> set xs \<Longrightarrow> distinct xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
fold (join_keys (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [])
= fold (join_keys (map_of (filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [])"
  by (smt (verit, ccfv_threshold) filter_cong in_set_zip nth_mem split_beta)

lemma fold_dangling_same_acc:  "distinct a \<Longrightarrow> x \<notin> set xs \<Longrightarrow> distinct xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
fold (join_keys (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)))) (zip xs ys) acc
= fold (join_keys (map_of (filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)))) (zip xs ys) acc"
  by (smt (verit, best) filter_cong in_set_zip nth_mem split_beta)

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

lemma join_op_step_Val:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow> if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i \<Longrightarrow> length v = length (attrs k) \<Longrightarrow>
   step (join_op f attrs bufs) (input.Val k i v) = (out, M) \<Longrightarrow>
   \<exists>bufs'. M = join_op f attrs bufs' \<and>
     wf_joini wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f attrs bufs' \<and>
     set out = (\<lambda>(v, i). output.Val i v) ` (if k = 1 then JOIN attrs {(v, i)} ooov\<beta> else JOIN attrs ooov\<alpha> {(v, i)})"
proof -
  assume wf: "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs"
    and wm_ge: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
    and len_v: "length v = length (attrs k)"
    and step: "step (join_op f attrs bufs) (input.Val k i v) = (out, M)"
  have wf1: "f 1 = wm_\<alpha>" and wf2: "f 2 = wm_\<beta>" and at1: "attrs 1 = fv_tra \<alpha>" and at2: "attrs 2 = fv_tra \<beta>"
    and l\<alpha>: "\<forall>(w,_) \<in> ooov\<alpha>. length w = length (attrs 1)"
    and l\<beta>: "\<forall>(w,_) \<in> ooov\<beta>. length w = length (attrs 2)"
    and b1: "{(w, tp). w \<in> case_option {} set (bufs 1 tp)} = {(w, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta>}"
    and b2: "{(w, tp). w \<in> case_option {} set (bufs 2 tp)} = {(w, tp) \<in> ooov\<beta>. tp \<ge> wm_\<alpha>}"
    using wf unfolding wf_joini_def by auto
  have dist1: "distinct (attrs 1)" and dist2: "distinct (attrs 2)" by (auto simp: at1 at2)
  show ?thesis
  proof (cases "k = 1")
    case k1: True
    have le: "wm_\<alpha> \<le> i" using wm_ge k1 by simp
    define bufs' where "bufs' = (if i \<ge> f 2 then add_to_buf 1 i v bufs else bufs)"
    have res: "step (join_op f attrs bufs) (input.Val k i v)
             = (map (output.Val i) (join_with_buffer_rhs (attrs 1) v (attrs 2) (get_buf_epoch 2 i bufs)),
                join_op f attrs (if i \<ge> f 2 then add_to_buf 1 i v bufs else bufs))"
      unfolding join_op.simps input.case Let_def by (simp add: k1)
    have M: "M = join_op f attrs bufs'" using step res by (simp add: bufs'_def)
    have out_eq: "out = map (output.Val i) (join_with_buffer_rhs (attrs 1) v (attrs 2) (get_buf_epoch 2 i bufs))"
      using step res by simp
    have gbe: "set (get_buf_epoch 2 i bufs) = {w. (w, i) \<in> ooov\<beta>}"
    proof -
      have mem: "w \<in> case_option {} set (bufs 2 i) \<longleftrightarrow> (w, i) \<in> ooov\<beta> \<and> i \<ge> wm_\<alpha>" for w
        using b2[THEN eqset_imp_iff, of "(w, i)"] by auto
      have "set (get_buf_epoch 2 i bufs) = case_option {} set (bufs 2 i)"
        by (simp add: get_buf_epoch_def split: option.splits)
      also have "... = {w. (w, i) \<in> ooov\<beta>}" using mem le by auto
      finally show ?thesis .
    qed
    have joinres: "set (join_with_buffer_rhs (attrs 1) v (attrs 2) (get_buf_epoch 2 i bufs))
                 = {u. \<exists>w. (w, i) \<in> ooov\<beta> \<and> join_tuple (attrs 1) v (attrs 2) w = Some u}"
      by (auto simp: set_join_with_buffer_rhs gbe)
    have JOINeq: "JOIN attrs {(v, i)} ooov\<beta> = {(u, i) |u w. (w, i) \<in> ooov\<beta> \<and> join_tuple (attrs 1) v (attrs 2) w = Some u}"
      using len_v k1 l\<beta> dist1 dist2 by (fastforce simp: JOIN_def join_tuple_Some)
    have new_wf: "wf_joini wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f attrs bufs'"
      unfolding wf_joini_def
    proof (intro conjI)
      show "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
        by (rule wf1, rule wf2, rule at1, rule at2)
      show "\<forall>(w,_) \<in> insert (v, i) ooov\<alpha>. length w = length (attrs 1)" using l\<alpha> len_v k1 by auto
      show "\<forall>(w,_) \<in> ooov\<beta>. length w = length (attrs 2)" by (rule l\<beta>)
      show "{(w, tp). w \<in> case_option {} set (bufs' 1 tp)} = {(w, tp) \<in> insert (v, i) ooov\<alpha>. tp \<ge> wm_\<beta>}"
      proof (cases "i \<ge> f 2")
        case True
        have "{(w, tp). w \<in> case_option {} set (bufs' 1 tp)} = insert (v, i) {(w, tp). w \<in> case_option {} set (bufs 1 tp)}"
          using True add_to_buf_contents[of 1 i v bufs] by (simp add: bufs'_def)
        then show ?thesis using b1 True wf2 by auto
      next
        case False
        then show ?thesis using b1 wf2 by (auto simp: bufs'_def)
      qed
      show "{(w, tp). w \<in> case_option {} set (bufs' 2 tp)} = {(w, tp) \<in> ooov\<beta>. tp \<ge> wm_\<alpha>}"
        using b2 by (auto simp: bufs'_def add_to_buf_alt)
    qed
    show ?thesis
    proof (intro exI[of _ bufs'] conjI)
      show "M = join_op f attrs bufs'" by (rule M)
      show "wf_joini wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f attrs bufs'"
        using new_wf k1 by simp
      show "set out = (\<lambda>(v, i). output.Val i v) ` (if k = 1 then JOIN attrs {(v, i)} ooov\<beta> else JOIN attrs ooov\<alpha> {(v, i)})"
        unfolding out_eq using k1 joinres JOINeq by (auto simp: image_iff)
    qed
  next
    case k2: False
    then have k2': "k = 2" using not1_2_eq_2 by blast
    have le: "wm_\<beta> \<le> i" using wm_ge k2 by simp
    define bufs' where "bufs' = (if i \<ge> f 1 then add_to_buf 2 i v bufs else bufs)"
    have res: "step (join_op f attrs bufs) (input.Val k i v)
             = (map (output.Val i) (join_with_buffer_lhs (attrs 1) (get_buf_epoch 1 i bufs) (attrs 2) v),
                join_op f attrs (if i \<ge> f 1 then add_to_buf 2 i v bufs else bufs))"
      unfolding join_op.simps input.case Let_def by (simp add: k2')
    have M: "M = join_op f attrs bufs'" using step res by (simp add: bufs'_def)
    have out_eq: "out = map (output.Val i) (join_with_buffer_lhs (attrs 1) (get_buf_epoch 1 i bufs) (attrs 2) v)"
      using step res by simp
    have gbe: "set (get_buf_epoch 1 i bufs) = {w. (w, i) \<in> ooov\<alpha>}"
    proof -
      have mem: "w \<in> case_option {} set (bufs 1 i) \<longleftrightarrow> (w, i) \<in> ooov\<alpha> \<and> i \<ge> wm_\<beta>" for w
        using b1[THEN eqset_imp_iff, of "(w, i)"] by auto
      have "set (get_buf_epoch 1 i bufs) = case_option {} set (bufs 1 i)"
        by (simp add: get_buf_epoch_def split: option.splits)
      also have "... = {w. (w, i) \<in> ooov\<alpha>}" using mem le by auto
      finally show ?thesis .
    qed
    have joinres: "set (join_with_buffer_lhs (attrs 1) (get_buf_epoch 1 i bufs) (attrs 2) v)
                 = {u. \<exists>w. (w, i) \<in> ooov\<alpha> \<and> join_tuple (attrs 1) w (attrs 2) v = Some u}"
      by (auto simp: set_join_with_buffer_lhs gbe)
    have JOINeq: "JOIN attrs ooov\<alpha> {(v, i)} = {(u, i) |u w. (w, i) \<in> ooov\<alpha> \<and> join_tuple (attrs 1) w (attrs 2) v = Some u}"
      using len_v k2' l\<alpha> dist1 dist2 by (fastforce simp: JOIN_def join_tuple_Some)
    have new_wf: "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f attrs bufs'"
      unfolding wf_joini_def
    proof (intro conjI)
      show "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
        by (rule wf1, rule wf2, rule at1, rule at2)
      show "\<forall>(w,_) \<in> ooov\<alpha>. length w = length (attrs 1)" by (rule l\<alpha>)
      show "\<forall>(w,_) \<in> insert (v, i) ooov\<beta>. length w = length (attrs 2)" using l\<beta> len_v k2' by auto
      show "{(w, tp). w \<in> case_option {} set (bufs' 1 tp)} = {(w, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta>}"
        using b1 by (auto simp: bufs'_def add_to_buf_alt)
      show "{(w, tp). w \<in> case_option {} set (bufs' 2 tp)} = {(w, tp) \<in> insert (v, i) ooov\<beta>. tp \<ge> wm_\<alpha>}"
      proof (cases "i \<ge> f 1")
        case True
        have "{(w, tp). w \<in> case_option {} set (bufs' 2 tp)} = insert (v, i) {(w, tp). w \<in> case_option {} set (bufs 2 tp)}"
          using True add_to_buf_contents[of 2 i v bufs] by (simp add: bufs'_def)
        then show ?thesis using b2 True wf1 by auto
      next
        case False
        then show ?thesis using b2 wf1 by (auto simp: bufs'_def)
      qed
    qed
    show ?thesis
    proof (intro exI[of _ bufs'] conjI)
      show "M = join_op f attrs bufs'" by (rule M)
      show "wf_joini wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f attrs bufs'"
        using new_wf k2' by simp
      show "set out = (\<lambda>(v, i). output.Val i v) ` (if k = 1 then JOIN attrs {(v, i)} ooov\<beta> else JOIN attrs ooov\<alpha> {(v, i)})"
        unfolding out_eq using k2' joinres JOINeq by (auto simp: image_iff)
    qed
  qed
qed

lemma join_op_step_TS:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow>
   step (join_op f attrs bufs) (input.TS i ts) = (out, M) \<Longrightarrow>
   M = join_op f attrs bufs \<and> wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<and> out = []"
  unfolding join_op.simps input.case by blast

lemma join_op_step_Adv:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow> if k = 1 then wm_\<alpha> < i else wm_\<beta> < i \<Longrightarrow>
   step (join_op f attrs bufs) (input.Adv k i) = (out, M) \<Longrightarrow>
   \<exists>f' bufs'. M = join_op f' attrs bufs' \<and>
     (let wm_\<alpha>' = (if k = 1 then i else wm_\<alpha>); wm_\<beta>' = (if k = 2 then i else wm_\<beta>) in
     wf_joini wm_\<alpha>' wm_\<beta>' {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> j \<ge> i}
       {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> j \<ge> i} \<alpha> \<beta> f' attrs bufs' \<and>
     out = (if min wm_\<alpha>' wm_\<beta>' > min wm_\<alpha> wm_\<beta> then [output.Adv (min wm_\<alpha>' wm_\<beta>')] else [])) \<and>
     f' = f(k := i) \<and>
     bufs' = clean_up_buffer2 bufs (\<lambda>k'. if k = k' then 0 else i)"
proof -
  assume wf: "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs"
    and wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i"
    and step: "step (join_op f attrs bufs) (input.Adv k i) = (out, M)"
  have wf': "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
    "\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1)"
    "\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2)"
    "{(v, tp). v \<in> case_option {} set (bufs 1 tp)} = {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta>}"
    "{(v, tp). v \<in> case_option {} set (bufs 2 tp)} = {(v, tp) \<in> ooov\<beta>. tp \<ge> wm_\<alpha>}"
    using wf unfolding wf_joini_def by auto
  define f' where "f' = f(k := i)"
  define bufs' where "bufs' = clean_up_buffer2 bufs (\<lambda>k'. if k = k' then 0 else i)"
  have f'1: "f' 1 = (if k = 1 then i else wm_\<alpha>)" using wf'(1) by (simp add: f'_def)
  have f'2: "f' 2 = (if k = 2 then i else wm_\<beta>)" using wf'(2) by (simp add: f'_def)
  have M: "M = join_op f' attrs bufs'"
    using step unfolding join_op.simps input.case Let_def f'_def bufs'_def by simp
  have out_eq: "out = (if min (f 1) (f 2) < min (f' 1) (f' 2) then [output.Adv (min (f' 1) (f' 2))] else [])"
    using step unfolding join_op.simps input.case Let_def f'_def by simp
  have cu: "case_option {} set (bufs' c tp)
            = (if tp \<ge> (if k = c then 0 else i) then case_option {} set (bufs c tp) else {})" for c tp
    by (auto simp: bufs'_def split: option.splits)
  have new_wf: "wf_joini (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)
      {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> j \<ge> i} {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> j \<ge> i} \<alpha> \<beta> f' attrs bufs'"
    unfolding wf_joini_def
  proof (intro conjI)
    show "f' 1 = (if k = 1 then i else wm_\<alpha>)" by (rule f'1)
    show "f' 2 = (if k = 2 then i else wm_\<beta>)" by (rule f'2)
    show "attrs 1 = fv_tra \<alpha>" by (rule wf'(3))
    show "attrs 2 = fv_tra \<beta>" by (rule wf'(4))
    show "\<forall>(v,_) \<in> {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> j \<ge> i}. length v = length (attrs 1)"
      using wf'(5) by auto
    show "\<forall>(v,_) \<in> {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> j \<ge> i}. length v = length (attrs 2)"
      using wf'(6) by auto
    show "{(v, tp). v \<in> case_option {} set (bufs' 1 tp)}
        = {(v, tp) \<in> {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> j \<ge> i}. tp \<ge> (if k = 2 then i else wm_\<beta>)}"
      using wf'(7) wm_gt by (cases "k = 1") (auto simp: cu dest!: not1_2_eq_2)
    show "{(v, tp). v \<in> case_option {} set (bufs' 2 tp)}
        = {(v, tp) \<in> {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> j \<ge> i}. tp \<ge> (if k = 1 then i else wm_\<alpha>)}"
      using wf'(8) wm_gt by (cases "k = 1") (auto simp: cu dest!: not1_2_eq_2)
  qed
  show ?thesis
  proof (intro exI[of _ f'] exI[of _ bufs'] conjI)
    show "M = join_op f' attrs bufs'" by (rule M)
    show "let wm_\<alpha>' = (if k = 1 then i else wm_\<alpha>); wm_\<beta>' = (if k = 2 then i else wm_\<beta>) in
       wf_joini wm_\<alpha>' wm_\<beta>' {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> j \<ge> i} {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> j \<ge> i} \<alpha> \<beta> f' attrs bufs' \<and>
       out = (if min wm_\<alpha>' wm_\<beta>' > min wm_\<alpha> wm_\<beta> then [output.Adv (min wm_\<alpha>' wm_\<beta>')] else [])"
      unfolding Let_def using new_wf out_eq wf'(1,2) f'1 f'2 by simp
    show "f' = f(k := i)" by (simp add: f'_def)
    show "bufs' = clean_up_buffer2 bufs (\<lambda>k'. if k = k' then 0 else i)" by (simp add: bufs'_def)
  qed
qed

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

lemma wf_joini_length_\<alpha>:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow> valid_inputs f attrs is \<Longrightarrow>
   (length \<circ> fst) ` (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) \<subseteq> {length (fv_tra \<alpha>)}"
  by (auto simp: wf_joini_def dest: valid_inputs_Val_length)

lemma wf_joini_length_\<beta>:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow> valid_inputs f attrs is \<Longrightarrow>
   (length \<circ> fst) ` (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) \<subseteq> {length (fv_tra \<beta>)}"
  by (auto simp: wf_joini_def dest: valid_inputs_Val_length)

lemma JOIN_Un_L: "JOIN attrs (A \<union> B) C = JOIN attrs A C \<union> JOIN attrs B C"
  by (auto simp: JOIN_def)

lemma JOIN_Un_R: "JOIN attrs C (A \<union> B) = JOIN attrs C A \<union> JOIN attrs C B"
  by (auto simp: JOIN_def)

lemma JOIN_insert_L: "JOIN attrs (insert x A) C = JOIN attrs {x} C \<union> JOIN attrs A C"
  by (auto simp: JOIN_def)

lemma JOIN_insert_R: "JOIN attrs C (insert x A) = JOIN attrs C {x} \<union> JOIN attrs C A"
  by (auto simp: JOIN_def)

lemma join_op_steps:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow> valid_inputs f attrs is \<Longrightarrow>
   steps (join_op f attrs bufs) is = (out, M) \<Longrightarrow>
   valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>f' bufs'. M = join_op f' attrs bufs' \<and>
     wf_joini
     (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
     (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) 
     (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is})
     (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f' attrs bufs') \<and>
   {(v, i). output.Val i v \<in> set out} = JOIN attrs {(v,i). input.Val 1 i v \<in> set is} ooov\<beta> \<union>
      JOIN attrs ooov\<alpha> {(v,i). input.Val 2 i v \<in> set is} \<union>
      JOIN attrs {(v,i). input.Val 1 i v \<in> set is} {(v,i). input.Val 2 i v \<in> set is} \<and>
   valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) )"
proof (induct f attrs "is" arbitrary: bufs out M wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> rule: valid_inputs.induct)
  case (2 f attrs k i v "is")
  then have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (simp_all add: wf_joini_def)
  then obtain out' M' where out'_M': "step (join_op f attrs bufs) (input.Val k i v) = (out', M')"
    by fastforce
  then obtain bufs' where step1: "M' = join_op f attrs bufs'"
     "wf_joini wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f attrs bufs'"
     "set out' = (\<lambda>(v,i). output.Val i v) ` (if k = 1 then JOIN attrs {(v, i)} ooov\<beta> else JOIN attrs ooov\<alpha> {(v, i)})"
    using 2(3) join_op_step_Val[where k=k and i=i and v=v and out=out' and M=M', OF 2(2)]
    by (auto simp: wm_alt dest!: not1_2_eq_2 split: if_splits)
  then have len_out': "Val i u \<in> set out' \<Longrightarrow> length u = length (sane_union (attrs 1) (attrs 2))" for i u unfolding JOIN_def
    by (auto split: if_splits)
  from 2(3) 2(1)[OF step1(2) _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
    "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) (fst (steps (join_op f attrs bufs') is))"
    "snd (steps (join_op f attrs bufs') is) = join_op f'' attrs bufs''"
    "wf_joini (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))
       ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(v, i). input.Val 1 i v \<in> set is})
       ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(v, i). input.Val 2 i v \<in> set is})
       \<alpha> \<beta> f'' attrs bufs''"
    "{(v, i). output.Val i v \<in> set (fst (steps (join_op f attrs bufs') is))} =
        JOIN attrs {(v, i). input.Val 1 i v \<in> set is} (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union>
        JOIN attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) {(v, i). input.Val 2 i v \<in> set is} \<union>
        JOIN attrs {(v,i). input.Val 1 i v \<in> set is} {(v,i). input.Val 2 i v \<in> set is}"
    "valid_Adv
     {i. output.Adv i \<in> set (fst (steps (join_op f attrs bufs') is))}
     (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
       (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
    by auto
  have *: "ooov \<union> {(v, i). input.Val k i v \<in> set is} =
    ooov \<union> {a. input.Val k (snd a) (fst a) \<in> set is}" for ooov k 
    by auto
  have **: "{(v',i'). input.Val k' i' v' \<in> set (input.Val k i v # is)} = 
    (if k = k' then insert (v, i) {a. input.Val k' (snd a) (fst a) \<in> set is} else {a. input.Val k' (snd a) (fst a) \<in> set is})" for k' :: 2
    by auto
  have out_eq: "out = out' @ fst (steps (join_op f attrs bufs') is)"
    and M_eq: "M = snd (steps (join_op f attrs bufs') is)"
    using 2(4) out'_M' step1(1) by (auto simp: steps_Cons split_beta)
  have ge: "min wm_\<alpha> wm_\<beta> \<le> i"
    using 2(3) wm_alt valid_inputs_Val_above[of f attrs "input.Val k i v # is" k i v]
    by (cases "k = 1") (auto simp: min_le_iff_disj dest!: not1_2_eq_2)
  have out'_val: "\<forall>x \<in> set out'. \<exists>u. x = output.Val i u \<and> length u = length (sane_union (attrs 1) (attrs 2))"
    using step1(3) len_out' by (cases "k = 1") (auto simp: image_iff JOIN_def)
  show ?case
    unfolding **
  proof (intro conjI, goal_cases VO EW JE VA)
    case VO
    have vo': "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out'"
      using out'_val ge by (intro valid_outputs_all_Val) auto
    have allv: "\<forall>x \<in> set out'. \<exists>va e. x = output.Val e va" using out'_val by auto
    show ?case unfolding out_eq using vo' steps(1) allv by (rule valid_outputs_append)
  next
    case EW
    show ?case
      using M_eq steps(2,3) by (intro exI[of _ f''] exI[of _ bufs'']) (auto simp: * dest!: not1_2_eq_2)
  next
    case JE
    have imgL: "{(u, j). output.Val j u \<in> set out'}
        = (if k = 1 then JOIN attrs {(v, i)} ooov\<beta> else JOIN attrs ooov\<alpha> {(v, i)})"
      using step1(3) by (force simp: image_iff)
    have bnd: "{a. input.Val k' (snd a) (fst a) \<in> set is} = {(v', i'). input.Val k' i' v' \<in> set is}" for k' :: 2
      by auto
    have split: "{(u, j). output.Val j u \<in> set out}
        = {(u, j). output.Val j u \<in> set out'}
          \<union> {(u, j). output.Val j u \<in> set (fst (steps (join_op f attrs bufs') is))}"
      unfolding out_eq set_append by blast
    show ?case
      unfolding split imgL steps(4) bnd[of 1] bnd[of 2]
      by (cases "k = 1") (auto simp: JOIN_def dest!: not1_2_eq_2)
  next
    case VA
    show ?case
      unfolding out_eq using steps(5) out'_val by (auto simp: valid_Adv_def)
  qed
next
  case (3 f attrs k i "is")
  let ?wm_\<alpha> = "if k = 1 then i else wm_\<alpha>"
  let ?wm_\<beta> = "if k = 2 then i else wm_\<beta>"
  let ?m = "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)"
  from 3 have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (simp_all add: wf_joini_def)
  then obtain out' M' where out'_M': 
    "step (join_op f attrs bufs) (input.Adv k i) = (out', M')"
    by simp
  then obtain f' bufs' where step1:
    "M' = join_op f' attrs bufs'"
    "wf_joini ?wm_\<alpha> ?wm_\<beta> {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> i \<le> j} {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> i \<le> j} \<alpha> \<beta> f' attrs bufs'"
    "out' = (if ?m > min wm_\<alpha> wm_\<beta> then [output.Adv ?m] else [])"
    and f'_f: "f' = f(k := i)"
    and bufs'_buf: "bufs' = clean_up_buffer2 bufs (\<lambda>k'. if k = k' then 0 else i)"
    using 3(3) join_op_step_Adv[OF 3(2) _ out'_M']
    by (auto simp: wm_alt clean_up_buffer2_def Let_def dest!: not1_2_eq_2 split: if_splits)
  have set_out: "set out = (if ?m > min wm_\<alpha> wm_\<beta> then {output.Adv ?m} else {}) \<union> set (fst (steps (join_op f' attrs bufs') is))"
    using 3(4) out'_M' step1(3)
    unfolding steps_Cons
    by (auto simp add: Let_def split_beta f'_f bufs'_buf)
  from 3(3) 3(1)[OF step1(2)[unfolded f'_f] _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
     "valid_outputs ?m (length (sane_union (attrs 1) (attrs 2))) (fst (steps (join_op f' attrs bufs') is))"
     "snd (steps (join_op f' attrs bufs') is) = join_op f'' attrs bufs''"
     "wf_joini
            (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
            (Max (insert (if k = 2 then i else wm_\<beta>) {ia.  input.Adv 2 ia \<in> set (input.Adv k i # is)}))
            ({(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> i \<le> j} \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)})
            ({(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> i \<le> j} \<union> {(v, ia).  input.Val 2 ia v  \<in> set (input.Adv k i # is)})
            \<alpha> \<beta> f'' attrs bufs''"
    "{(v, i). output.Val i v \<in> set (fst (steps (join_op f' attrs bufs') is))} =
        JOIN attrs {(v, i). input.Val 1 i v \<in> set is} {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> i \<le> j} \<union>
        JOIN attrs {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> i \<le> j} {(v, i). input.Val 2 i v \<in> set is} \<union>
        JOIN attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is}"
    "valid_Adv {ia. output.Adv ia \<in> set (fst (steps (join_op f' attrs bufs') is))}
     (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))
     (min (Max (insert (if k = 1 then i else wm_\<alpha>) {i. input.Adv 1 i \<in> set is}))
       (Max (insert (if k = 2 then i else wm_\<beta>) {i. input.Adv 2 i \<in> set is})))"
    by (auto simp del: fun_upd_apply simp add: f'_f Collect_disj_eq split: if_splits)
  have vout: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out"
    using steps(1) step1(3) 3(3)
      3(4)[symmetric, THEN arg_cong[where f = fst]]
      out'_M'[symmetric, THEN arg_cong[where f = fst]]
    by (auto simp: steps_Cons split_beta f'_f bufs'_buf wm_alt split: if_splits)
  have M_eq: "M = join_op f'' attrs bufs''"
    using 3(4) out'_M' step1(1) steps(2) by (auto simp: steps_Cons split_beta)
  show ?case
  proof (intro conjI, goal_cases VO EW JE VA)
    case VO
    show ?case by (rule vout)
  next
    case EW
    have wf: "wf_joini (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
        (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))
        (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)})
        (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f'' attrs bufs''"
    proof (rule wf_joini_clean[OF steps(3)], goal_cases wm\<alpha> wm\<beta> len\<alpha> len\<beta> mem\<beta> mem\<alpha>)
      case wm\<alpha>
      show ?case
        using 3(3) [[simproc add: finite_Collect]]
        by (cases "k = 1")
           (auto simp: wm_alt insert_Collect_compr max.absorb2 Max_ge_iff finite_vimageI inj_on_def)
    next
      case wm\<beta>
      show ?case
        using 3(3) [[simproc add: finite_Collect]]
        by (cases "k = 1")
           (auto simp: wm_alt insert_Collect_compr max.absorb2 Max_ge_iff finite_vimageI inj_on_def)
    next
      case len\<alpha> then show ?case by (rule wf_joini_length_\<alpha>[OF 3(2) 3(3)])
    next
      case len\<beta> then show ?case by (rule wf_joini_length_\<beta>[OF 3(2) 3(3)])
    next
      case mem\<beta>
      show ?case
      proof (cases "k = 1")
        case True
        have "i \<le> Max (insert i {ia. input.Adv 1 ia \<in> set is})"
          using [[simproc add: finite_Collect]] by (simp add: Max_ge_iff finite_vimageI inj_on_def)
        with True show ?thesis by (auto simp: insert_Collect_compr)
      next
        case False
        then show ?thesis by (auto simp: insert_Collect_compr)
      qed
    next
      case mem\<alpha>
      show ?case
      proof (cases "k = 2")
        case True
        have "i \<le> Max (insert i {ia. input.Adv 2 ia \<in> set is})"
          using [[simproc add: finite_Collect]] by (simp add: Max_ge_iff finite_vimageI inj_on_def)
        with True show ?thesis by (auto simp: insert_Collect_compr)
      next
        case False
        then show ?thesis by (auto simp: insert_Collect_compr)
      qed
    qed
    show ?case using M_eq wf by blast
  next
    case JE
    have "{(v, i). output.Val i v \<in> set out}
        = {(v, i). output.Val i v \<in> set (fst (steps (join_op f' attrs bufs') is))}"
      unfolding set_out by (auto split: if_splits)
    then show ?case
      using steps(4) 3(3) valid_inputs_Val_above[of "f(k := i)" attrs "is" k]
      by (cases "k = 1") (auto simp: JOIN_def)
  next
    case VA
    show ?case
    proof (cases "min wm_\<alpha> wm_\<beta> < ?m")
      case True
      then show ?thesis
        using steps(5) True 3(3)
        unfolding set_out f'_f
        using [[simproc add: finite_Collect]]
        by (elim valid_Adv_mono)
           (auto simp: insert_Collect_compr finite_vimageI inj_on_def min_less_iff_disj wm_alt
                       Max_insert_insert split: if_splits)
    next
      case False
      then show ?thesis
        using steps(5) 3(3) unfolding set_out f'_f
        using [[simproc add: finite_Collect]]
        by (cases "k = 1")
           (auto simp: insert_Collect_compr min_less_iff_disj wm_alt not_less
                       max.absorb2 Max_ge_iff finite_vimageI inj_on_def split: if_splits)
    qed
  qed
next
  case (4 f attrs tp ts "is")
  obtain o1 M1 where s1: "step (join_op f attrs bufs) (input.TS tp ts) = (o1, M1)" by fastforce
  from join_op_step_TS[OF "4.prems"(1) s1] have e: "M1 = join_op f attrs bufs" "o1 = []" by auto
  from e s1 "4.prems"(3) have sis: "steps (join_op f attrs bufs) is = (out, M)" by (auto simp: steps_Cons)
  have vis: "valid_inputs f attrs is" using "4.prems"(2) by simp
  from 4(1)[OF "4.prems"(1) vis sis] show ?case by simp
qed auto

lemma wf_joinI: "wf_joini (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f attrs bufs \<Longrightarrow>
  wf_join \<pi> \<alpha> \<beta> f attrs bufs"
  by (auto simp: wf_joini_def wf_join_def)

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
  from va obtain va' where va_eq: "va = map (the \<circ> va') (fv_tra \<alpha>)"
    and mona': "ooomon \<pi> va' i \<alpha>" and doma': "FV_tra \<alpha> \<subseteq> dom va'"
    unfolding oooverdicts_def by auto
  from wb obtain wb' where wb_eq: "wb = map (the \<circ> wb') (fv_tra \<beta>)"
    and monb': "ooomon \<pi> wb' i \<beta>" and domb': "FV_tra \<beta> \<subseteq> dom wb'"
    unfolding oooverdicts_def by auto
  let ?v = "[fv_tra (Join \<alpha> \<beta>) [\<mapsto>] u]"
  have u_eq: "map (the \<circ> ?v) (fv_tra (Join \<alpha> \<beta>)) = u"
    using len by (simp add: map_upds_map_same)
  have dom: "FV_tra (Join \<alpha> \<beta>) \<subseteq> dom ?v"
    using len by auto
  have mona: "ooomon \<pi> ?v i \<alpha>"
    using mona' Pa va_eq doma'
    by (smt (verit, ccfv_SIG) comp_apply domD ooomon_cong option.sel restrict_in set_fv_tra subsetD map_upds_map_conv)
  have monb: "ooomon \<pi> ?v i \<beta>"
    using monb' Pb wb_eq domb'
    by (smt (verit, ccfv_SIG) comp_apply domD ooomon_cong option.sel restrict_in set_fv_tra subsetD map_upds_map_conv)
  show "p \<in> oooverdicts \<pi> (Join \<alpha> \<beta>)"
    unfolding oooverdicts_def p
    using u_eq mona monb dom by (metis (mono_tags, lifting) mem_Collect_eq ooomon.simps(6))
qed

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

end
 