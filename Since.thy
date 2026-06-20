theory Since
  imports
    Temporal
begin
primcorec since_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_operator" where
  "since_op f proj I obs attrs back_index sats_seqs = Op (\<lambda>i. case i of 
     input.Val k i v \<Rightarrow> (if k=1 
      then (let back_index = back_index_add_\<alpha> v back_index;
                (sats_seq', output) = insert_alpha Temporal.Past v i obs I back_index sats_seqs
             in (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) output, since_op f proj I obs attrs back_index sats_seq')) 
      else (let \<alpha>_key = proj v;
                back_index = back_index_add_\<beta> \<alpha>_key v back_index;
                (sats_seq', output) = insert_beta Temporal.Past \<alpha>_key v i I obs sats_seqs
             in (map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) output, since_op f proj I obs attrs back_index sats_seq')))
   | input.TS i t \<Rightarrow> (let obs' = insert_into_obsseq i t obs;
                         (sats_seq', output) = insert_time Temporal.Past i obs' I back_index  sats_seqs
                      in (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) output, since_op f proj I obs' attrs back_index sats_seq'))
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2);
       adv = if min (f 1) (f 2) < m then [output.Adv m] else []\<comment> \<open>;
       (back_index', sats_seqs') = clean_up_temporal Temporal.Past m I obs back_index sats_seqs\<close>
      in (adv, since_op f' proj I obs attrs back_index\<comment> \<open>'\<close> sats_seqs\<comment> \<open>'\<close>))"



definition SINCE :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>  ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
"SINCE I obs attrs A B = 
  {(v, i). 
    \<exists>j \<le> i. (v, j) \<in> B \<and> 
    (\<forall>k \<in> {j + 1 ..< i + 1}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> A) \<and> 
    tp_qualifies I obs j i}"

definition "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  f (1 :: 2) = wm_\<alpha> \<and>
  f (2 :: 2) = wm_\<beta> \<and>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  wf_obs_seq obs \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<and>
  length (attrs 1) \<le> length (attrs 2) \<and>
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  (fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta> = fst ` set back_index) \<and>
  (fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
  Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
  Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
  | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
  | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index)"

definition "wf_since \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  f (1 :: 2) = wm \<pi> \<alpha> \<and>
  f (2 :: 2) = wm \<pi> \<beta> \<and>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  wf_obs_seq obs \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<and>
  length (attrs 1) \<le> length (attrs 2) \<and>
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  (fst ` (oooverdicts \<pi> \<alpha>) \<union> proj ` fst ` (oooverdicts \<pi> \<beta>) = fst ` set back_index) \<and>
  (fst ` (oooverdicts \<pi> \<beta>) = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` (oooverdicts \<pi> \<beta>) \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<beta>_key sats
  | None \<Rightarrow> \<beta>_key \<notin> fst ` (oooverdicts \<pi> \<beta>) \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> (oooverdicts \<pi> \<alpha>)})
  | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index) \<and>
  (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      (\<forall>s\<in>set (active sats). (proj \<beta>_key, seq s + 1) \<notin> oooverdicts \<pi> \<alpha>)
    \<and> (\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (proj \<beta>_key, sequence s + 1) \<notin> oooverdicts \<pi> \<alpha>)) \<and>
  (\<forall>k t. ooo\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t)) \<and>
  (\<forall>k t. find (inside_tp k) obs = Some (Literal k t) \<longrightarrow> ooo\<tau> \<pi> k = Some t) \<and>
  (\<forall>k. approximate_ts k obs = oooTsInterval \<pi> k)"

lemma wf_sincei_init: "wf_since \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  wf_sincei (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  unfolding wf_sincei_def wf_since_def by (auto simp: oooverdicts_def split: option.splits)



lemma wf_sinceiI:
"f (1 :: 2) = wm_\<alpha> \<Longrightarrow> f (2 :: 2) = wm_\<beta> \<Longrightarrow>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<Longrightarrow>
  wf_obs_seq obs \<Longrightarrow>
  attrs (1 :: 2) = fv_tra \<alpha> \<Longrightarrow>
  attrs (2 :: 2) = fv_tra \<beta> \<Longrightarrow>
  FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<Longrightarrow>
  length (attrs 1) \<le> length (attrs 2) \<Longrightarrow>
  distinct (attrs 1) \<and> distinct (attrs 2) \<Longrightarrow>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<Longrightarrow>
  (fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta> = fst ` set back_index) \<Longrightarrow>
  (fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}) \<Longrightarrow>
  distinct (back_index_all_\<alpha> back_index) \<Longrightarrow>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
  Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
  Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
  | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
  | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index) \<Longrightarrow>
  wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  by (auto simp add: wf_sincei_def)

lemma back_index_add_\<alpha>_dom:
  "fst ` set (back_index_add_\<alpha> v back_index) = insert v (fst ` set back_index)"
proof (cases "find (\<lambda>(val, _). val = v) back_index")
  case None thus ?thesis by (simp add: back_index_add_\<alpha>_def)
next
  case (Some x)
  obtain j where j: "j < length back_index" and pj: "(\<lambda>(val, _). val = v) (back_index ! j)"
    using Some by (auto simp: find_Some_iff)
  have "fst (back_index ! j) = v" using pj by (cases "back_index ! j") auto
  hence "v \<in> fst ` set back_index" using j by (metis (mono_tags, lifting) image_eqI nth_mem)
  thus ?thesis using Some by (auto simp: back_index_add_\<alpha>_def)
qed

lemma insert_beta_dom:
  "fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs) \<alpha>_key
     = None \<longleftrightarrow> \<alpha>_key \<noteq> proj v \<and> sats_seqs \<alpha>_key = None"
  by (auto simp: insert_beta_def Let_def case_prod_beta split: option.splits prod.splits)

lemma sats_dom_ok_insert_beta:
  "sats_dom_ok back_index sats_seqs \<Longrightarrow>
   sats_dom_ok (back_index_add_\<beta> (proj v) v back_index)
     (fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs))"
  by (auto simp: sats_dom_ok_def insert_beta_dom fst_set_back_index_add_\<beta>)

lemma wf_sincei_imp_wf_back_index:
  "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
   wf_back_index proj ooov\<alpha> ooov\<beta> back_index"
  unfolding wf_sincei_def wf_back_index_def by fast

lemma wf_sincei_imp_sats_dom_ok:
  assumes wf: "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  shows "sats_dom_ok back_index sats_seqs"
  unfolding sats_dom_ok_def
proof
  fix \<alpha>_key
  from wf have "\<forall>\<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index"
    unfolding wf_sincei_def by blast
  thus "(sats_seqs \<alpha>_key = None) = (\<alpha>_key \<notin> fst ` set back_index)"
    by (cases "sats_seqs \<alpha>_key") auto
qed

lemma wf_sincei_imp_wf_sats_content:
  assumes wf: "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  shows "wf_sats_content proj I obs ooov\<alpha> ooov\<beta> sats_seqs"
  unfolding wf_sats_content_def
proof (intro allI impI)
  fix \<alpha>_key inner pseq
  assume a: "sats_seqs \<alpha>_key = Some (inner, pseq)"
  from wf have "\<forall>\<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index"
    unfolding wf_sincei_def by blast
  with a have h: "\<forall>\<beta>_key. distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>}"
    by simp
  from h have d: "distinct pseq" and ps: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>}"
    and ic: "\<forall>\<beta>_key. case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key" by blast+
  from d ps ic show "distinct pseq \<and> (\<alpha>_key \<in> fst ` ooov\<alpha> \<longrightarrow> set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>}) \<and>
        (\<forall>\<beta>_key. case inner \<beta>_key of
          None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key
        | Some sats \<Rightarrow> \<alpha>_key = proj \<beta>_key \<and> \<beta>_key \<in> fst ` ooov\<beta> \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats)"
    by (auto split: option.splits)
qed

lemma wf_sincei_insert_beta:
  assumes wf: "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  shows "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs attrs
           (back_index_add_\<beta> (proj v) v back_index) (fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?ss' = "fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)"
  let ?bi' = "back_index_add_\<beta> (proj v) v back_index"
  have wfbi: "wf_back_index proj ooov\<alpha> ooov\<beta> back_index" by (rule wf_sincei_imp_wf_back_index[OF wf])
  have dom: "sats_dom_ok back_index sats_seqs" by (rule wf_sincei_imp_sats_dom_ok[OF wf])
  have wfc: "wf_sats_content proj I obs ooov\<alpha> ooov\<beta> sats_seqs" by (rule wf_sincei_imp_wf_sats_content[OF wf])
  from wf[unfolded wf_sincei_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and S8: "length (attrs 1) \<le> length (attrs 2)" and S9: "distinct (attrs 1) \<and> distinct (attrs 2)" by auto+
  have none: "sats_seqs (proj v) = None \<Longrightarrow> (\<forall>b. proj b = proj v \<longrightarrow> b \<notin> fst ` ooov\<beta>)"
  proof -
    assume "sats_seqs (proj v) = None"
    then have "proj v \<notin> fst ` set back_index" using dom by (auto simp: sats_dom_ok_def)
    then have nov: "proj v \<notin> proj ` fst ` ooov\<beta>" using wfbi by (auto simp: wf_back_index_def)
    show "\<forall>b. proj b = proj v \<longrightarrow> b \<notin> fst ` ooov\<beta>" using nov by (auto simp: image_iff)
  qed
  have pseq_inv: "set (case sats_seqs (proj v) of Some (_, p) \<Rightarrow> p | None \<Rightarrow> []) = {j. (proj v, j) \<in> ooov\<alpha>}"
  proof (cases "sats_seqs (proj v)")
    case None
    then have "proj v \<notin> fst ` set back_index" using dom by (auto simp: sats_dom_ok_def)
    then have "proj v \<notin> fst ` ooov\<alpha>" using wfbi by (auto simp: wf_back_index_def)
    then have "{j. (proj v, j) \<in> ooov\<alpha>} = {}" by (force simp: image_iff)
    thus ?thesis using None by simp
  next
    case (Some a)
    then obtain inner p where sq: "sats_seqs (proj v) = Some (inner, p)" by (cases a) auto
    from wf[unfolded wf_sincei_def] have "\<forall>\<beta>_key. case sats_seqs (proj v) of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> proj v = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> proj v) \<and> proj v \<in> fst ` set back_index \<and> (set pseq = {i. (proj v, i) \<in> ooov\<alpha>})
      | None \<Rightarrow> proj v \<notin> fst ` set back_index" by blast
    then have "set p = {j. (proj v, j) \<in> ooov\<alpha>}" using sq by simp
    thus ?thesis using sq by simp
  qed
  have BI': "wf_back_index proj ooov\<alpha> ?\<beta>' ?bi'" by (rule wf_back_index_add_\<beta>[OF wfbi])
  have DOM': "sats_dom_ok ?bi' ?ss'" by (rule sats_dom_ok_insert_beta[OF dom])
  have WFC': "wf_sats_content proj I obs ooov\<alpha> ?\<beta>' ?ss'"
    by (rule wf_sats_content_insert_beta[OF refl refl wfc refl none pseq_inv Sobs])
  have pseq_proj: "\<And>\<alpha>_key. (case ?ss' \<alpha>_key of Some (_, p) \<Rightarrow> p | None \<Rightarrow> []) = (case sats_seqs \<alpha>_key of Some (_, p) \<Rightarrow> p | None \<Rightarrow> [])"
    by (auto simp: insert_beta_def Let_def case_prod_beta split: option.splits prod.splits)
  have PSEQ': "\<And>\<alpha>_key inner pseq. ?ss' \<alpha>_key = Some (inner, pseq) \<Longrightarrow> set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>}"
  proof -
    fix \<alpha>_key inner pseq assume e: "?ss' \<alpha>_key = Some (inner, pseq)"
    have peq: "pseq = (case sats_seqs \<alpha>_key of Some (_, p) \<Rightarrow> p | None \<Rightarrow> [])"
      using pseq_proj[of \<alpha>_key] e by simp
    show "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>}"
    proof (cases "sats_seqs \<alpha>_key")
      case None
      then have "\<alpha>_key \<notin> fst ` set back_index" using dom by (auto simp: sats_dom_ok_def)
      then have "\<alpha>_key \<notin> fst ` ooov\<alpha>" using wfbi by (auto simp: wf_back_index_def)
      then have "{i. (\<alpha>_key, i) \<in> ooov\<alpha>} = {}" by (force simp: image_iff)
      thus ?thesis using peq None by simp
    next
      case (Some a)
      then obtain inner0 p where sq: "sats_seqs \<alpha>_key = Some (inner0, p)" by (cases a) auto
      from wf[unfolded wf_sincei_def] have "\<forall>\<beta>_key. case sats_seqs \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index" by blast
      then have "set p = {i. (\<alpha>_key, i) \<in> ooov\<alpha>}" using sq by simp
      thus ?thesis using peq sq by simp
    qed
  qed
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ?\<beta>' \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
        | None \<Rightarrow> \<beta>_key \<notin> fst ` ?\<beta>' \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'"
    proof (cases "?ss' \<alpha>_key")
      case None
      then have "\<alpha>_key \<notin> fst ` set ?bi'" using DOM' by (auto simp: sats_dom_ok_def)
      thus ?thesis using None by simp
    next
      case (Some a)
      then obtain inner pseq where e: "?ss' \<alpha>_key = Some (inner, pseq)" by (cases a) auto
      from WFC'[unfolded wf_sats_content_def] e
      have d: "distinct pseq" and ic: "\<forall>\<beta>_k. case inner \<beta>_k of
            None \<Rightarrow> \<beta>_k \<notin> fst ` ?\<beta>' \<or> proj \<beta>_k \<noteq> \<alpha>_key
          | Some sats \<Rightarrow> \<alpha>_key = proj \<beta>_k \<and> \<beta>_k \<in> fst ` ?\<beta>' \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ?\<beta>' \<beta>_k sats" by auto
      have dm: "\<alpha>_key \<in> fst ` set ?bi'"
      proof -
        have "(?ss' \<alpha>_key = None) = (\<alpha>_key \<notin> fst ` set ?bi')" using DOM' by (simp add: sats_dom_ok_def)
        thus ?thesis using e by simp
      qed
      from PSEQ'[OF e] have ps: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>}" .
      from ic have ic': "case inner \<beta>_key of
            None \<Rightarrow> \<beta>_key \<notin> fst ` ?\<beta>' \<or> proj \<beta>_key \<noteq> \<alpha>_key
          | Some sats \<Rightarrow> \<alpha>_key = proj \<beta>_key \<and> \<beta>_key \<in> fst ` ?\<beta>' \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats" by blast
      from d dm ps ic' e show ?thesis by (simp split: option.splits)
    qed
  qed
  show ?thesis
    by (rule wf_sinceiI[OF S1 S2 S3 Sobs S5 S6 S7 S8 S9
          BI'[unfolded wf_back_index_def, THEN conjunct1]
          BI'[unfolded wf_back_index_def, THEN conjunct2, THEN conjunct1]
          BI'[unfolded wf_back_index_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]
          BI'[unfolded wf_back_index_def, THEN conjunct2, THEN conjunct2, THEN conjunct2]
          PK'])
qed

(* ===== (D) \<beta>-output = SINCE-delta: output-correctness toolkit ===== *)
text \<open>chain_merge accumulates exactly the union of the merged block elements' output ranges
  (it merges @{term sat} with each @{term x} in @{term block}, emitting @{term x}'s output range
  @{term "[lowest_out x ..< highest_out x + 1]"} each step).  This is @{term old_out'} in
  @{const merge_sat_into_active}'s connected branch.\<close>
text \<open>Bridge (\<Longleftarrow>): every output point of an active Sat is a SEQ-reachable point (hence a SINCE point).
  Directly from the @{const wf_Sat} Past output clause.\<close>
lemma active_out_imp_seq:
  assumes wf: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and s:  "s \<in> set (active sats)"
      and m1: "lowest_out s \<le> m" and m2: "m \<le> highest_out s"
  shows "\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m"
proof -
  from wf[unfolded wf_Sats_def] s have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" by blast
  have "{lowest_out s..highest_out s} =
        {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                \<and> tp_qualifies I obs j i}"
    using wfs by (simp add: wf_Sat_def)
  with m1 m2 show ?thesis by auto
qed

text \<open>Bridge (\<Longrightarrow>): every SEQ-reachable point (hence every SINCE point) lies in some active Sat's
  output range.  From @{const wf_Sats} coverage (the point's \<beta>-tp is active \<Longrightarrow> covered by an active
  Sat whose tp-region contains it) plus that Sat's output clause.\<close>
lemma seq_imp_active_out:
  assumes wf:  "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and seq: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and ir:  "tp_qualifies I obs j m"
  shows "\<exists>s\<in>set (active sats). lowest_out s \<le> m \<and> m \<le> highest_out s"
proof -
  from wf[unfolded wf_Sats_def]
  have cov: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have act: "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'"
    using seq ir by blast
  have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
    using cov[rule_format, OF seq] act by simp
  then obtain s where s: "s \<in> set (active sats)" and jin: "j \<in> {lowest_tp s..highest_tp s}" by blast
  from wf[unfolded wf_Sats_def] s have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" by blast
  have outeq: "{lowest_out s..highest_out s} =
        {i. \<exists>j'. (v, i, j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j' \<and> j' \<le> highest_tp s
                 \<and> tp_qualifies I obs j' i}"
    using wfs by (simp add: wf_Sat_def)
  have "m \<in> {i. \<exists>j'. (v, i, j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j' \<and> j' \<le> highest_tp s
                 \<and> tp_qualifies I obs j' i}"
    using seq ir jin by auto
  with outeq have "m \<in> {lowest_out s..highest_out s}" by blast
  thus ?thesis using s by auto
qed

text \<open>The new Sat from a firing @{const compute_sat} has output range = exactly the new SEQ points
  reachable from the inserted \<beta> at @{term i} (its only \<beta>-tp).  From @{thm compute_sat_Inr_wf_Sat}'s
  output clause specialised by @{thm lone_output_bounds} (lt = ht = i).\<close>
lemma compute_sat_Inr_newreach:
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
  shows "{lowest_out lone .. highest_out lone} =
         {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs i m}"
proof -
  have wfl: "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
    by (rule compute_sat_Inr_wf_Sat[where proj=proj and v=v, OF cs wfobs inv dist])
  have lt: "lowest_tp lone = i" and ht: "highest_tp lone = i"
    using lone_output_bounds(1)[OF cs] lone_output_bounds(2)[OF cs] by simp_all
  have "{lowest_out lone..highest_out lone} =
        {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                \<and> tp_qualifies I obs j m}"
    using wfl by (simp add: wf_Sat_def)
  also have "\<dots> = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                     \<and> tp_qualifies I obs i m}"
    using lt ht by auto
  finally show ?thesis .
qed

text \<open>Spec-side: the SINCE delta from inserting \<beta> @{term "(v, i)"} is exactly the NEW output points
  reachable from @{term i} (image over @{term v}-tuples only — any old \<beta>-witness would already place
  the point in @{term "SINCE ooov\<beta>"}).\<close>
lemma since_delta_via_seq:
  assumes pj: "perm_tuple (attrs 2) (attrs 1) = proj"
  shows "SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>
       = (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
proof -
  have since_seq: "\<And>w m B. ((w, m) \<in> SINCE I obs attrs ooov\<alpha> B)
        = (\<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> B \<and> tp_qualifies I obs j m)"
    by (auto simp: SINCE_def SEQ_def pj)
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix p assume "p \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    then obtain w m where pwm: "p = (w, m)"
      and pin: "(w, m) \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and pout: "(w, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" by (cases p) auto
    from pin obtain j where seq: "(w, m, j) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and ir: "tp_qualifies I obs j m" using since_seq by blast
    have wj: "(w, j) \<in> insert (v, i) ooov\<beta>" using seq by (simp add: SEQ_def)
    have "(w, j) = (v, i)"
    proof (rule ccontr)
      assume "(w, j) \<noteq> (v, i)"
      with wj have "(w, j) \<in> ooov\<beta>" by auto
      hence "(w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seq by (auto simp: SEQ_def)
      hence "(w, m) \<in> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using ir since_seq by blast
      with pout show False ..
    qed
    hence wv: "w = v" and ji: "j = i" by auto
    have "(v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)" using seq wv ji by simp
    moreover have "tp_qualifies I obs i m" using ir ji by simp
    ultimately show "p \<in> (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
      using pwm wv pout by (simp add: image_iff)
  next
    fix p assume "p \<in> (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
    then obtain m where pwm: "p = (v, m)"
      and seq: "(v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and ir: "tp_qualifies I obs i m"
      and notin: "(v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" by auto
    have "(v, m) \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>)" using seq ir since_seq by blast
    thus "p \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      using pwm notin by simp
  qed
qed

text \<open>@{term id}-specialisations of the @{const merge_sat_into_active} positional helpers: when the
  flag list is @{term "map conn sats"} (so the second @{const zip} component is @{term sats} itself),
  the pre/connects/post blocks are just @{const takeWhile}/@{const dropWhile} of @{term conn} over @{term sats}.\<close>
text \<open>LINCHPIN: the emitted output of @{const insert_into_active_inner} (firing branch) is exactly the
  new Sat's output range minus the union of the existing active Sats' output ranges.  Both branches reduce
  to this: in the merge branch the algorithm only subtracts the CONTIGUOUS connected run, but every active
  Sat whose output overlaps @{term lone} IS in that run (contiguity, @{thm dropWhile_post_neg} + @{thm conn_convex});
  non-overlapping ones contribute nothing to the difference.\<close>
lemma insert_into_active_inner_out:
  assumes wfobs:  "wf_obs_seq obs"
      and wfsats: "\<forall>s\<in>set sats. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) sats"
      and nov:    "\<not> overlap sats Temporal.Past"
      and lonef:  "lowest_tp lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> seq lone"
  shows "set (snd (insert_into_active_inner Temporal.Past sats lone True))
       = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
proof -
  define conn where "conn = (\<lambda>sa. is_connected Temporal.Past lone sa \<or> is_connected Temporal.Past sa lone)"
  define DW where "DW = dropWhile (\<lambda>x. \<not> conn x) sats"
  let ?L = "{lowest_out lone..highest_out lone}"
  have fsats: "\<And>s. s \<in> set sats \<Longrightarrow> lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
    using wfsats by (auto simp: wf_Sat_Past_unfold)
  have ov_conn: "\<And>s. s \<in> set sats \<Longrightarrow> ?L \<inter> {lowest_out s..highest_out s} \<noteq> {} \<Longrightarrow> conn s"
  proof -
    fix s assume s: "s \<in> set sats" and ne: "?L \<inter> {lowest_out s..highest_out s} \<noteq> {}"
    from ne obtain m where "m \<in> ?L" and "m \<in> {lowest_out s..highest_out s}" by blast
    hence "lowest_out lone \<le> highest_out s + 1 \<and> lowest_out s \<le> highest_out lone + 1" by auto
    thus "conn s" using conn_iff_OV[OF lonef fsats[OF s]] by (simp add: conn_def)
  qed
  have nonconn_disj: "\<And>s. s \<in> set sats \<Longrightarrow> \<not> conn s \<Longrightarrow> ?L \<inter> {lowest_out s..highest_out s} = {}"
    using ov_conn by blast
  show ?thesis
  proof (cases "list_all Not (map conn sats)")
    case True
    have allnc: "\<forall>s\<in>set sats. \<not> conn s" using True by (simp add: list_all_iff)
    have out_eq: "snd (insert_into_active_inner Temporal.Past sats lone True) = [lowest_out lone..<highest_out lone + 1]"
      using True by (simp add: insert_into_active_inner_def Let_def conn_def)
    have disj: "?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s}) = {}"
      using allnc nonconn_disj by blast
    have "set (snd (insert_into_active_inner Temporal.Past sats lone True)) = ?L"
      using out_eq by auto
    thus ?thesis using disj by auto
  next
    case False
    have out_eq: "snd (insert_into_active_inner Temporal.Past sats lone True)
        = snd (merge_sat_into_active Temporal.Past lone (map conn sats) sats)"
      using False by (simp add: insert_into_active_inner_def Let_def conn_def)
    have connects'_eq: "map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip (map conn sats) sats)))
        = takeWhile conn DW"
      unfolding DW_def by (simp add: map_snd_dropWhile_zip_neg_id map_snd_takeWhile_zip_pos_id)
    have merge_snd: "snd (merge_sat_into_active Temporal.Past lone (map conn sats) sats)
        = novel_output [lowest_out lone..<highest_out lone + 1]
            (snd (chain_merge Temporal.Past lone (takeWhile conn DW) []))"
    proof -
      obtain cc oo where co: "chain_merge Temporal.Past lone (takeWhile conn DW) [] = (cc, oo)" by fastforce
      show ?thesis using connects'_eq co by (simp add: merge_sat_into_active_def Let_def)
    qed
    have Lset: "set [lowest_out lone..<highest_out lone + 1] = ?L" by auto
    have setout: "set (snd (insert_into_active_inner Temporal.Past sats lone True))
        = ?L - (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
    proof -
      have "set (snd (insert_into_active_inner Temporal.Past sats lone True))
          = set [lowest_out lone..<highest_out lone + 1] - set (snd (chain_merge Temporal.Past lone (takeWhile conn DW) []))"
        using out_eq merge_snd by (auto simp: novel_output_def)
      also have "\<dots> = ?L - (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
        using Lset by (simp add: chain_merge_out_set)
      finally show ?thesis .
    qed
    have part: "set sats = set (takeWhile (\<lambda>x. \<not> conn x) sats) \<union> set (takeWhile conn DW) \<union> set (dropWhile conn DW)"
    proof -
      have "set sats = set (takeWhile (\<lambda>x. \<not> conn x) sats) \<union> set (dropWhile (\<lambda>x. \<not> conn x) sats)"
        by (metis set_append takeWhile_dropWhile_id)
      also have "set (dropWhile (\<lambda>x. \<not> conn x) sats) = set (takeWhile conn DW) \<union> set (dropWhile conn DW)"
        unfolding DW_def by (metis set_append takeWhile_dropWhile_id)
      finally show ?thesis by auto
    qed
    have pre_nc: "\<forall>s\<in>set (takeWhile (\<lambda>x. \<not> conn x) sats). \<not> conn s"
      by (auto dest: set_takeWhileD)
    have gapnth: "\<forall>i j. i < j \<longrightarrow> j < length sats \<longrightarrow> Suc (highest_out (sats!i)) < lowest_out (sats!j)"
      using active_output_gap[OF wfsats sorted nov wfobs] by (simp add: sorted_wrt_iff_nth_less)
    have ford: "\<forall>x\<in>set sats. lowest_tp x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> seq x"
      using fsats by blast
    have convex: "\<And>a b c. a \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> c < length sats \<Longrightarrow> conn (sats!a) \<Longrightarrow> conn (sats!c) \<Longrightarrow> conn (sats!b)"
      unfolding conn_def using conn_convex[OF gapnth ford lonef] by blast
    have post_nc: "\<forall>s\<in>set (dropWhile conn DW). \<not> conn s"
      unfolding DW_def
    proof (rule dropWhile_post_neg)
      fix a b c assume "a \<le> b" and "b \<le> c" and "c < length sats" and "conn (sats ! a)" and "conn (sats ! c)"
      then show "conn (sats ! b)" by (rule convex)
    qed
    have conn_in: "\<And>s. s \<in> set sats \<Longrightarrow> conn s \<Longrightarrow> s \<in> set (takeWhile conn DW)"
      using part pre_nc post_nc by blast
    have inter_eq: "?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})
                  = ?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
    proof
      show "?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})
          \<subseteq> ?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
      proof
        fix m assume "m \<in> ?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
        then obtain s where mL: "m \<in> ?L" and s: "s \<in> set sats" and ms: "m \<in> {lowest_out s..highest_out s}" by blast
        have "?L \<inter> {lowest_out s..highest_out s} \<noteq> {}" using mL ms by blast
        hence "s \<in> set (takeWhile conn DW)" using conn_in[OF s] ov_conn[OF s] by blast
        thus "m \<in> ?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})" using mL ms by blast
      qed
    next
      show "?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})
          \<subseteq> ?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
        using part by blast
    qed
    have "?L - (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})
        = ?L - (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
      using inter_eq by blast
    thus ?thesis using setout by simp
  qed
qed

text \<open>Assembly: the emitted output of @{const insert_beta_in_sats} for the per-key Sats is exactly the
  delta @{term \<open>NEWREACH - SINCE_old\<close>}.  Inl (no fire) \<Longrightarrow> no new reach (@{thm compute_sat_Inl_no_out})
  \<Longrightarrow> empty; Inr (fire) \<Longrightarrow> @{thm insert_into_active_inner_out} gives reach minus existing active outputs,
  which by the bridge (@{thm active_out_imp_seq}/@{thm seq_imp_active_out}) are exactly the old SINCE points.\<close>
lemma insert_beta_in_sats_out:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist:  "distinct pseq"
  shows "set (snd (insert_beta_in_sats sats Temporal.Past i I obs pseq))
       = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs i m
             \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)}"
  (is "_ = ?D")
proof -
  obtain result ov where cs: "compute_sat Temporal.Past i I obs pseq = (result, ov)" by fastforce
  show ?thesis
  proof (cases result)
    case (Inl sq)
    have csInl: "compute_sat Temporal.Past i I obs pseq = (Inl sq, ov)" using cs Inl by simp
    have noout: "\<not> (\<exists>k. (v, k, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                       \<and> tp_qualifies I obs i k)"
      using compute_sat_Inl_no_out[where proj = proj and v = v, OF csInl wfobs inv dist] by simp
    have out0: "snd (insert_beta_in_sats sats Temporal.Past i I obs pseq) = []"
      using csInl by (simp add: insert_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
    have "?D = {}" using noout by blast
    thus ?thesis using out0 by simp
  next
    case (Inr lone)
    have csInr: "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)" using cs Inr by simp
    have out_eq: "snd (insert_beta_in_sats sats Temporal.Past i I obs pseq)
        = snd (insert_into_active_inner Temporal.Past (active sats) lone True)"
      using csInr by (simp add: insert_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    have wfl: "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
      by (rule compute_sat_Inr_wf_Sat[where proj = proj and v = v, OF csInr wfobs inv dist])
    have lonef: "lowest_tp lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> seq lone"
      using wfl by (auto simp: wf_Sat_Past_unfold)
    from wf[unfolded wf_Sats_def]
    have wfa: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and srt: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) (active sats)"
      and nov: "\<not> overlap (active sats) Temporal.Past" by blast+
    have uo: "set (snd (insert_into_active_inner Temporal.Past (active sats) lone True))
        = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      by (rule insert_into_active_inner_out[OF wfobs wfa srt nov lonef])
    have nr: "{lowest_out lone..highest_out lone}
        = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i m}"
      by (rule compute_sat_Inr_newreach[where proj = proj and v = v and ooov\<beta> = ooov\<beta>, OF csInr wfobs inv dist])
    have br: "(\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})
        = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    proof
      show "(\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})
          \<subseteq> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
        using active_out_imp_seq[OF wf] by auto
    next
      show "{m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}
          \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        using seq_imp_active_out[OF wf] by auto
    qed
    have "set (snd (insert_beta_in_sats sats Temporal.Past i I obs pseq))
        = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i m}
          - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
      using out_eq uo nr br by simp
    thus ?thesis by auto
  qed
qed

text \<open>Lift to @{const insert_beta}: the per-key Sats/pseq it feeds @{const insert_beta_in_sats} are
  exactly those guaranteed wf by @{const wf_sincei} (empty when the key is fresh, via @{thm wf_Sats_empty_off}).\<close>
lemma insert_beta_out:
  assumes wf: "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  shows "set (snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs))
       = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs i m
             \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)}"
  (is "_ = ?D")
proof -
  have wfbi: "wf_back_index proj ooov\<alpha> ooov\<beta> back_index" by (rule wf_sincei_imp_wf_back_index[OF wf])
  from wf[unfolded wf_sincei_def] have wfobs: "wf_obs_seq obs" by blast
  from wf[unfolded wf_sincei_def] have PK: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index" by blast
  show ?thesis
  proof (cases "sats_seqs (proj v)")
    case None
    have nbi: "proj v \<notin> fst ` set back_index" using PK[rule_format, of "proj v" v] None by simp
    from wfbi[unfolded wf_back_index_def] have cov: "fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta> = fst ` set back_index" by blast
    have nva: "proj v \<notin> fst ` ooov\<alpha>" using nbi cov by blast
    have nvb: "v \<notin> fst ` ooov\<beta>"
    proof
      assume "v \<in> fst ` ooov\<beta>"
      hence "proj v \<in> proj ` fst ` ooov\<beta>" by simp
      hence "proj v \<in> fst ` set back_index" using cov by blast
      thus False using nbi by simp
    qed
    have out_eq: "snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)
        = snd (insert_beta_in_sats (Sats [] []) Temporal.Past i I obs [])"
      using None by (simp add: insert_beta_def Let_def split: prod.split)
    have wfe: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])" by (rule wf_Sats_empty_off[OF nvb])
    have inv0: "set [] = {k. (proj v, k) \<in> ooov\<alpha>}" using nva by (auto simp: image_iff)
    show ?thesis using out_eq insert_beta_in_sats_out[OF wfobs wfe inv0] by simp
  next
    case (Some a)
    obtain inner pseq where sq: "sats_seqs (proj v) = Some (inner, pseq)" using Some by (cases a) auto
    have key: "distinct pseq \<and> (case inner v of
        Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats
      | None \<Rightarrow> v \<notin> fst ` ooov\<beta> \<or> proj v \<noteq> proj v) \<and> proj v \<in> fst ` set back_index \<and> (set pseq = {i. (proj v, i) \<in> ooov\<alpha>})"
      using PK[rule_format, of "proj v" v] sq by simp
    have dpseq: "distinct pseq" using key by simp
    have invp: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}" using key by simp
    have ic: "case inner v of Some sats \<Rightarrow> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats | None \<Rightarrow> v \<notin> fst ` ooov\<beta>"
      using key by (auto split: option.splits)
    show ?thesis
    proof (cases "inner v")
      case None
      have nvb: "v \<notin> fst ` ooov\<beta>" using ic None by simp
      have out_eq: "snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)
          = snd (insert_beta_in_sats (Sats [] []) Temporal.Past i I obs pseq)"
        using sq None by (simp add: insert_beta_def Let_def split: prod.split)
      have wfe: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])" by (rule wf_Sats_empty_off[OF nvb])
      show ?thesis using out_eq insert_beta_in_sats_out[OF wfobs wfe invp dpseq] by simp
    next
      case (Some sats0)
      have wfsats: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats0" using ic Some by simp
      have out_eq: "snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)
          = snd (insert_beta_in_sats sats0 Temporal.Past i I obs pseq)"
        using sq Some by (simp add: insert_beta_def Let_def split: prod.split)
      show ?thesis using out_eq insert_beta_in_sats_out[OF wfobs wfsats invp dpseq] by simp
    qed
  qed
qed

(* ===== (A) \<alpha>-path: wf_Sats preserved by update_alpha_sats ===== *)

text \<open>Keystone of the \<alpha>-side C5 (and of @{thm fold_preserves_active_wf}'s cover): every SEQ-firing over the
  GROWN \<alpha>-set @{term ooov\<alpha>'} is covered by @{term \<open>kept \<union> unparked \<union> updated\<close>}.  Clean tp-coverage (no
  gapfree): the firing's \<beta>-tp @{term j} already had the trivial triple @{term \<open>(v,j,j)\<close>} over @{term ooov\<alpha>}, so
  input C5 placed it in an active Sat (\<rightarrow> kept/updated, region preserved by @{thm pseq_fn_sat_geom}/@{thm update_sat_geom})
  or a parked Seq (\<rightarrow> now active over @{term ooov\<alpha>'}, fires via @{thm active_beta_imp_fires}, promoted by
  @{thm split_passive_new_covers} to a POINT at @{term j} via @{thm compute_sat_Inr_shape}).\<close>
lemma update_alpha_union_cover:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
      and parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  shows "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<longrightarrow> tp_qualifies I obs j q \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seq: "(v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    and ir: "tp_qualifies I obs j q"
  let ?kept = "fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))"
  have actj: "active_beta proj ooov\<alpha>' ooov\<beta> I obs v j" using seq ir by (auto simp: active_beta_def)
  have bj: "(v, j) \<in> ooov\<beta>" using seq by (auto simp: SEQ_def)
  have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
  from wf[unfolded wf_Sats_def] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j' i''
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i''")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv] True by simp
    then obtain s where s: "s \<in> set (active sats)" and js: "j \<in> {lowest_tp s..highest_tp s}" by blast
    let ?s' = "pseq_fn_sat Temporal.Past s pseq'"
    have s'in: "?s' \<in> set active'" using s by (simp add: active'_def)
    have reg: "lowest_tp ?s' = lowest_tp s \<and> highest_tp ?s' = highest_tp s" by (simp add: pseq_fn_sat_geom)
    let ?img = "(\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e)"
    have imgin: "?img ?s' \<in> set ?kept \<union> set ?updated"
      using s'in split_active_set[of active' "[]" "[]" "[]" obs I] by auto
    have imgreg: "lowest_tp (?img ?s') = lowest_tp s \<and> highest_tp (?img ?s') = highest_tp s"
      using reg by (auto simp: update_sat_geom)
    show ?thesis
    proof (rule bexI[where x="?img ?s'"])
      show "lowest_tp (?img ?s') \<le> j \<and> j \<le> highest_tp (?img ?s')" using imgreg js by simp
      show "?img ?s' \<in> set ?kept \<union> set ?unparked \<union> set ?updated" using imgin by blast
    qed
  next
    case False
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    let ?s0' = "pseq_fn_seq Temporal.Past s0 pseq'"
    have s0'in: "?s0' \<in> set parked'" using s0 by (simp add: parked'_def)
    have bt': "beta_tp ?s0' = j" using bt by (simp add: pseq_fn_seq_beta_tp)
    have C7: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_def)
    have run: "\<forall>k\<in>{beta_tp s0 + 1 .. sequence s0}. (proj v, k) \<in> ooov\<alpha>" using C7 s0 by blast
    have ready: "sequence ?s0' = up (get_pseq Temporal.Past (beta_tp ?s0') pseq')"
      using pseq_fn_seq_ready[where proj=proj and v=v, OF inv' dist' sub run] by (simp add: pseq_fn_seq_beta_tp)
    have actj': "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp ?s0')" using actj bt' by simp
    from active_beta_imp_fires[where proj=proj and v=v, OF inv' dist' ready actj' wfobs] obtain sat_val ov
      where fires: "compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr sat_val, ov)" by blast
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers[OF s0'in fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape[OF fires] bt' by simp
    show ?thesis using covin satreg by auto
  qed
qed

text \<open>Converse of @{thm active_beta_imp_fires} (for the C5 parked branch): if a parked Seq carrying the
  full @{term ooov\<alpha>'}-reach FIRES, its \<beta> is active over @{term ooov\<alpha>'}.  Contrapositive: a non-active \<beta>
  does NOT fire, so its Seq stays parked (@{thm split_passive_old_beta}).\<close>
lemma fires_imp_active:
  assumes inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and bj:    "(v, beta_tp s) \<in> ooov\<beta>"
      and seqr:  "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
      and cs:    "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (Inr sat_val, ov)"
  shows "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp s)"
proof -
  let ?b = "beta_tp s"
  have bseq: "?b \<le> sequence s" using seqr up_get_pseq_Past_ge[of ?b pseq'] by simp
  have gp: "get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)] = Range ?b (sequence s)" by (rule get_pseq_upt[OF bseq])
  have ne: "qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]) \<noteq> Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  then obtain lo hi where qb: "qual_band I obs ?b (Ranges.Range ?b (sequence s)) = Ranges.Range lo hi"
    unfolding gp by (cases "qual_band I obs ?b (Ranges.Range ?b (sequence s))") auto
  let ?Q = "{i \<in> {?b..sequence s}. tp_qualifies I obs ?b i}"
  have fin: "finite ?Q" by auto
  have Qne: "?Q \<noteq> {}" and lo_eq: "lo = Min ?Q"
    using qb by (auto simp: qual_band_def Let_def split: if_splits)
  have loQ: "lo \<in> ?Q" using lo_eq Min_in[OF fin Qne] by simp
  hence blo: "?b \<le> lo" "lo \<le> sequence s" and tq: "tp_qualifies I obs ?b lo" by auto
  have run: "\<forall>m\<in>{?b+1..<lo+1}. (proj v, m) \<in> ooov\<alpha>'"
  proof
    fix m assume "m \<in> {?b+1..<lo+1}"
    hence m: "?b < m" "m \<le> lo" by auto
    have "m \<le> up (get_pseq Temporal.Past ?b pseq')" using m(2) blo(2) seqr by simp
    thus "(proj v, m) \<in> ooov\<alpha>'" using get_pseq_run_alpha[where proj=proj and v=v, OF inv'] m(1) by blast
  qed
  have "(v, lo, ?b) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    unfolding SEQ_def using blo(1) bj run by auto
  thus ?thesis using tq by (auto simp: active_beta_def)
qed

text \<open>(A) core: @{const update_alpha_sats} preserves @{const wf_Sats} over the grown \<alpha>-set @{term ooov\<alpha>'}.
  Minimal hyps (the 5).  Parked C3/C7/C8 from @{thm update_alpha_sats_parked_wf}; active C1/C2/C4/C6 from
  @{thm fold_preserves_active_wf} (kept base + unparked@updated, nopart via @{thm nopart_from_pieces},
  cover via @{thm cover_per_cluster_from_union}+@{thm update_alpha_union_cover}); C5 active via the union
  cover + @{thm apply_updates_list_covers}, parked via @{thm fires_imp_active} (contrapositive) + @{thm split_passive_old_beta}.\<close>
lemma merge_sat_into_active_run_covered:
  assumes a: "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and b: "\<forall>s\<in>set sats. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (merge_sat_into_active mode sat connects sats)). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
proof -
  let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip connects sats))"
  let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))"
  let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))"
  have meq: "fst (merge_sat_into_active mode sat connects sats) = ?pre @ [fst (chain_merge mode sat ?mid [])] @ ?post"
    by (simp add: merge_sat_into_active_def Let_def split: prod.split)
  have pre_sub: "set ?pre \<subseteq> set sats"
  proof
    fix x assume "x \<in> set ?pre"
    then obtain c where "(c,x) \<in> set (takeWhile (\<lambda>(b,s). \<not>b) (zip connects sats))" by auto
    hence "(c,x) \<in> set (zip connects sats)" by (meson set_takeWhileD)
    thus "x \<in> set sats" by (rule set_zip_rightD)
  qed
  have mid_sub: "set ?mid \<subseteq> set sats"
  proof
    fix x assume "x \<in> set ?mid"
    then obtain c where "(c,x) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))" by auto
    hence "(c,x) \<in> set (zip connects sats)" by (meson set_dropWhileD set_takeWhileD)
    thus "x \<in> set sats" by (rule set_zip_rightD)
  qed
  have post_sub: "set ?post \<subseteq> set sats"
  proof
    fix x assume "x \<in> set ?post"
    then obtain c where "(c,x) \<in> set (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))" by auto
    hence "(c,x) \<in> set (zip connects sats)" by (meson set_dropWhileD)
    thus "x \<in> set sats" by (rule set_zip_rightD)
  qed
  have live_mid: "\<forall>s\<in>set ?mid. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using b mid_sub by blast
  have live_cc: "\<forall>k\<in>{lowest_tp (fst (chain_merge mode sat ?mid [])) + 1 .. lowest_out (fst (chain_merge mode sat ?mid []))}. (proj v, k) \<in> ooov\<alpha>"
    by (rule chain_merge_run_covered[where proj=proj and v=v, OF a live_mid])
  show ?thesis unfolding meq using b live_cc pre_sub post_sub by auto
qed

lemma insert_into_active_inner_run_covered:
  assumes a: "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and b: "\<forall>s\<in>set A. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (insert_into_active_inner mode A sat f)). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
proof (cases "list_all Not (map (\<lambda>sa. is_connected mode sat sa \<or> is_connected mode sa sat) A)")
  case True
  hence "fst (insert_into_active_inner mode A sat f) = sort_key highest_tp (A @ [sat])"
    by (simp add: insert_into_active_inner_def Let_def)
  thus ?thesis using a b by auto
next
  case False
  hence "fst (insert_into_active_inner mode A sat f)
       = fst (merge_sat_into_active mode sat (map (\<lambda>sa. is_connected mode sat sa \<or> is_connected mode sa sat) A) A)"
    by (simp add: insert_into_active_inner_def Let_def)
  thus ?thesis using merge_sat_into_active_run_covered[where proj=proj and v=v, OF a b] by simp
qed

lemma apply_updates_list_run_covered:
  assumes A: "\<forall>s\<in>set As. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
      and U: "\<forall>x\<in>set updates. \<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (apply_updates_list mode As updates res)). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
proof -
  have "\<forall>s\<in>set (foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) As updates). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using A U
  proof (induct updates arbitrary: As)
    case Nil thus ?case by simp
  next
    case (Cons x xs)
    have xlive: "\<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
    have step: "\<forall>s\<in>set (fst (insert_into_active_inner mode As x False)). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
      by (rule insert_into_active_inner_run_covered[where proj=proj and v=v, OF xlive Cons.prems(1)])
    have xslive: "\<forall>x'\<in>set xs. \<forall>k\<in>{lowest_tp x' + 1 .. lowest_out x'}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
    have "foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) As (x # xs)
        = foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) (fst (insert_into_active_inner mode As x False)) xs" by simp
    thus ?case using Cons.hyps[OF step xslive] by simp
  qed
  thus ?thesis by (simp add: apply_updates_list_fst)
qed

lemma wf_Sats_update_alpha_sats:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sats Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v (fst (update_alpha_sats Temporal.Past sats pseq' obs I))"
proof -
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  let ?kept = "fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)"
  let ?new_active = "fst (apply_updates_list Temporal.Past ?kept (?unparked @ ?updated) [])"
  have result_eq: "fst (update_alpha_sats Temporal.Past sats pseq' obs I) = Sats ?new_active ?stillparked"
    by (simp add: update_alpha_sats_def update_sats_time_def active'_def parked'_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  \<comment> \<open>parked side: C3/C7/C8\<close>
  have p3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?stillparked"
    and p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>'"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_alpha_sats_parked_wf[OF wf inv' dist' sub] unfolding parked'_def by blast+
  \<comment> \<open>kept base: C1/C2/C4/C6\<close>
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Past"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok I obs s"
    using update_alpha_sats_kept_wf[OF wfobs wf inv' dist' sub] unfolding active'_def by blast+
  \<comment> \<open>updates: wf+eok\<close>
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
    using update_alpha_sats_updates_wf[OF wfobs wf inv' dist' sub] unfolding active'_def parked'_def by blast
  \<comment> \<open>nopart\<close>
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) active'"
    using wf unfolding active'_def by (simp add: sorted_map_pseq_fn_sat wf_Sats_def)
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set active'. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set active'"
      and seq: "s = (if new_output a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of active' "[]" "[]" "[]" obs I] by auto
    show "\<exists>a\<in>set active'. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
      using a seq by (auto simp: update_sat_geom split: if_splits)
  qed
  have unp_pts: "\<forall>s\<in>set ?unparked. lowest_tp s = highest_tp s"
    by (rule split_passive_new_points) simp
  have wf_lh: "\<forall>s\<in>set ?kept \<union> set ?updated \<union> set ?unparked. lowest_tp s \<le> highest_tp s"
    using kc1 uwf by (auto simp: wf_Sat_Past_unfold)
  have nopart: "\<forall>a\<in>set ?kept \<union> set (?unparked @ ?updated). \<forall>b\<in>set ?kept \<union> set (?unparked @ ?updated).
       highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
     \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
     \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    by (rule nopart_from_pieces[OF ku_reg src_sorted unp_pts wf_lh])
  \<comment> \<open>union cover (feeds both fold cover and result C5 active branch)\<close>
  have ucov: "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<longrightarrow> tp_qualifies I obs j q \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_alpha_union_cover[OF wfobs wf inv' dist' sub] unfolding active'_def parked'_def by blast
  \<comment> \<open>per-cluster cover for fold_preserves_active_wf\<close>
  have coverH: "\<And>Css'. cl_inv proj I obs ooov\<alpha>' ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated) \<Longrightarrow>
       (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>
           \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  proof -
    fix Css' assume clinv: "cl_inv proj I obs ooov\<alpha>' ooov\<beta> v Css'"
      and un: "\<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated)"
    have setU: "\<Union> (set Css') = set ?kept \<union> set ?unparked \<union> set ?updated" using un by auto
    have ucov': "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<longrightarrow> tp_qualifies I obs j q
                \<longrightarrow> (\<exists>e\<in>\<Union> (set Css'). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      using ucov setU by simp
    show "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>
           \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      by (rule cover_per_cluster_from_union[OF clinv ucov'])
  qed
  \<comment> \<open>active side: C1/C2/C4/C6\<close>
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Past"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok I obs s"
    using fold_preserves_active_wf[where ooov\<alpha> = ooov\<alpha>', OF wfobs kc1 kc2 kc4 kc6 uwf nopart coverH] by blast+
  \<comment> \<open>C5 coverage\<close>
  from wf[unfolded wf_Sats_def] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have C5: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume seq: "(v, i, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    show "if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j i'
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j i'")
      case True
      then obtain i' where i': "(v, i', j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" "tp_qualifies I obs j i'" by blast
      from ucov i' obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
        and ej: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
      have eku: "e \<in> set ?kept \<union> set (?unparked @ ?updated)" using e by auto
      have jset: "j \<in> {lowest_tp e .. highest_tp e}" using ej by simp
      from apply_updates_list_covers[OF eku jset]
      obtain e' where "e' \<in> set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) ?kept (?unparked @ ?updated))"
        and "j \<in> {lowest_tp e' .. highest_tp e'}" by blast
      hence "\<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}" using nae by auto
      thus ?thesis using True by simp
    next
      case False
      have bj: "(v, j) \<in> ooov\<beta>" using seq by (auto simp: SEQ_def)
      have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
      have nact': "\<not> active_beta proj ooov\<alpha>' ooov\<beta> I obs v j" using False by (auto simp: active_beta_def)
      hence nact: "\<not> active_beta proj ooov\<alpha> ooov\<beta> I obs v j" using active_beta_mono[OF sub] by blast
      have noi: "\<not> (\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i')"
        using nact by (auto simp: active_beta_def)
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      let ?s0' = "pseq_fn_seq Temporal.Past s0 pseq'"
      have s0'in: "?s0' \<in> set parked'" using s0 by (simp add: parked'_def)
      have bt': "beta_tp ?s0' = j" using bt by (simp add: pseq_fn_seq_beta_tp)
      have bj': "(v, beta_tp ?s0') \<in> ooov\<beta>" using bt' bj by simp
      have ready: "sequence ?s0' = up (get_pseq Temporal.Past (beta_tp ?s0') pseq')"
        using update_alpha_parked'_ready[OF wf inv' dist' sub] s0'in unfolding parked'_def by blast
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr sat_val, ov)" by blast
        have "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp ?s0')"
          by (rule fires_imp_active[where proj = proj and v = v, OF inv' bj' ready csInr])
        thus False using nact' bt' by simp
      qed
      have isl: "isl (fst (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')]))"
      proof (rule ccontr)
        assume "\<not> isl (fst (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')]))"
        then obtain b where "fst (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')]) = Inr b"
          by (cases "fst (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')])") auto
        hence "compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr b, snd (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')]))"
          by (metis prod.collapse)
        thus False using notfire by blast
      qed
      have "j \<in> set (map beta_tp ?stillparked)"
        unfolding split_passive_old_beta using s0'in isl bt' by auto
      hence "\<exists>s\<in>set ?stillparked. beta_tp s = j" by auto
      thus ?thesis by (simp only: if_not_P[OF False])
    qed
  qed
  \<comment> \<open>active liveness: the 9th conjunct\<close>
  have act_live: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats_def)
  have active'_wf: "\<forall>s\<in>set active'. lowest_tp s \<le> lowest_out s"
    using wf unfolding active'_def by (auto simp: wf_Sats_def wf_Sat_def wf_Sat_pre_def pseq_fn_sat_def)
  have active'_live: "\<forall>s\<in>set active'. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume "s \<in> set active'"
    then obtain a where a: "a \<in> set (active sats)" and s_eq: "s = pseq_fn_sat Temporal.Past a pseq'"
      unfolding active'_def by auto
    have "lowest_tp s = lowest_tp a \<and> lowest_out s = lowest_out a" using s_eq by (simp add: pseq_fn_sat_def)
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'" using a act_live sub by auto
  qed
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set active'"
      and seq: "s = (if new_output a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of active' "[]" "[]" "[]" obs I] by auto
    have alt: "lowest_tp a \<le> lowest_out a" using active'_wf a by blast
    have "lowest_tp s = lowest_tp a \<and> lowest_out s \<le> lowest_out a"
      using seq alt by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'" using a active'_live by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
      using wfs by (simp add: wf_Sat_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_def wf_Sat_pre_def)
    hence "lowest_out s \<in> {lowest_out s..highest_out s}" by simp
    with reach obtain j where seqj: "(v, lowest_out s, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" and jb: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
    from jb pt have "j = lowest_tp s" by simp
    with seqj have "(v, lowest_out s, lowest_tp s) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" by simp
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'" by (auto simp: SEQ_def)
  qed
  have kept_live: "\<forall>s\<in>set ?kept. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'" using ku_live by auto
  have upd_live: "\<forall>x\<in>set (?unparked @ ?updated). \<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> ooov\<alpha>'"
    using ku_live unp_live by auto
  have a9: "\<forall>s\<in>set ?new_active. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'"
    using apply_updates_list_run_covered[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha>', OF kept_live upd_live] by simp
  \<comment> \<open>assemble the 9 conjuncts\<close>
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_def Sats.sel)
       (intro conjI; (rule a1 | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9))
qed

text \<open>(A) lift: @{const insert_alpha} preserves @{const wf_sincei} (grows ooov\<alpha> by @{term "(v,i)"},
  back_index by @{const back_index_add_\<alpha>}).  Per-key: \<alpha>_key \<noteq> v is unchanged (upgrade ooov\<alpha>\<rightarrow>insert via
  @{thm wf_Sats_cong}); \<alpha>_key = v re-keys every \<beta>\<in>back_index_all_\<beta> v through @{thm wf_Sats_update_alpha_sats}.\<close>
lemma wf_sincei_insert_alpha:
  assumes wf: "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  shows "wf_sincei wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj I obs attrs (back_index_add_\<alpha> v back_index)
           (fst (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs))"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "fst (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)"
  have wfbi: "wf_back_index proj ooov\<alpha> ooov\<beta> back_index" by (rule wf_sincei_imp_wf_back_index[OF wf])
  have dom: "sats_dom_ok back_index sats_seqs" by (rule wf_sincei_imp_sats_dom_ok[OF wf])
  from wf[unfolded wf_sincei_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and S8: "length (attrs 1) \<le> length (attrs 2)" and S9: "distinct (attrs 1) \<and> distinct (attrs 2)" by auto+
  from wf[unfolded wf_sincei_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index" by blast
  have BI': "wf_back_index proj ?\<alpha>' ooov\<beta> ?bi'" by (rule wf_back_index_add_\<alpha>[OF wfbi])
  from BI'[unfolded wf_back_index_def]
  have BI1': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b"
    and BI2': "fst ` ?\<alpha>' \<union> proj ` fst ` ooov\<beta> = fst ` set ?bi'"
    and BI3': "fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) ?bi')}" 
    by auto (metis (no_types, lifting) UnE fst_conv insert_iff insert_image)
  have vbi': "v \<in> fst ` set ?bi'" using BI2' by (auto simp: image_iff)
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ?\<alpha>'})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ?\<alpha>'})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'"
    proof (cases "\<alpha>_key = v")
      case False
      have ss'_eq: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        using False by (auto simp: insert_alpha_def Let_def case_prod_beta split: option.splits)
      have bieq: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)"
      proof -
        have "fst ` set ?bi' = insert v (fst ` ooov\<alpha>) \<union> proj ` fst ` ooov\<beta>" using BI2'[symmetric] by simp
        moreover have "fst ` set back_index = fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta>" using wfbi[unfolded wf_back_index_def] by blast
        ultimately show ?thesis using False by auto
      qed
      have \<alpha>eq: "{k. (\<alpha>_key, k) \<in> ?\<alpha>'} = {k. (\<alpha>_key, k) \<in> ooov\<alpha>}" using False by auto
      show ?thesis
      proof (cases "sats_seqs \<alpha>_key")
        case None
        hence "\<alpha>_key \<notin> fst ` set back_index" using dom by (auto simp: sats_dom_ok_def)
        thus ?thesis using ss'_eq None bieq by simp
      next
        case (Some a)
        obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using Some by (cases a) auto
        have key: "distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
        have ic': "case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key"
        proof (cases "inner \<beta>_key")
          case None thus ?thesis using key by (auto split: option.splits)
        next
          case (Some sats)
          have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using key Some by (auto split: option.splits)
          have "wf_Sats Temporal.Past proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats = wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using base False by (intro wf_Sats_cong) auto
          thus ?thesis using base Some by simp
        qed
        show ?thesis using ss'_eq sq key ic' bieq \<alpha>eq by (simp split: option.splits)
      qed
    next
      case True
      show ?thesis
      proof (cases "sats_seqs v")
        case None
        have ss'v: "?ss' v = Some (Map.empty, [i])" using None by (simp add: insert_alpha_def Let_def)
        have vnbi: "v \<notin> fst ` set back_index" using None dom by (auto simp: sats_dom_ok_def)
        have vn\<alpha>: "v \<notin> fst ` ooov\<alpha>" using vnbi wfbi by (auto simp: wf_back_index_def)
        have vn\<beta>: "v \<notin> proj ` fst ` ooov\<beta>" using vnbi wfbi by (auto simp: wf_back_index_def)
        have setpseq: "set [i] = {k. (v, k) \<in> ?\<alpha>'}" using vn\<alpha> by (force simp: image_iff)
        have innerc: "\<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> v" using vn\<beta> by (auto simp: image_iff)
        show ?thesis using True ss'v setpseq innerc vbi' by simp
      next
        case (Some a)
        obtain inner_map pseq where sq: "sats_seqs v = Some (inner_map, pseq)" using Some by (cases a) auto
        define g where "g = (\<lambda>\<beta>. fst (update_alpha_sats Temporal.Past (case inner_map \<beta> of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I))"
        have ss'v: "?ss' v = Some (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)), List.insert i pseq)"
          using sq by (simp add: insert_alpha_def Let_def case_prod_beta g_def comp_def)
        have vkey: "distinct pseq \<and> (case inner_map \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> v) \<and> v \<in> fst ` set back_index \<and> (set pseq = {i. (v, i) \<in> ooov\<alpha>})"
          using PKin[rule_format, of v \<beta>_key] sq by simp
        have dpseq: "distinct (List.insert i pseq)" using vkey by simp
        have setpseq: "set (List.insert i pseq) = {k. (v, k) \<in> ?\<alpha>'}" using vkey by auto
        have inner_mem: "map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)) \<beta>_key
              = (if \<beta>_key \<in> set (back_index_all_\<beta> v back_index) then Some (g \<beta>_key) else None)"
          by (rule map_of_map_self)
        have innerc: "case map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)) \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> v"
        proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> v back_index)")
          case True
          obtain bs where vbs: "(v, bs) \<in> set back_index" and \<beta>bs: "\<beta>_key \<in> set bs"
          proof (cases "find (\<lambda>(val, _). val = v) back_index")
            case None thus thesis using True by (simp add: back_index_all_\<beta>_def)
          next
            case (Some w)
            obtain a bs' where w: "w = (a, bs')" by (cases w)
            have "(a, bs') \<in> set back_index" using Some w by (metis find_Some_iff nth_mem)
            moreover have "a = v" using Some w by (auto simp: case_prod_beta dest: find_Some_iff[THEN iffD1])
            moreover have "\<beta>_key \<in> set bs'" using True Some w by (simp add: back_index_all_\<beta>_def)
            ultimately show thesis using that by blast
          qed
          have p\<beta>: "v = proj \<beta>_key" using wfbi[unfolded wf_back_index_def] vbs \<beta>bs by fastforce
          have \<beta>in: "\<beta>_key \<in> fst ` ooov\<beta>"
          proof -
            have inset: "(proj \<beta>_key, bs) \<in> set back_index" using vbs by (simp add: p\<beta>[symmetric])
            show ?thesis
              by (rule back_index_beta_verdicts[OF
                    wfbi[unfolded wf_back_index_def, THEN conjunct2, THEN conjunct2, THEN conjunct2]
                    wfbi[unfolded wf_back_index_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]
                    inset \<beta>bs])
          qed
          have innersats: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key (case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x)"
            using vkey \<beta>in p\<beta> by (auto split: option.splits)
          have inv'': "set (List.insert i pseq) = {k. (proj \<beta>_key, k) \<in> ?\<alpha>'}" using setpseq p\<beta> by simp
          have "wf_Sats Temporal.Past proj I obs ?\<alpha>' ooov\<beta> \<beta>_key (g \<beta>_key)"
            unfolding g_def by (rule wf_Sats_update_alpha_sats[OF Sobs innersats inv'' dpseq subset_insertI])
          thus ?thesis using True inner_mem p\<beta> \<beta>in by simp
        next
          case False
          have "\<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> v"
            using False BI3'[symmetric] back_index_all_\<beta>_add_\<alpha> by (metis (mono_tags, lifting) mem_Collect_eq)
          thus ?thesis using False inner_mem by simp
        qed
        show ?thesis using True ss'v dpseq setpseq innerc vbi' by auto
      qed
    qed
  qed
  show ?thesis
    by (rule wf_sinceiI[OF S1 S2 S3 Sobs S5 S6 S7 S8 S9
          BI'[unfolded wf_back_index_def, THEN conjunct1]
          BI'[unfolded wf_back_index_def, THEN conjunct2, THEN conjunct1]
          BI'[unfolded wf_back_index_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]
          BI'[unfolded wf_back_index_def, THEN conjunct2, THEN conjunct2, THEN conjunct2]
          PK'])
qed

text \<open>(B) building block: after the \<alpha>-update, the new active outputs of @{const update_alpha_sats} cover
  exactly the SEQ-reach (= SINCE points) over the grown \<alpha>-set @{term ooov\<alpha>'}.  Immediate from the (A) core
  @{thm wf_Sats_update_alpha_sats} + the output\<Leftrightarrow>SEQ bridge (@{thm active_out_imp_seq}/@{thm seq_imp_active_out}).\<close>
lemma update_alpha_new_reach:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "(\<Union>s\<in>set (active (fst (update_alpha_sats Temporal.Past sats pseq' obs I))). {lowest_out s..highest_out s})
       = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}"
proof -
  have wf': "wf_Sats Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v (fst (update_alpha_sats Temporal.Past sats pseq' obs I))"
    by (rule wf_Sats_update_alpha_sats[OF wfobs wf inv' dist' sub])
  show ?thesis
  proof
    show "(\<Union>s\<in>set (active (fst (update_alpha_sats Temporal.Past sats pseq' obs I))). {lowest_out s..highest_out s})
        \<subseteq> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}"
      using active_out_imp_seq[OF wf'] by auto
  next
    show "{m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
        \<subseteq> (\<Union>s\<in>set (active (fst (update_alpha_sats Temporal.Past sats pseq' obs I))). {lowest_out s..highest_out s})"
      using seq_imp_active_out[OF wf'] by auto
  qed
qed

text \<open>(B) fold-output toolkit.  @{const chain_merge}'s result Sat (the merged cluster) has output
  range covering every input Sat's output (since @{const merge_sat} takes @{term min}/@{term max} of the
  output endpoints).\<close>
text \<open>@{const split_on_opt_time_active} keeps every Sat already in the @{term new} (fired) accumulator.\<close>
lemma split_active_new_mono:
  "set new \<subseteq> set (fst (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I)))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)"
      by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    thus ?thesis using Cons.IH[of old "sat'#new" "List.remdups (out @ acc)"]
      using local.Cons by fastforce
  next
    case False
    have "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    thus ?thesis using Cons.IH[of "old @ [sat]" new acc]
      using local.Cons by presburger
  qed
qed

text \<open>@{const split_on_opt_time_active} emits only into @{term acc} or the (extended, fired) updated Sats.\<close>
lemma split_active_out_in_updated:
  "set (snd (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I)))
   \<subseteq> set acc \<union> (\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I))). {lowest_out s..highest_out s})"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)"
      by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    have outsub: "set out \<subseteq> {lowest_out sat'..highest_out sat'}"
      using update_sat_out_in_sat[of Temporal.Past sat ?pa ?ca] us by simp
    have sv_in: "sat' \<in> set (fst (snd (split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I)))"
      using split_active_new_mono[of "sat'#new" xs old "List.remdups (out @ acc)" obs I] by auto
    show ?thesis unfolding rec using Cons.IH[of old "sat'#new" "List.remdups (out @ acc)"] outsub sv_in by auto
  next
    case False
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding rec using Cons.IH[of "old @ [sat]" new acc] by simp
  qed
qed

text \<open>@{const split_on_opt_time_passive} (started empty) emits exactly the union of the unparked
  (newly-fired) Sats' output ranges — each fired Seq's emitted interval is that Sat's reach
  (@{thm compute_sat_Inr_shape}).\<close>
lemma split_passive_out_unparked_gen:
  "set acc = (\<Union>s\<in>set new. {lowest_out s..highest_out s}) \<Longrightarrow>
   set (snd (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I)))
   = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I))). {lowest_out s..highest_out s})"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  obtain seq_sat r where cs: "compute_sat Temporal.Past (beta_tp sat) I obs [beta_tp sat ..< sequence sat + 1] = (seq_sat, r)"
    by fastforce
  show ?case
  proof (cases seq_sat)
    case (Inl seq_val)
    have rec: "split_on_opt_time_passive Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_passive Temporal.Past xs (old @ [seq_val]) new acc obs I"
      using cs Inl by (simp add: Let_def)
    show ?thesis unfolding rec using Cons.IH[OF Cons.prems] by blast
  next
    case (Inr sat_val)
    have rne: "r \<noteq> Empty" using cs[unfolded Inr] by (auto simp: compute_sat_def Let_def split: if_splits)
    have sv: "lowest_out sat_val = low r \<and> highest_out sat_val = up r"
      using compute_sat_Inr_shape[OF cs[unfolded Inr]] by simp
    have rec: "split_on_opt_time_passive Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_passive Temporal.Past xs old (sat_val # new) (List.remdups ([low r ..< up r + 1] @ acc)) obs I"
      using cs Inr rne by (simp add: Let_def)
    have hyp': "set (List.remdups ([low r ..< up r + 1] @ acc)) = (\<Union>s\<in>set (sat_val # new). {lowest_out s..highest_out s})"
      using Cons.prems sv by auto
    show ?thesis unfolding rec using Cons.IH[OF hyp'] by blast
  qed
qed

text \<open>Soundness assembly: every point @{const update_sats_time} emits lies in the new active reach.\<close>
lemma update_sats_time_out_sound:
  "set (snd (update_sats_time Temporal.Past sats obs I))
   \<subseteq> (\<Union>s\<in>set (active (fst (update_sats_time Temporal.Past sats obs I))). {lowest_out s..highest_out s})"
proof -
  obtain prk unp out where sp:
    "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs I") auto
  obtain kept upd out' where sa:
    "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs I") auto
  obtain nact out'' where au:
    "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have fst_eq: "active (fst (update_sats_time Temporal.Past sats obs I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have snd_sub: "set (snd (update_sats_time Temporal.Past sats obs I)) \<subseteq> set out \<union> set out' \<union> set out''"
    using sp sa au by (auto simp: update_sats_time_def Let_def)
  have nact_super: "(\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})
                    \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
    using apply_updates_list_reach_super[where A=kept and updates="unp @ upd" and mode=Temporal.Past and res="[]"] au by simp
  have out_sub: "set out \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen) simp
    thus ?thesis using sp nact_super by auto
  qed
  have out'_sub: "set out' \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
  proof -
    have "set (snd (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs I)))
        \<subseteq> set [] \<union> (\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_active_out_in_updated)
    thus ?thesis using sa nact_super by auto
  qed
  have out''_sub: "set out'' \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
    using apply_updates_list_out_sound[where A=kept and updates="unp @ upd" and mode=Temporal.Past and res="[]"] au by simp
  show ?thesis using fst_eq snd_sub out_sub out'_sub out''_sub by auto
qed

text \<open>@{const pseq_fn_sat} (the \<alpha>-remap of an active Sat) only changes @{const seq}; the output range is kept.\<close>
text \<open>The emitted output of @{const update_sats_time} is disjoint from the original active reach (the
  @{term old_reach} filter): no already-covered verdict is re-emitted.\<close>
lemma update_sats_time_out_disj:
  "set (snd (update_sats_time Temporal.Past sats obs I)) \<inter> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) = {}"
proof -
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Past sats obs I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have "set (snd (update_sats_time Temporal.Past sats obs I)) \<subseteq> - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    unfolding snd_eq by auto
  thus ?thesis by auto
qed

text \<open>(B) per-\<beta>, the \<subseteq> direction (soundness): @{const update_alpha_sats}'s emitted output is contained
  in the SINCE delta over the grown \<alpha>-set.  Combines @{thm update_alpha_new_reach} (new reach = newSINCE),
  @{thm update_sats_time_out_sound} (emitted \<subseteq> new reach), and @{thm update_sats_time_out_disj} (emitted
  avoids old reach = oldSINCE via the bridge @{thm active_out_imp_seq}/@{thm seq_imp_active_out}).\<close>
lemma update_alpha_out_subset:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))
       \<subseteq> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
         - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
proof -
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  have ua: "update_alpha_sats Temporal.Past sats pseq' obs I = update_sats_time Temporal.Past (Sats active' parked') obs I"
    by (simp add: update_alpha_sats_def Let_def active'_def parked'_def)
  have nr: "(\<Union>s\<in>set (active (fst (update_alpha_sats Temporal.Past sats pseq' obs I))). {lowest_out s..highest_out s})
          = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}"
    by (rule update_alpha_new_reach[OF wfobs wf inv' dist' sub])
  have sound: "set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))
             \<subseteq> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}"
    using update_sats_time_out_sound[of "Sats active' parked'" obs I] nr ua by simp
  have av'_out: "(\<Union>s\<in>set active'. {lowest_out s..highest_out s}) = (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    by (auto simp: active'_def pseq_fn_sat_out)
  have oldR: "(\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})
            = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    using active_out_imp_seq[OF wf] seq_imp_active_out[OF wf] by fastforce
  have disj: "set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))
            \<inter> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m} = {}"
    using update_sats_time_out_disj[of "Sats active' parked'" obs I] ua av'_out oldR by simp
  show ?thesis using sound disj by blast
qed

text \<open>(B) coverage building block: @{const update_sat} extends a (well-formed) Sat's output range by
  exactly the points it emits — the new range is the old range plus the emitted delta.\<close>
lemma update_sat_reach_eq:
  assumes "lowest_tp sat \<le> lowest_out sat" and "lowest_out sat \<le> highest_out sat" and "highest_out sat \<le> seq sat"
  shows "{lowest_out (fst (update_sat Temporal.Past sat prev_r curr_r)) .. highest_out (fst (update_sat Temporal.Past sat prev_r curr_r))}
       = {lowest_out sat .. highest_out sat} \<union> set (snd (update_sat Temporal.Past sat prev_r curr_r))"
  using assms by (auto simp: update_sat_def Let_def split: Ranges.split)

text \<open>@{const split_on_opt_time_active}: the emitted accumulator only grows, and the kept (old) Sats
  come from the input.\<close>
lemma split_active_acc_mono:
  "set acc \<subseteq> set (snd (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I)))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)" by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    thus ?thesis using Cons.IH[where old=old and new="sat'#new" and acc="List.remdups (out @ acc)"] by auto
  next
    case False
    have "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    thus ?thesis using Cons.IH[where old="old @ [sat]" and new=new and acc=acc] by simp
  qed
qed

lemma split_active_old_subset:
  "set (fst (split_on_opt_time_active Temporal.Past xs old new acc obs I)) \<subseteq> set old \<union> set xs"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)" by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    thus ?thesis using Cons.IH[of old "sat'#new" "List.remdups (out @ acc)"] by auto
  next
    case False
    have "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    thus ?thesis using Cons.IH[of "old @ [sat]" new acc] by auto
  qed
qed

text \<open>@{const split_on_opt_time_active}: the updated (extended) Sats' reach lies in @{term new} \<union> the
  inputs' reach \<union> the emitted output (each fired Sat is its old range plus its emitted delta,
  @{thm update_sat_reach_eq}).\<close>
lemma split_active_upd_reach:
  "\<forall>s\<in>set xs. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s \<Longrightarrow>
   (\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I))). {lowest_out s..highest_out s})
   \<subseteq> (\<Union>s\<in>set new. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set xs. {lowest_out s..highest_out s})
     \<union> set (snd (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I)))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  have bnd: "lowest_tp sat \<le> lowest_out sat \<and> lowest_out sat \<le> highest_out sat \<and> highest_out sat \<le> seq sat"
    using Cons.prems by simp
  have bnds_xs: "\<forall>s\<in>set xs. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
    using Cons.prems by simp
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)" by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    have sat'_reach: "{lowest_out sat'..highest_out sat'} = {lowest_out sat..highest_out sat} \<union> set out"
      using update_sat_reach_eq[of sat ?pa ?ca] bnd us by simp
    have outsub: "set out \<subseteq> set (snd (snd (split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I)))"
      using split_active_acc_mono[of "List.remdups (out @ acc)" xs old "sat'#new" obs I] by auto
    show ?thesis unfolding rec using Cons.IH[OF bnds_xs, of old "sat'#new" "List.remdups (out @ acc)"] sat'_reach outsub by auto
  next
    case False
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding rec using Cons.IH[OF bnds_xs, of "old @ [sat]" new acc] by auto
  qed
qed

lemma apply_updates_list_reach_subset:
  assumes wfobs: "wf_obs_seq obs"
      and kc1: "\<forall>a\<in>set kept. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
      and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
      and kc4: "\<not> overlap kept Temporal.Past"
      and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok I obs a"
      and uwf: "\<forall>x\<in>set updates. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x"
  shows "(\<Union>s\<in>set (fst (apply_updates_list Temporal.Past kept updates [])). {lowest_out s..highest_out s})
       \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set updates. {lowest_out s..highest_out s})"
proof -
  have inv0: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v (map (\<lambda>a. {a}) kept)"
    by (rule cl_inv_singletons[OF wfobs kc1 kc2 kc4 kc6])
  obtain Css' where F: "foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) (map set_merge (map (\<lambda>a. {a}) kept)) updates = map set_merge Css'"
    and inv': "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css'"
    and un': "\<Union> (set Css') = \<Union> (set (map (\<lambda>a. {a}) kept)) \<union> set updates"
    using cluster_fold[OF wfobs inv0 uwf] by blast
  have msingle: "map set_merge (map (\<lambda>a. {a}) kept) = kept" by (simp add: set_merge_singleton comp_def)
  have bridge: "fst (apply_updates_list Temporal.Past kept updates []) = map set_merge Css'"
    using F msingle by (simp add: apply_updates_list_fst)
  have un: "\<Union> (set Css') = set kept \<union> set updates" using un' by auto
  have "(\<Union>s\<in>set (fst (apply_updates_list Temporal.Past kept updates [])). {lowest_out s..highest_out s})
      = (\<Union>S\<in>set Css'. {lowest_out (set_merge S)..highest_out (set_merge S)})"
    using bridge by auto
  also have "\<dots> \<subseteq> (\<Union>S\<in>set Css'. \<Union>e\<in>S. {lowest_out e..highest_out e})"
  proof (rule UN_mono[OF subset_refl])
    fix S assume "S \<in> set Css'"
    hence cv: "output_convex S" using inv' by (auto simp: cl_inv_def)
    show "{lowest_out (set_merge S)..highest_out (set_merge S)} \<subseteq> (\<Union>e\<in>S. {lowest_out e..highest_out e})"
      using cv by (auto simp: output_convex_def set_merge_sel)
  qed
  also have "\<dots> = (\<Union>e\<in>\<Union>(set Css'). {lowest_out e..highest_out e})" by auto
  also have "\<dots> = (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set updates. {lowest_out s..highest_out s})"
    using un by auto
  finally show ?thesis .
qed

text \<open>(B) per-\<beta> output = SINCE-delta.  \<subseteq> is @{thm update_alpha_out_subset}.  \<supseteq> (coverage): every new
  SINCE point is in the new active reach (= newSINCE, @{thm update_alpha_new_reach}), which by the no-bridge
  fold (@{thm apply_updates_list_reach_subset}) lies in the old reach \<union> the emitted output; not being old,
  it is emitted and survives the @{term old_reach} filter.\<close>
lemma update_alpha_out:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))
       = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
         - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
proof (rule equalityI)
  show "set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))
      \<subseteq> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
        - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    by (rule update_alpha_out_subset[OF wfobs wf inv' dist' sub])
next
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  have ua: "update_alpha_sats Temporal.Past sats pseq' obs I = update_sats_time Temporal.Past (Sats active' parked') obs I"
    by (simp add: update_alpha_sats_def Let_def active'_def parked'_def)
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past active' [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past active' [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_alpha_sats Temporal.Past sats pseq' obs I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))) (List.remdups (out @ out' @ out''))"
    using ua sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_alpha_sats Temporal.Past sats pseq' obs I)) = nact"
    using ua sp sa au by (simp add: update_sats_time_def Let_def)
  have newR: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s}) = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}"
    using update_alpha_new_reach[OF wfobs wf inv' dist' sub] nact_eq by simp
  have av'_out: "(\<Union>s\<in>set active'. {lowest_out s..highest_out s}) = (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    by (auto simp: active'_def pseq_fn_sat_out)
  have oldR: "(\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    using active_out_imp_seq[OF wf] seq_imp_active_out[OF wf] by fastforce
  have kc: "\<forall>a\<in>set kept. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v a"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Past"
   and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok I obs a"
    using update_alpha_sats_kept_wf[OF wfobs wf inv' dist' sub] sa by (auto simp: active'_def)
  have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v x \<and> sat_endpoints_ok I obs x"
    using update_alpha_sats_updates_wf[OF wfobs wf inv' dist' sub] sp sa by (simp add: active'_def parked'_def)
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset[OF wfobs kc kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set active'" using split_active_old_subset[of active' "[]" "[]" "[]" obs I] sa by simp
  have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen) simp
    thus ?thesis using sp by simp
  qed
  have act'_bounds: "\<forall>s\<in>set active'. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
  proof
    fix s assume "s \<in> set active'"
    then obtain s0 where s0: "s0 \<in> set (active sats)" and se: "s = pseq_fn_sat Temporal.Past s0 pseq'"
      unfolding active'_def by auto
    have "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0" using s0 wf by (simp add: wf_Sats_def)
    hence "lowest_tp s0 \<le> lowest_out s0 \<and> lowest_out s0 \<le> highest_out s0 \<and> highest_out s0 \<le> seq s0" by (auto simp: wf_Sat_Past_unfold)
    thus "lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
      using se by (auto simp: pseq_fn_sat_def Let_def)
  qed
  have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set active'. {lowest_out s..highest_out s}) \<union> set out'"
  proof -
    have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set ([]::Sat list). {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})
          \<union> set (snd (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)))"
      by (rule split_active_upd_reach[OF act'_bounds])
    thus ?thesis using sa by simp
  qed
  have claimA: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set (out @ out' @ out'')"
    apply (rule subset_trans)
     apply blast
    by (smt (verit, ccfv_threshold) UN_iff Un_iff aul_sub av'_out kept_sub set_append
        subset_eq unp_out upd_sub)
  show "{m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
      - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}
      \<subseteq> set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))"
  proof
    fix m assume "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
                    - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    hence mnew: "m \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
      and mold: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using newR oldR by auto
    have "m \<in> set (out @ out' @ out'')" using mnew claimA mold 
      by auto force
    moreover have "m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))"
      using mold av'_out by auto fastforce+
    ultimately show "m \<in> set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))"
      using snd_eq by auto
  qed
qed


lemma insert_alpha_out:
  assumes wf: "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is)
              (snd (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)))
       = (\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  have wfbi: "wf_back_index proj ooov\<alpha> ooov\<beta> back_index" by (rule wf_sincei_imp_wf_back_index[OF wf])
  have dom: "sats_dom_ok back_index sats_seqs" by (rule wf_sincei_imp_sats_dom_ok[OF wf])
  have Sobs: "wf_obs_seq obs" using wf by (simp add: wf_sincei_def)
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using wf by (simp add: wf_sincei_def)
  from wf[unfolded wf_sincei_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index" by blast
  from wfbi[unfolded wf_back_index_def] have BI3: "fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}" by blast
  have since_seq: "\<And>w m A. ((w, m) \<in> SINCE I obs attrs A ooov\<beta>)
        = (\<exists>j. (w, m, j) \<in> SEQ proj A ooov\<beta> \<and> tp_qualifies I obs j m)"
    by (auto simp: SINCE_def SEQ_def pj)
  define D where "D = (\<lambda>w. {m. \<exists>j. (w, m, j) \<in> SEQ proj ?\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
                          - {m. \<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m})"
  have Dchar: "\<And>w. D w = {m. (w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
    unfolding D_def using since_seq by auto
  have cov: "\<And>w m. (w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>
                \<Longrightarrow> w \<in> set (back_index_all_\<beta> v back_index)"
  proof -
    fix w m assume "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    hence pin: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta>"
      and pout: "(w, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" by auto
    from pin obtain j where seq: "(w, m, j) \<in> SEQ proj ?\<alpha>' ooov\<beta>"
      and ir: "tp_qualifies I obs j m" using since_seq by blast
    have wb: "w \<in> fst ` ooov\<beta>" using seq by (force simp: SEQ_def image_iff)
    have projwv: "proj w = v"
    proof (rule ccontr)
      assume ne: "proj w \<noteq> v"
      have "(w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seq ne by (auto simp: SEQ_def)
      hence "(w, m) \<in> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using ir since_seq by blast
      with pout show False ..
    qed
    have "w \<in> set (back_index_all_\<beta> (proj w) back_index)" using wb BI3 by auto
    thus "w \<in> set (back_index_all_\<beta> v back_index)" using projwv by simp
  qed
  have RHS_eq: "(\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)
      = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. output.Val m w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    then obtain p where xp: "x = (\<lambda>(w, m). output.Val m w) p"
      and pin: "p \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" by blast
    obtain w m where pwm: "p = (w, m)" by (cases p)
    have xwm: "x = output.Val m w" using xp pwm by simp
    have d: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" using pin pwm by simp
    have "w \<in> set (back_index_all_\<beta> v back_index)" using d cov by blast
    moreover have "m \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. output.Val m w) ` (D w))"
      using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. output.Val m w) ` (D w))"
    then obtain w where w: "w \<in> set (back_index_all_\<beta> v back_index)"
      and xw: "x \<in> (\<lambda>m. output.Val m w) ` (D w)" by blast
    obtain m where mD: "m \<in> D w" and xwm: "x = output.Val m w" using xw by blast
    have dm: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" using mD by (simp add: Dchar)
    have "output.Val m w \<in> (\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      by (rule image_eqI[OF _ dm]) simp
    thus "x \<in> (\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      using xwm by simp
  qed
  show ?thesis
  proof (cases "sats_seqs v")
    case None
    have vnbi: "v \<notin> fst ` set back_index" using None dom by (auto simp: sats_dom_ok_def)
    have "find (\<lambda>(val, _). val = v) back_index = None"
      using vnbi by (auto simp: find_None_iff image_iff case_prod_beta)
    hence allbeta: "back_index_all_\<beta> v back_index = []" by (simp add: back_index_all_\<beta>_def)
    have "snd (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs) = []"
      using None by (simp add: insert_alpha_def)
    hence lhs0: "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is)
                  (snd (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs))) = {}"
      by (simp)
    have rhs0: "(\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>) = {}"
      using RHS_eq allbeta by simp
    show ?thesis by (simp only: lhs0 rhs0)
  next
    case (Some a)
    obtain inner_map pseq where sq: "sats_seqs v = Some (inner_map, pseq)" using Some by (cases a) auto
    have outp_eq: "snd (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)
        = map (\<lambda>w. (w, snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)))
            (back_index_all_\<beta> v back_index)"
      using sq by (simp add: insert_alpha_def Let_def case_prod_beta comp_def)
    have perw: "\<And>w. w \<in> set (back_index_all_\<beta> v back_index) \<Longrightarrow>
        set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)) = D w"
    proof -
      fix w assume w: "w \<in> set (back_index_all_\<beta> v back_index)"
      obtain bs where vbs: "(v, bs) \<in> set back_index" and wbs: "w \<in> set bs"
      proof (cases "find (\<lambda>(val, _). val = v) back_index")
        case None thus thesis using w by (simp add: back_index_all_\<beta>_def)
      next
        case (Some ww)
        obtain a' bs' where ww: "ww = (a', bs')" by (cases ww)
        have "(a', bs') \<in> set back_index" using Some ww by (metis find_Some_iff nth_mem)
        moreover have "a' = v" using Some ww by (auto simp: case_prod_beta dest: find_Some_iff[THEN iffD1])
        moreover have "w \<in> set bs'" using w Some ww by (simp add: back_index_all_\<beta>_def)
        ultimately show thesis using that by blast
      qed
      have p\<beta>: "v = proj w" using wfbi[unfolded wf_back_index_def] vbs wbs by fastforce
      have \<beta>in: "w \<in> fst ` ooov\<beta>"
      proof -
        have inset: "(proj w, bs) \<in> set back_index" using vbs by (simp add: p\<beta>[symmetric])
        show ?thesis
          by (rule back_index_beta_verdicts[OF
                wfbi[unfolded wf_back_index_def, THEN conjunct2, THEN conjunct2, THEN conjunct2]
                wfbi[unfolded wf_back_index_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]
                inset wbs])
      qed
      have vkey: "distinct pseq \<and> (case inner_map w of
          Some sats \<Rightarrow> w \<in> fst ` ooov\<beta> \<and> v = proj w \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> w sats
        | None \<Rightarrow> w \<notin> fst ` ooov\<beta> \<or> proj w \<noteq> v) \<and> v \<in> fst ` set back_index \<and> (set pseq = {i. (v, i) \<in> ooov\<alpha>})"
        using PKin[rule_format, of v w] sq by simp
      have dpseq: "distinct (List.insert i pseq)" using vkey by simp
      have setpseq: "set (List.insert i pseq) = {k. (v, k) \<in> ?\<alpha>'}" using vkey by auto
      have innersats: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> w (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x)"
        using vkey \<beta>in p\<beta> by (auto split: option.splits)
      have inv'': "set (List.insert i pseq) = {k. (proj w, k) \<in> ?\<alpha>'}" using setpseq p\<beta> by simp
      show "set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)) = D w"
        unfolding D_def by (rule update_alpha_out[OF Sobs innersats inv'' dpseq subset_insertI])
    qed
    have lhsS: "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is)
                  (snd (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)))
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. output.Val m w) ` set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)))"
      unfolding outp_eq by (auto simp: List.maps_eq case_prod_beta)
    have lhsD: "(\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. output.Val m w) ` set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)))
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. output.Val m w) ` (D w))"
    proof (rule SUP_cong[OF refl])
      fix w assume w: "w \<in> set (back_index_all_\<beta> v back_index)"
      show "(\<lambda>m. output.Val m w) ` set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I))
          = (\<lambda>m. output.Val m w) ` (D w)"
        using perw[OF w] by simp
    qed
    show ?thesis using lhsS lhsD RHS_eq by simp
  qed
qed


lemma since_op_step_Val:
  assumes wf:  "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and wm:  "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
      and len: "length v = length (attrs k)"
      and st:  "step (since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v) = (out, M)"
  shows "\<exists>back_index' sats_seqs'. M = since_op f proj I obs attrs back_index' sats_seqs' \<and>
     wf_sincei wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs attrs back_index' sats_seqs' \<and> 
set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (if k = 1 then SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> else SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
proof (cases "k = 1")
  case True
  obtain ss' outp where ia: "insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs = (ss', outp)"
    by (cases "insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs") auto
  have stu: "step (since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v)
             = (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp,
                since_op f proj I obs attrs (back_index_add_\<alpha> v back_index) ss')"
    using True ia by (simp add: Let_def case_prod_beta)
  have outeq: "out = List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp"
    and Meq: "M = since_op f proj I obs attrs (back_index_add_\<alpha> v back_index) ss'"
    using st stu by auto
  have wf': "wf_sincei wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj I obs attrs (back_index_add_\<alpha> v back_index) ss'"
  proof -
    have e: "ss' = fst (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)" using ia by simp
    show ?thesis unfolding e by (rule wf_sincei_insert_alpha[OF wf])
  qed
  have outeq': "set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have op: "outp = snd (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
      using ia by simp
    have base: "(\<lambda>(w, m). output.Val m w) ` {(w, m). \<exists>is. (w, is) \<in> set outp \<and> m \<in> set is}
              = (\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      using insert_alpha_out[OF wf, of v i]
      unfolding op[symmetric] maps_Val_set[of "\<lambda>x. x"] .
    hence PD: "{(w, m). \<exists>is. (w, is) \<in> set outp \<and> m \<in> set is}
             = SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      by (simp add: Val_image_eq_iff)
    show ?thesis unfolding outeq maps_Val_set PD ..
  qed
  show ?thesis using Meq wf' outeq' True by auto
next
  case False
  obtain ss' outp where ib: "insert_beta Temporal.Past (proj v) v i I obs sats_seqs = (ss', outp)"
    by (cases "insert_beta Temporal.Past (proj v) v i I obs sats_seqs") auto
  have stu: "step (since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v)
             = (map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp,
                since_op f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss')"
    using False ib by (simp add: Let_def case_prod_beta)
  have outeq: "out = map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp"
    and Meq: "M = since_op f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
    using st stu by auto
  have wf': "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
  proof -
    have e: "ss' = fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)" using ib by simp
    show ?thesis unfolding e by (rule wf_sincei_insert_beta[OF wf])
  qed
  have outeq': "set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    from wf[unfolded wf_sincei_def] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
      and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" by blast+
    have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
    have since_seq: "\<And>m. ((v, m) \<in> SINCE I obs attrs ooov\<alpha> ooov\<beta>)
          = (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)"
      by (auto simp: SINCE_def SEQ_def pj)
    have op: "outp = snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)" using ib by simp
    have so: "set outp = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                \<and> tp_qualifies I obs i m
                \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)}"
      using insert_beta_out[OF wf] op by simp
    have eqD: "{m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                \<and> tp_qualifies I obs i m
                \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)}
            = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                \<and> tp_qualifies I obs i m
                \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
      using since_seq by auto
    have sd: "SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>
        = (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                \<and> tp_qualifies I obs i m
                \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
      by (rule since_delta_via_seq[OF pj])
    have "set out = (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` set outp" using outeq by simp
    also have "\<dots> = (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                \<and> tp_qualifies I obs i m
                \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
      using so eqD by simp
    also have "\<dots> = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      unfolding sd by (simp add: image_image)
    finally show ?thesis .
  qed 
  show ?thesis using Meq wf' outeq' False by auto
qed


lemma insert_time_dom:
  "(fst (insert_time Temporal.Past tp obs' I back_index sats_seqs) \<alpha>_key = None)
     = (\<alpha>_key \<notin> fst ` set back_index)"
  by (simp add: insert_time_def Let_def map_of_zip_map set_back_index_all_\<alpha>)

lemma insert_time_lookup:
  assumes a: "sats_seqs \<alpha>_key = Some (inner, pseq)" and m: "\<alpha>_key \<in> fst ` set back_index"
  shows "fst (insert_time Temporal.Past tp obs' I back_index sats_seqs) \<alpha>_key
       = Some (map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                   (back_index_all_\<beta> \<alpha>_key back_index))), pseq)"
  using a m by (simp add: insert_time_def Let_def map_of_zip_map set_back_index_all_\<alpha> comp_def)


definition active_seq_maximal :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> bool" where
  "active_seq_maximal proj ooov\<alpha> v sats \<longleftrightarrow> (\<forall>s \<in> set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>)"

definition parked_seq_maximal :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> bool" where
  "parked_seq_maximal proj ooov\<alpha> v sats \<longleftrightarrow> (\<forall>s \<in> set (parked sats). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"


lemma qual_band_obs_insert_mono:
  assumes wf:     "wf_obs_seq obs"
    and notlit:   "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo:     "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi:     "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and r:        "qual_band I obs j (Ranges.Range lo hi) = Range a b"
    and r':       "qual_band I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi) = Range a' b'"
  shows "a' \<le> a \<and> b \<le> b'"
proof -
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)"
    by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have am: "in_range a (qual_band I obs j (Ranges.Range lo hi))"
    using r qual_band_le[OF r] by (simp add: in_range_def)
  have aq: "tp_qualifies I obs j a" and ar: "in_range a (Ranges.Range lo hi)"
    using qual_band_in_range[OF wf] am by auto
  have aq': "tp_qualifies I (insert_into_obsseq tp ts obs) j a"
    by (rule approximation_obs_mono[OF wf notlit tslo tshi aq])
  have "in_range a (qual_band I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi))"
    using qual_band_in_range[OF wf'] aq' ar by auto
  hence A: "a' \<le> a" using r' by (simp add: in_range_def)
  have bm: "in_range b (qual_band I obs j (Ranges.Range lo hi))"
    using r qual_band_le[OF r] by (simp add: in_range_def)
  have bq: "tp_qualifies I obs j b" and br: "in_range b (Ranges.Range lo hi)"
    using qual_band_in_range[OF wf] bm by auto
  have bq': "tp_qualifies I (insert_into_obsseq tp ts obs) j b"
    by (rule approximation_obs_mono[OF wf notlit tslo tshi bq])
  have "in_range b (qual_band I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi))"
    using qual_band_in_range[OF wf'] bq' br by auto
  hence B: "b \<le> b'" using r' by (simp add: in_range_def)
  show ?thesis using A B by simp
qed

lemma update_sat_time_wf:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok I obs sat"
      and live:   "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v
           (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                              (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
proof -
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    and ho_eq: "highest_out sat = min b2 (seq sat)"
    and a2ho: "a2 \<le> highest_out sat"
    using eok  by (auto simp: sat_endpoints_ok_def)
  from old have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
    and outo: "{lowest_out sat..highest_out sat} = {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs j q}"
    and rso: "region_subsumes proj I obs ooov\<alpha> v sat"
    by (auto simp: wf_Sat_def)
  from preo have ltht: "lowest_tp sat \<le> highest_tp sat"
    and loho: "lowest_out sat \<le> highest_out sat"
    and lolt: "lowest_tp sat \<le> lowest_out sat"
    and htho: "highest_tp sat \<le> highest_out sat"
    and hoseq: "highest_out sat \<le> seq sat"
    and ltseq: "lowest_tp sat \<le> seq sat"
    and blt\<beta>: "(v, lowest_tp sat) \<in> ooov\<beta>"
    and bht\<beta>: "(v, highest_tp sat) \<in> ooov\<beta>"
    and ptop: "\<forall>i\<in>{highest_tp sat + 1 .. seq sat}. (proj v, i) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab1: "a1 \<le> b1" using qual_band_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] ial a1r by auto
  obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
    using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
  have b2ho: "highest_out sat \<le> b2'" using gh ho_eq by (simp add: min.coboundedI1)
  have res_eq: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))) (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
              = Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat))"
    unfolding apl' aph' using a1lo b2ho by (simp add: update_sat_def Let_def min_def max_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have flt: "find (inside_tp (lowest_tp sat)) obs' = Some (obs_cover (lowest_tp sat) obs')" by (rule wf_obs_seq_find[OF Sobs'])
  have fht: "find (inside_tp (highest_tp sat)) obs' = Some (obs_cover (highest_tp sat) obs')" by (rule wf_obs_seq_find[OF Sobs'])
  have bound: "\<And>j q. lowest_tp sat \<le> j \<Longrightarrow> j \<le> highest_tp sat \<Longrightarrow> j \<le> q \<Longrightarrow> (\<forall>k\<in>{j+1..q}. (proj v,k) \<in> ooov\<alpha>)
                 \<Longrightarrow> tp_qualifies I obs' j q \<Longrightarrow> q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}"
  proof -
    fix j q assume ltj: "lowest_tp sat \<le> j" and jht: "j \<le> highest_tp sat"
      and jq: "j \<le> q" and runj: "\<forall>k\<in>{j+1..q}. (proj v,k) \<in> ooov\<alpha>" and irq: "tp_qualifies I obs' j q"
    have qseq: "q \<le> seq sat"
    proof (rule ccontr)
      assume "\<not> q \<le> seq sat" hence "seq sat + 1 \<le> q" by simp
      moreover have "j + 1 \<le> seq sat + 1" using jht htho hoseq by simp
      ultimately have "seq sat + 1 \<in> {j+1..q}" by simp
      hence "(proj v, seq sat + 1) \<in> ooov\<alpha>" using runj by blast
      thus False using seqmax by simp
    qed
    have qmem: "in_range q (qual_band I obs' j (Ranges.Range (lowest_tp sat) (seq sat)))"
      using qual_band_in_range[OF Sobs'] irq ltj jq qseq by (auto simp: in_range_def)
    then obtain aj bj where apj: "qual_band I obs' j (Ranges.Range (lowest_tp sat) (seq sat)) = Range aj bj"
      by (cases "qual_band I obs' j (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
    have qaj: "aj \<le> q" and qbj: "q \<le> bj" using qmem apj by (auto simp: in_range_def)
    have el: "a1' \<le> aj" by (rule qual_band_min_anchor_mono[OF Sobs' ltj apl' apj])
    have eh: "bj \<le> b2'" by (rule qual_band_max_anchor_mono[OF Sobs' jht apj aph'])
    have "a1' \<le> q" using el qaj by simp
    hence ql: "max a1' (lowest_tp sat) \<le> q" using ltj jq by simp
    have "q \<le> b2'" using eh qbj by simp
    hence "q \<le> min b2' (seq sat)" using qseq by simp
    with ql show "q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}" by simp
  qed
  have reach': "{max a1' (lowest_tp sat) .. min b2' (seq sat)} = {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs' j q}"
  proof (rule equalityI; rule subsetI)
    fix q assume qin: "q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}"
    have qlt: "lowest_tp sat \<le> q" and qa1': "a1' \<le> q" and qseq: "q \<le> seq sat" and qb2': "q \<le> b2'" using qin by auto
    consider (mid) "lowest_out sat \<le> q \<and> q \<le> highest_out sat" | (low) "q < lowest_out sat" | (high) "highest_out sat < q" by linarith
    then show "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs' j q}"
    proof cases
      case mid
      hence "q \<in> {lowest_out sat .. highest_out sat}" by simp
      with outo obtain j where j: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "lowest_tp sat \<le> j" "j \<le> highest_tp sat" "tp_qualifies I obs j q" by blast
      have "tp_qualifies I obs' j q" using j(4) unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
      with j(1,2,3) show ?thesis by blast
    next
      case low
      have lolt: "lowest_tp sat < lowest_out sat" using qlt low by simp
      have loa1: "lowest_out sat = a1" using lo_eq lolt by (simp add: max_def split: if_splits)
      have qb1: "q \<le> b1'" using low loa1 ab1 conjunct2[OF gl] by simp
      have runlt: "\<forall>k\<in>{lowest_tp sat+1..q}. (proj v,k) \<in> ooov\<alpha>" using live low by auto
      have "(v,q,lowest_tp sat) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using qlt blt\<beta> runlt by (auto simp: SEQ_def)
      moreover have "tp_qualifies I obs' (lowest_tp sat) q"
      proof -
        have "in_range q (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
          using qa1' qb1 apl' by (simp add: in_range_def)
        thus ?thesis using qual_band_in_range[OF Sobs'] by auto
      qed
      ultimately show ?thesis using ltht by blast
    next
      case high
      have qa2': "a2' \<le> q" using high a2ho conjunct1[OF gh] by simp
      have runht: "\<forall>k\<in>{highest_tp sat+1..q}. (proj v,k) \<in> ooov\<alpha>" using ptop qseq by auto
      have "(v,q,highest_tp sat) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using high htho bht\<beta> runht by (auto simp: SEQ_def)
      moreover have "tp_qualifies I obs' (highest_tp sat) q"
      proof -
        have "in_range q (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
          using qa2' qb2' aph' by (simp add: in_range_def)
        thus ?thesis using qual_band_in_range[OF Sobs'] by auto
      qed
      ultimately show ?thesis using ltht by blast
    qed
  next
    fix q assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs' j q}"
    then obtain j where jb1: "lowest_tp sat \<le> j" and jb2: "j \<le> highest_tp sat" and sqj: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and irj: "tp_qualifies I obs' j q" by blast
    have jq: "j \<le> q" and rj: "\<forall>k\<in>{j+1..q}. (proj v,k) \<in> ooov\<alpha>" using sqj by (auto simp: SEQ_def)
    show "q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}" by (rule bound[OF jb1 jb2 jq rj irj])
  qed
  have loslo: "max a1' (lowest_tp sat) \<le> lowest_out sat" using conjunct1[OF gl] lo_eq by (metis max.mono order_refl)
  have hosho: "highest_out sat \<le> min b2' (seq sat)" using conjunct2[OF gh] ho_eq by (metis min.mono order_refl)
  have lo'ho': "max a1' (lowest_tp sat) \<le> min b2' (seq sat)" using loslo hosho loho by linarith
  have rs': "region_subsumes proj I obs' ooov\<alpha> v (Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat)))"
    unfolding region_subsumes_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp i assume tlt: "lowest_tp sat \<le> tp" and tht: "tp \<le> highest_tp sat" and ti: "tp \<le> i"
      and iri: "tp_qualifies I obs' tp i" and runi: "\<forall>k\<in>{tp+1..<i+1}. (proj v,k) \<in> ooov\<alpha>"
    have run': "\<forall>k\<in>{tp+1..i}. (proj v,k) \<in> ooov\<alpha>" using runi by auto
    have "i \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}" by (rule bound[OF tlt tht ti run' iri])
    thus "max a1' (lowest_tp sat) \<le> i \<and> i \<le> min b2' (seq sat)" by simp
  qed
  have pre': "wf_Sat_pre Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v (Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat)))"
    using preo lo'ho' htho hosho by (auto simp: wf_Sat_pre_Past_unfold)
  show ?thesis unfolding res_eq using pre' reach' rs' by (simp add: wf_Sat_def Sat.sel)
qed

(* kept_time_wf REMOVED (2026-06-12): superseded — its no-fire identity argument is inlined
   (in band form, with both prev/curr pins) directly in update_sat_time_step_wf / _step_eok. *)

lemma update_sat_time_step_wf:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok I obs sat"
      and live:   "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v
           (if new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
            then fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                                   (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
            else sat)"
proof (cases "new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))")
  case True
  thus ?thesis using update_sat_time_wf[OF wfobs old eok live seqmax obs' notlit tslo tshi] by simp
next
  case False
  hence ncurr: "\<not> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))" by simp
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    and ho_eq: "highest_out sat = min b2 (seq sat)"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  from old have loho: "lowest_out sat \<le> highest_out sat" and hoseq: "highest_out sat \<le> seq sat"
    and ltlo: "lowest_tp sat \<le> lowest_out sat"
    by (auto simp: wf_Sat_Past_unfold)
  have ab1: "a1 \<le> b1" using qual_band_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] ial a1r by auto
  obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
    using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2'mem: "in_range a2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'mem: "in_range b2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have a2'lt: "lowest_tp sat \<le> a2'"
    using qual_band_in_range[OF Sobs'] a2'mem by (auto simp: in_range_def)
  have b2'seq: "b2' \<le> seq sat"
    using qual_band_in_range[OF Sobs'] b2'mem by (auto simp: in_range_def)
  have ovc: "overlapping (Ranges.Range a2' b2') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a2' b2'"
    using a2'lt b2'seq qual_band_le[OF aph']
    by (simp add: overlapping_def Let_def is_empty_def max.absorb1 max.absorb2 min.absorb1 min.absorb2
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have nb: "b2' \<le> highest_out sat"
    using ncurr by (simp add: new_output_def aph' ovc)
  have nprev: "\<not> new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using False by simp
  have a1'memP: "in_range a1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
  have b1'memP: "in_range b1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
  have a1'ltP: "lowest_tp sat \<le> a1'"
    using qual_band_in_range[OF Sobs'] a1'memP by (auto simp: in_range_def)
  have b1'seqP: "b1' \<le> seq sat"
    using qual_band_in_range[OF Sobs'] b1'memP by (auto simp: in_range_def)
  have ovcP: "overlapping (Ranges.Range a1' b1') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a1' b1'"
    using a1'ltP b1'seqP qual_band_le[OF apl']
    by (simp add: overlapping_def Let_def is_empty_def max.absorb1 max.absorb2 min.absorb1 min.absorb2
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have na: "lowest_out sat \<le> a1'"
    using nprev by (simp add: new_output_def apl' ovcP)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
  have a1'lo_eq: "a1' = lowest_out sat" using a1lo na by simp
  have e1: "max (min a1' (lowest_out sat)) (lowest_tp sat) = lowest_out sat"
    using a1'lo_eq ltlo by (simp add: max.absorb1)
  have e2: "min (max b2' (highest_out sat)) (seq sat) = highest_out sat"
    using nb hoseq by (simp add: max.absorb2 min.absorb1)
  have rid: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                               (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))) = sat"
    unfolding apl' aph' using e1 e2
    by (cases sat) (simp add: update_sat_def Let_def)
  have "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v
          (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                             (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
    by (rule update_sat_time_wf[OF wfobs old eok live seqmax obs' notlit tslo tshi])
  hence "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v sat" using rid by simp
  thus ?thesis using False by simp
qed

lemma update_sat_time_eok:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok I obs sat"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "sat_endpoints_ok I obs'
           (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                              (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
proof -
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    and ho_eq: "highest_out sat = min b2 (seq sat)"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_def)
  from old have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat" by (rule wf_Sat_imp_pre)
  from preo have loho: "lowest_out sat \<le> highest_out sat" and hoseq: "highest_out sat \<le> seq sat"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab1: "a1 \<le> b1" using qual_band_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] ial a1r by auto
  obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
    using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
  have b2ho: "highest_out sat \<le> b2'" using gh ho_eq by (simp add: min.coboundedI1)
  have res_eq: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))) (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
              = Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat))"
    unfolding apl' aph' using a1lo b2ho by (simp add: update_sat_def Let_def min_def max_def)
  have hosho: "highest_out sat \<le> min b2' (seq sat)" using conjunct2[OF gh] ho_eq by (metis min.mono order_refl)
  have a2'ho': "a2' \<le> min b2' (seq sat)" using conjunct1[OF gh] a2ho hosho by simp
  show ?thesis unfolding res_eq sat_endpoints_ok_def Sat.sel using apl' aph' a2'ho' by auto
qed

lemma update_sat_time_step_eok:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok I obs sat"
      and live:   "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "sat_endpoints_ok I obs'
           (if new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
            then fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                                   (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
            else sat)"
proof (cases "new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))")
  case True
  thus ?thesis
    using update_sat_time_eok[OF wfobs old eok obs' notlit tslo tshi] by simp
next
  case False
  hence ncurr: "\<not> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))" by simp
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    and ho_eq: "highest_out sat = min b2 (seq sat)"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)  have a2'mem: "in_range a2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'mem: "in_range b2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have a2'lt: "lowest_tp sat \<le> a2'"
    using qual_band_in_range[OF Sobs'] a2'mem by (auto simp: in_range_def)
  have b2'seq: "b2' \<le> seq sat"
    using qual_band_in_range[OF Sobs'] b2'mem by (auto simp: in_range_def)
  have ovc: "overlapping (Ranges.Range a2' b2') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a2' b2'"
    using a2'lt b2'seq qual_band_le[OF aph']
    by (simp add: overlapping_def Let_def is_empty_def max.absorb1 max.absorb2 min.absorb1 min.absorb2
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have nb: "b2' \<le> highest_out sat"
    using ncurr by (simp add: new_output_def aph' ovc)
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have hob2': "highest_out sat \<le> b2'" using conjunct2[OF gh] ho_eq
    by (metis min.coboundedI1)
  have "sat_endpoints_ok I obs'
          (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                             (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
    by (rule update_sat_time_eok[OF wfobs old eok obs' notlit tslo tshi])
  moreover have rid: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                             (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))) = sat"
  proof -
    from old have loho: "lowest_out sat \<le> highest_out sat" and hoseq: "highest_out sat \<le> seq sat"
      and ltlo: "lowest_tp sat \<le> lowest_out sat"
      by (auto simp: wf_Sat_Past_unfold)
    have a1lt: "a1 \<le> b1" using qual_band_le[OF apl] .
    have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using apl a1lt by (simp add: in_range_def)
    have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))"
      using qual_band_in_range[OF wfobs] a1m by auto
    have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
      unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
    have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using qual_band_in_range[OF Sobs'] ial a1r by auto
    obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
      using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
    have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
      by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
    have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
    have nprev: "\<not> new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using False by simp
    have a1'memP: "in_range a1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
    have b1'memP: "in_range b1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
    have a1'ltP: "lowest_tp sat \<le> a1'"
      using qual_band_in_range[OF Sobs'] a1'memP by (auto simp: in_range_def)
    have b1'seqP: "b1' \<le> seq sat"
      using qual_band_in_range[OF Sobs'] b1'memP by (auto simp: in_range_def)
    have ovcP: "overlapping (Ranges.Range a1' b1') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a1' b1'"
      using a1'ltP b1'seqP qual_band_le[OF apl']
      by (simp add: overlapping_def Let_def is_empty_def max.absorb1 max.absorb2 min.absorb1 min.absorb2
                    Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have na: "lowest_out sat \<le> a1'"
      using nprev by (simp add: new_output_def apl' ovcP)
    have a1'lo_eq: "a1' = lowest_out sat" using a1lo na by simp
    have e1: "max (min a1' (lowest_out sat)) (lowest_tp sat) = lowest_out sat"
      using a1'lo_eq ltlo by (simp add: max.absorb1)
    have e2: "min (max b2' (highest_out sat)) (seq sat) = highest_out sat"
      using nb hoseq by (simp add: max.absorb2 min.absorb1)
    show ?thesis unfolding apl' aph' using e1 e2
      by (cases sat) (simp add: update_sat_def Let_def)
  qed
  ultimately have "sat_endpoints_ok I obs' sat" by simp
  thus ?thesis using False by simp
qed

lemma split_active_time_wf:
  assumes wfobs: "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s
                      \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and keptwf: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
      and updwf:  "\<forall>s\<in>set upd.  wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))).
         wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set sats0 \<union> set kept \<union> set upd"
    using split_active_set by blast
  thus "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set sats0"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (if new_output s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                          \<or> new_output s0 (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                      then fst (update_sat Temporal.Past s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                                                          (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0))))
                      else s0)" by auto
    have sw: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok I obs s0"
     and sl: "\<forall>k\<in>{lowest_tp s0 + 1 .. lowest_out s0}. (proj v, k) \<in> ooov\<alpha>"
     and sm: "(proj v, seq s0 + 1) \<notin> ooov\<alpha>" using sats0wf s0in by auto
    show "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
      unfolding seq by (rule update_sat_time_step_wf[OF wfobs sw se sl sm obs' notlit tslo tshi])
  next
    assume "s \<in> set kept" thus ?thesis using keptwf by blast
  next
    assume "s \<in> set upd" thus ?thesis using updwf by blast
  qed
qed

lemma split_active_time_eok:
  assumes wfobs: "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s
                      \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and kepteok: "\<forall>s\<in>set kept. sat_endpoints_ok I obs' s"
      and updeok:  "\<forall>s\<in>set upd.  sat_endpoints_ok I obs' s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))).
         sat_endpoints_ok I obs' s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set sats0 \<union> set kept \<union> set upd"
    using split_active_set by auto
  thus "sat_endpoints_ok I obs' s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set sats0"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (if new_output s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                          \<or> new_output s0 (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                      then fst (update_sat Temporal.Past s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                                                          (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0))))
                      else s0)" by auto
    have sw: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok I obs s0"
     and sl: "\<forall>k\<in>{lowest_tp s0 + 1 .. lowest_out s0}. (proj v, k) \<in> ooov\<alpha>"
     and sm: "(proj v, seq s0 + 1) \<notin> ooov\<alpha>" using sats0wf s0in by auto
    show "sat_endpoints_ok I obs' s"
      unfolding seq by (rule update_sat_time_step_eok[OF wfobs sw se sl sm obs' notlit tslo tshi])
  next
    assume "s \<in> set kept" thus ?thesis using kepteok by blast
  next
    assume "s \<in> set upd" thus ?thesis using updeok by blast
  qed
qed

lemma update_time_parked'_ready:
  assumes wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
  shows "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
proof
  fix s assume sin: "s \<in> set (parked sats)"
  have b: "(v, beta_tp s) \<in> ooov\<beta>" using wf sin by (simp add: wf_Sats_def)
  have run: "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_def)
  have tpS: "beta_tp s \<le> sequence s" and mx: "(proj v, sequence s + 1) \<notin> ooov\<alpha>"
    using pmax sin by (simp_all add: parked_seq_maximal_def)
  have run': "\<forall>k. beta_tp s < k \<and> k \<le> sequence s \<longrightarrow> (proj v, k) \<in> ooov\<alpha>" using run by auto
  have lower: "sequence s \<le> up (get_pseq Temporal.Past (beta_tp s) pseq')"
    by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv' dist' run'])
  have upper: "up (get_pseq Temporal.Past (beta_tp s) pseq') \<le> sequence s"
  proof (rule ccontr)
    assume "\<not> up (get_pseq Temporal.Past (beta_tp s) pseq') \<le> sequence s"
    hence ge: "sequence s + 1 \<le> up (get_pseq Temporal.Past (beta_tp s) pseq')" by simp
    have "beta_tp s < sequence s + 1" using tpS by simp
    from get_pseq_run_alpha[where proj=proj and v=v, OF inv' this ge] have "(proj v, sequence s + 1) \<in> ooov\<alpha>" .
    thus False using mx by simp
  qed
  show "(v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    using b lower upper by simp
qed

lemma update_time_sats_parked_wf:
  assumes wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_def)
  have pC8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_def)
  have C3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
    by (rule sorted_parked_still[OF pC3])
  have ready: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)"
  proof
    fix s assume sin: "s \<in> set (parked sats)"
    have "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_def)
    moreover have "beta_tp s \<le> sequence s" using pmax sin by (simp add: parked_seq_maximal_def)
    ultimately show "beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)" by blast
  qed
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>"
    by (rule split_passive_old_run) (simp_all add: ready)
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>) (simp_all add: pC8)
  show ?thesis using C3 C7 C8 by blast
qed

lemma update_time_sats_kept_wf:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and amax:  "active_seq_maximal proj ooov\<alpha> v sats"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) Temporal.Past
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). sat_endpoints_ok I obs' s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_def)
  have aC4: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_def)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_def)
  have aSM: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s
                  \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> (proj v, seq s + 1) \<notin> ooov\<alpha>"
    using aC1 aC6 aC9 aSM by blast
  have keptupd_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_active_time_wf[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    using keptupd_wf by blast
  have keptupd_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). sat_endpoints_ok I obs' s"
    by (rule split_active_time_eok[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). sat_endpoints_ok I obs' s"
    using keptupd_eok by blast
  have keq: "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)
             = filter (\<lambda>e. \<not> (new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                              \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) (active sats)"
    by (rule split_active_kept_sublist)
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
    unfolding keq by (rule sorted_wrt_filter_keep[OF aC2])
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (active sats)"
    by (rule out_gap_sorted[OF aC1 aC2 aC4 wfobs])
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)
              (filter (\<lambda>e. \<not> (new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                              \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) (active sats))"
    by (rule sorted_wrt_filter_keep[OF ga])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) Temporal.Past"
    unfolding keq by (rule out_gap_imp_no_overlap[OF kept_wf[unfolded keq] gf])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

lemma update_time_sats_updates_wf:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and amax:  "active_seq_maximal proj ooov\<alpha> v sats"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))
               @ fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))).
           wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs' s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_def)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_def)
  have aSM: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s
                  \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> (proj v, seq s + 1) \<notin> ooov\<alpha>"
    using aC1 aC6 aC9 aSM by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    using split_active_time_wf[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). sat_endpoints_ok I obs' s"
    using split_active_time_eok[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ready': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    by (rule update_time_parked'_ready[OF wf inv' dist' pmax])
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_passive_new_wf[where proj=proj and v=v, OF Sobs' inv' dist' ready']) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). sat_endpoints_ok I obs' s"
    by (rule split_passive_new_eok) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

lemma update_time_union_cover:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seq: "(v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    and ir: "tp_qualifies I obs' j q"
  let ?kept = "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
  have actj: "active_beta proj ooov\<alpha> ooov\<beta> I obs' v j" using seq ir by (auto simp: active_beta_def)
  have wfobs': "wf_obs_seq obs'"
    unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have bj: "(v, j) \<in> ooov\<beta>" using seq by (auto simp: SEQ_def)
  have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
  from wf[unfolded wf_Sats_def] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j' i''
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i''")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv] True by simp
    then obtain s where s: "s \<in> set (active sats)" and js: "j \<in> {lowest_tp s..highest_tp s}" by blast
    let ?img = "(\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e)"
    have imgin: "?img s \<in> set ?kept \<union> set ?updated"
      using s split_active_set[of "active sats" "[]" "[]" "[]" obs' I] by auto
    have imgreg: "lowest_tp (?img s) = lowest_tp s \<and> highest_tp (?img s) = highest_tp s"
      by (auto simp: update_sat_geom)
    show ?thesis
    proof (rule bexI[where x="?img s"])
      show "lowest_tp (?img s) \<le> j \<and> j \<le> highest_tp (?img s)" using imgreg js by simp
      show "?img s \<in> set ?kept \<union> set ?unparked \<union> set ?updated" using imgin by blast
    qed
  next
    case False
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
      using update_time_parked'_ready[OF wf inv' dist' pmax] s0 by blast
    have seqr: "sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')" using rdy by simp
    have actj': "active_beta proj ooov\<alpha> ooov\<beta> I obs' v (beta_tp s0)" using actj bt by simp
    from active_beta_imp_fires[where proj=proj and v=v, OF inv' dist' seqr actj' wfobs'] obtain sat_val ov
      where fires: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov)" by blast
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers[OF s0 fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape[OF fires] bt by simp
    show ?thesis using covin satreg by auto
  qed
qed

lemma wf_Sats_update_sats_time:
  assumes wf:     "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "active_seq_maximal proj ooov\<alpha> v sats"
      and pseqmax: "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':   "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist':  "distinct pseq'"
  shows "wf_Sats Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Past sats obs' I))"
proof -
  let ?kept = "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)"
  let ?new_active = "fst (apply_updates_list Temporal.Past ?kept (?unparked @ ?updated) [])"
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have result_eq: "fst (update_sats_time Temporal.Past sats obs' I) = Sats ?new_active ?stillparked"
    by (simp add: update_sats_time_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have p3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?stillparked"
    and p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_time_sats_parked_wf[OF wf pseqmax] by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Past"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok I obs' s"
    using update_time_sats_kept_wf[OF wfobs wf obs' notlit tslo tshi seqmax] by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs' s"
    using update_time_sats_updates_wf[OF wfobs wf obs' notlit tslo tshi seqmax pseqmax inv' dist'] by blast
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    using wf by (simp add: wf_Sats_def)
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set (active sats). lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of "active sats" "[]" "[]" "[]" obs' I] by auto
    show "\<exists>a\<in>set (active sats). lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
      using a seqe by (auto simp: update_sat_geom split: if_splits)
  qed
  have unp_pts: "\<forall>s\<in>set ?unparked. lowest_tp s = highest_tp s"
    by (rule split_passive_new_points) simp
  have wf_lh: "\<forall>s\<in>set ?kept \<union> set ?updated \<union> set ?unparked. lowest_tp s \<le> highest_tp s"
    using kc1 uwf by (auto simp: wf_Sat_Past_unfold)
  have nopart: "\<forall>a\<in>set ?kept \<union> set (?unparked @ ?updated). \<forall>b\<in>set ?kept \<union> set (?unparked @ ?updated).
       highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
     \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
     \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    by (rule nopart_from_pieces[OF ku_reg src_sorted unp_pts wf_lh])
  have ucov: "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_time_union_cover[OF wfobs wf obs' notlit tslo tshi pseqmax inv' dist'] by blast
  have coverH: "\<And>Css'. cl_inv proj I obs' ooov\<alpha> ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated) \<Longrightarrow>
       (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
           \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  proof -
    fix Css' assume clinv: "cl_inv proj I obs' ooov\<alpha> ooov\<beta> v Css'"
      and un: "\<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated)"
    have setU: "\<Union> (set Css') = set ?kept \<union> set ?unparked \<union> set ?updated" using un by auto
    have ucov': "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> tp_qualifies I obs' j q
                \<longrightarrow> (\<exists>e\<in>\<Union> (set Css'). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      using ucov setU by simp
    show "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
           \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      by (rule cover_per_cluster_from_union[OF clinv ucov'])
  qed
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Past"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok I obs' s"
    using fold_preserves_active_wf[where ooov\<alpha> = ooov\<alpha>, OF Sobs' kc1 kc2 kc4 kc6 uwf nopart coverH] by blast+
  from wf[unfolded wf_Sats_def] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have C5: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j i'
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume seqij: "(v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    show "if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j i'
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j i'")
      case True
      then obtain i' where i': "(v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "tp_qualifies I obs' j i'" by blast
      from ucov i' obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
        and ej: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
      have eku: "e \<in> set ?kept \<union> set (?unparked @ ?updated)" using e by auto
      have jset: "j \<in> {lowest_tp e .. highest_tp e}" using ej by simp
      from apply_updates_list_covers[OF eku jset]
      obtain e' where "e' \<in> set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) ?kept (?unparked @ ?updated))"
        and "j \<in> {lowest_tp e' .. highest_tp e'}" by blast
      hence "\<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}" using nae by auto
      thus ?thesis using True by simp
    next
      case False
      have bj: "(v, j) \<in> ooov\<beta>" using seqij by (auto simp: SEQ_def)
      have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
      have noi: "\<not> (\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i')"
      proof
        assume "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'"
        then obtain i' where si: "(v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and iri: "tp_qualifies I obs j i'" by blast
        have "tp_qualifies I obs' j i'" using iri unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
        with si False show False by blast
      qed
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
        using update_time_parked'_ready[OF wf inv' dist' pseqmax] s0 by blast
      have bj0: "(v, beta_tp s0) \<in> ooov\<beta>" and seqr: "sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')" using rdy by simp_all
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov)" by blast
        have "active_beta proj ooov\<alpha> ooov\<beta> I obs' v (beta_tp s0)"
          by (rule fires_imp_active[where proj = proj and v = v, OF inv' bj0 seqr csInr])
        hence "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j i'" using bt by (auto simp: active_beta_def)
        thus False using False by simp
      qed
      have isl: "isl (fst (compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)]))"
      proof (rule ccontr)
        assume "\<not> isl (fst (compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)]))"
        then obtain b where "fst (compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)]) = Inr b"
          by (cases "fst (compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)])") auto
        hence "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr b, snd (compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)]))"
          by (metis prod.collapse)
        thus False using notfire by blast
      qed
      have "j \<in> set (map beta_tp ?stillparked)"
        unfolding split_passive_old_beta using s0 isl bt by auto
      hence "\<exists>s\<in>set ?stillparked. beta_tp s = j" by auto
      thus ?thesis by (simp only: if_not_P[OF False])
    qed
  qed
  have act_live: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats_def)
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of "active sats" "[]" "[]" "[]" obs' I] by auto
    have alt: "lowest_tp a \<le> lowest_out a" using a wf by (auto simp: wf_Sats_def wf_Sat_def wf_Sat_pre_def)
    have "lowest_tp s = lowest_tp a \<and> lowest_out s \<le> lowest_out a"
      using seqe alt by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using a act_live by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs' j q}"
      using wfs by (simp add: wf_Sat_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_def wf_Sat_pre_def)
    hence "lowest_out s \<in> {lowest_out s..highest_out s}" by simp
    with reach obtain j where seqj: "(v, lowest_out s, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and jb: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
    from jb pt have "j = lowest_tp s" by simp
    with seqj have "(v, lowest_out s, lowest_tp s) \<in> SEQ proj ooov\<alpha> ooov\<beta>" by simp
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" by (auto simp: SEQ_def)
  qed
  have kept_live: "\<forall>s\<in>set ?kept. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using ku_live by auto
  have upd_live: "\<forall>x\<in>set (?unparked @ ?updated). \<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> ooov\<alpha>"
    using ku_live unp_live by auto
  have a9: "\<forall>s\<in>set ?new_active. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using apply_updates_list_run_covered[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha>, OF kept_live upd_live] by simp
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_def Sats.sel)
       (intro conjI; (rule a1 | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9))
qed


lemma wf_sincei_insert_time:
  assumes wf:     "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
  shows "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' attrs back_index
           (fst (insert_time Temporal.Past tp obs' I back_index sats_seqs))"
proof -
  let ?ss' = "fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)"
  have wfbi: "wf_back_index proj ooov\<alpha> ooov\<beta> back_index" by (rule wf_sincei_imp_wf_back_index[OF wf])
  have dom: "sats_dom_ok back_index sats_seqs" by (rule wf_sincei_imp_sats_dom_ok[OF wf])
  from wf[unfolded wf_sincei_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and S8: "length (attrs 1) \<le> length (attrs 2)" and S9: "distinct (attrs 1) \<and> distinct (attrs 2)" by auto+
  from wf[unfolded wf_sincei_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index" by blast
  from wfbi[unfolded wf_back_index_def] have BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and BI2: "fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta> = fst ` set back_index"
    and BI3: "fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}"
    and BI4: "distinct (back_index_all_\<alpha> back_index)" by blast+
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index"
    proof (cases "sats_seqs \<alpha>_key")
      case None
      hence nbi: "\<alpha>_key \<notin> fst ` set back_index" using dom by (auto simp: sats_dom_ok_def)
      hence "?ss' \<alpha>_key = None" by (simp add: insert_time_dom)
      thus ?thesis using nbi by simp
    next
      case (Some a)
      obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using Some by (cases a) auto
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using sq dom unfolding sats_dom_ok_def by (metis option.distinct(1))
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def by (rule insert_time_lookup[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key, OF sq m\<alpha>])
      have vkey: "distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have innerc: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have iv: "inn \<beta>_key = Some (fst (case inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))"
          unfolding inn_def using True by (simp add: map_of_zip_map)
        obtain bs where vbs: "(\<alpha>_key, bs) \<in> set back_index" and wbs: "\<beta>_key \<in> set bs"
        proof (cases "find (\<lambda>(val, _). val = \<alpha>_key) back_index")
          case None thus thesis using True by (simp add: back_index_all_\<beta>_def)
        next
          case (Some ww)
          obtain a' bs' where ww: "ww = (a', bs')" by (cases ww)
          have "(a', bs') \<in> set back_index" using Some ww by (metis find_Some_iff nth_mem)
          moreover have "a' = \<alpha>_key" using Some ww by (auto simp: case_prod_beta dest: find_Some_iff[THEN iffD1])
          moreover have "\<beta>_key \<in> set bs'" using True Some ww by (simp add: back_index_all_\<beta>_def)
          ultimately show thesis using that by blast
        qed
        have p\<beta>: "\<alpha>_key = proj \<beta>_key" using BI1 vbs wbs by fastforce
        have inset: "(proj \<beta>_key, bs) \<in> set back_index" using vbs by (simp add: p\<beta>[symmetric])
        have \<beta>in: "\<beta>_key \<in> fst ` ooov\<beta>" by (rule back_index_beta_verdicts[OF BI4 BI3 inset wbs])
        have wfnew: "wf_Sats Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key
                (fst (case inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))"
        proof (cases "inner \<beta>_key")
          case None
          hence False using vkey \<beta>in p\<beta> by (auto split: option.splits)
          thus ?thesis by simp
        next
          case (Some sats)
          have wfs: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats" using vkey Some \<beta>in p\<beta> by (auto split: option.splits)
          have sm: "active_seq_maximal proj ooov\<alpha> \<beta>_key sats" by (rule seqmax[rule_format, OF sq Some])
          have pm: "parked_seq_maximal proj ooov\<alpha> \<beta>_key sats" by (rule pseqmax[rule_format, OF sq Some])
          have iv: "set pseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha>}" using vkey p\<beta> by auto
          have dv: "distinct pseq" using vkey by simp
          show ?thesis using Some wf_Sats_update_sats_time[OF wfs obs' Sobs notlit tslo tshi sm pm iv dv] by simp
        qed
        show ?thesis unfolding iv using \<beta>in p\<beta> wfnew by simp
      next
        case False
        have iv: "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        have "\<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key"
          using False BI3 by (metis (mono_tags, lifting) mem_Collect_eq)
        thus ?thesis unfolding iv by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})"
        using vkey innerc m\<alpha> by blast
      thus ?thesis unfolding look by simp
    qed
  qed
  show ?thesis
    by (rule wf_sinceiI[OF S1 S2 S3 Sobs' S5 S6 S7 S8 S9 BI1 BI2 BI3 BI4 PK'])
qed


lemma update_time_out:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':  "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and amax:  "active_seq_maximal proj ooov\<alpha> v sats"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "set (snd (update_sats_time Temporal.Past sats obs' I))
       = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
         - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
proof -
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have wf': "wf_Sats Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Past sats obs' I))"
    by (rule wf_Sats_update_sats_time[OF wf obs' wfobs notlit tslo tshi amax pmax inv' dist'])
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Past sats obs' I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_sats_time Temporal.Past sats obs' I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have newR: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s}) = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}"
    using active_out_imp_seq[OF wf'] seq_imp_active_out[OF wf'] nact_eq by fastforce
  have oldR: "(\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    using active_out_imp_seq[OF wf] seq_imp_active_out[OF wf] by fastforce
  \<comment> \<open>claimA: new reach is covered by the old reach plus the emitted output\<close>
  have kc: "\<forall>a\<in>set kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v a"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Past"
   and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok I obs' a"
    using update_time_sats_kept_wf[OF wfobs wf obs' notlit tslo tshi amax] sa by auto
  have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs' x"
    using update_time_sats_updates_wf[OF wfobs wf obs' notlit tslo tshi amax pmax inv' dist'] sp sa by simp
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset[OF Sobs' kc kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set (active sats)" using split_active_old_subset[of "active sats" "[]" "[]" "[]" obs' I] sa by simp
  have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen) simp
    thus ?thesis using sp by simp
  qed
  have act_bounds: "\<forall>s\<in>set (active sats). lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
  proof
    fix s assume "s \<in> set (active sats)"
    hence "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_def)
    thus "lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s" by (auto simp: wf_Sat_Past_unfold)
  qed
  have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set out'"
  proof -
    have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set ([]::Sat list). {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})
          \<union> set (snd (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)))"
      by (rule split_active_upd_reach[OF act_bounds])
    thus ?thesis using sa by simp
  qed
  have claimA: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set (out @ out' @ out'')"
    using aul_sub kept_sub unp_out upd_sub by (auto simp: set_append) fastforce
  show ?thesis
  proof (rule equalityI)
    show "set (snd (update_sats_time Temporal.Past sats obs' I))
        \<subseteq> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
          - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    proof
      fix m assume m: "m \<in> set (snd (update_sats_time Temporal.Past sats obs' I))"
      have mnn: "m \<in> (\<Union>s\<in>set (active (fst (update_sats_time Temporal.Past sats obs' I))). {lowest_out s..highest_out s})"
        using m update_sats_time_out_sound[of sats obs' I] by blast
      have "m \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})" using mnn by (simp only: nact_eq)
      hence mnew: "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}" using newR by simp
      have "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof
        assume "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        with m have "m \<in> set (snd (update_sats_time Temporal.Past sats obs' I)) \<inter> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})" by simp
        with update_sats_time_out_disj[of sats obs' I] show False by simp
      qed
      hence "m \<notin> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}" using oldR by simp
      thus "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
              - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}" using mnew by simp
    qed
  next
    show "{m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
          - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}
        \<subseteq> set (snd (update_sats_time Temporal.Past sats obs' I))"
    proof
      fix m assume "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
                      - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
      hence mnew: "m \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
        and mold: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})" using newR oldR by auto
      have "m \<in> set (out @ out' @ out'')" using mnew claimA mold by blast
      moreover have "m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))" using mold by fastforce
      ultimately show "m \<in> set (snd (update_sats_time Temporal.Past sats obs' I))" using snd_eq by auto
    qed
  qed
qed

lemma insert_time_out:
  assumes wf: "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and obs': "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is) (snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)))
       = (\<lambda>(w, m). output.Val m w) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
proof -
  have wfbi: "wf_back_index proj ooov\<alpha> ooov\<beta> back_index" by (rule wf_sincei_imp_wf_back_index[OF wf])
  have dom: "sats_dom_ok back_index sats_seqs" by (rule wf_sincei_imp_sats_dom_ok[OF wf])
  have Sobs: "wf_obs_seq obs" using wf by (simp add: wf_sincei_def)
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using wf by (simp add: wf_sincei_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  from wf[unfolded wf_sincei_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index" by blast
  from wfbi[unfolded wf_back_index_def] have BI2: "fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta> = fst ` set back_index"
    and BI3: "fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}"
    and BI4: "distinct (back_index_all_\<alpha> back_index)" by blast+
  have since_seq: "\<And>w m obs0. ((w, m) \<in> SINCE I obs0 attrs ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs0 j m)"
    by (auto simp: SINCE_def SEQ_def pj)
  define D where "D = (\<lambda>w. {m. \<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
                          - {m. \<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m})"
  have Dchar: "\<And>w m. (m \<in> D w) = ((w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding D_def using since_seq by auto
  have covb: "\<And>w m. (w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w m assume "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    hence "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using since_seq by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_def image_iff)
  qed
  have RHS_eq: "(\<lambda>(w, m). output.Val m w) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. output.Val m w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<lambda>(w, m). output.Val m w) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    then obtain w m where xwm: "x = output.Val m w" and d: "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" by auto
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "m \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. output.Val m w) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. output.Val m w) ` (D w))"
    then obtain w m where mD: "m \<in> D w" and xwm: "x = output.Val m w" by blast
    hence "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" by (simp add: Dchar)
    thus "x \<in> (\<lambda>(w, m). output.Val m w) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)" using xwm by (auto intro: image_eqI)
  qed
  have outp_eq: "snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)
      = concat (map (\<lambda>\<alpha>k. case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow>
                  zip (back_index_all_\<beta> \<alpha>k back_index)
                      (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                           (back_index_all_\<beta> \<alpha>k back_index)))
            (back_index_all_\<alpha> back_index))"
  proof -
    have nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> \<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)"
    proof -
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      hence "\<alpha>k \<in> fst ` set back_index" by (simp add: set_back_index_all_\<alpha>)
      hence "sats_seqs \<alpha>k \<noteq> None" using dom by (simp add: sats_dom_ok_def)
      thus "\<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)" by auto
    qed
    show ?thesis
      unfolding insert_time_def Let_def prod.sel map_map
      apply (rule arg_cong[where f=concat])
      apply (rule map_cong[OF refl])
      apply (frule nn, elim exE)
      apply (simp add: comp_def map_map)
      done
  qed
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats \<Longrightarrow>
        set (snd (update_sats_time Temporal.Past sats obs' I)) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have vkey: "distinct pseq \<and> (case inner \<beta>k of
        Some sats \<Rightarrow> \<beta>k \<in> fst ` ooov\<beta> \<and> \<alpha>k = proj \<beta>k \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>k sats
      | None \<Rightarrow> \<beta>k \<notin> fst ` ooov\<beta> \<or> proj \<beta>k \<noteq> \<alpha>k) \<and> \<alpha>k \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>k, i) \<in> ooov\<alpha>})"
      using PKin[rule_format, of \<alpha>k \<beta>k] sq by simp
    have wfs: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>k sats" using vkey bs by (auto split: option.splits)
    have p\<beta>: "\<alpha>k = proj \<beta>k" using vkey bs by (auto split: option.splits)
    have iv: "set pseq = {k. (proj \<beta>k, k) \<in> ooov\<alpha>}" using vkey p\<beta> by auto
    have sm: "active_seq_maximal proj ooov\<alpha> \<beta>k sats" by (rule seqmax[rule_format, OF sq bs])
    have pm: "parked_seq_maximal proj ooov\<alpha> \<beta>k sats" by (rule pseqmax[rule_format, OF sq bs])
    show "set (snd (update_sats_time Temporal.Past sats obs' I)) = D \<beta>k"
      unfolding D_def by (rule update_time_out[OF Sobs wfs obs' notlit tslo tshi sm pm iv vkey[THEN conjunct1]])
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is) (snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is) (snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: set_concat image_image)
    also have "... = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is) (zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)))"
          by (rule set_maps_zip_map[where g=\<open>\<lambda>w m. output.Val m w\<close> and h=\<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)\<close>])
        thus ?thesis unfolding Some ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. output.Val m w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)" and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {})" by blast
    then obtain inner pseq where sq: "sats_seqs \<alpha>k = Some (inner, pseq)" by (cases "sats_seqs \<alpha>k") auto
    show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. output.Val m w) ` (D w))"
    proof (cases "inner \<beta>k")
      case None thus ?thesis using xin sq by simp
    next
      case (Some sats)
      have "\<beta>k \<in> fst ` ooov\<beta>" using PKin[rule_format, of \<alpha>k \<beta>k] sq Some by (auto split: option.splits)
      moreover have "x \<in> (\<lambda>m. output.Val m \<beta>k) ` (D \<beta>k)" using xin sq Some perw[OF sq Some] by simp
      ultimately show ?thesis by auto
    qed
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. output.Val m w) ` (D w))"
    then obtain w where w: "w \<in> fst ` ooov\<beta>" and xw: "x \<in> (\<lambda>m. output.Val m w) ` (D w)" by blast
    have wbk: "w \<in> set (back_index_all_\<beta> (proj w) back_index)" using w BI3 by auto
    have akbi: "proj w \<in> set (back_index_all_\<alpha> back_index)"
    proof -
      have "proj w \<in> proj ` fst ` ooov\<beta>" using w by blast
      hence "proj w \<in> fst ` set back_index" by (simp add: BI2[symmetric])
      thus ?thesis by (simp add: set_back_index_all_\<alpha>)
    qed
    have pwin: "proj w \<in> fst ` set back_index" using akbi by (simp add: set_back_index_all_\<alpha>)
    have "sats_seqs (proj w) \<noteq> None" using pwin dom by (simp add: sats_dom_ok_def)
    then obtain inner pseq where sq: "sats_seqs (proj w) = Some (inner, pseq)" by auto
    obtain sats where bs: "inner w = Some sats" using PKin[rule_format, of "proj w" w] sq w by (cases "inner w") (auto split: option.splits)
    have xup: "x \<in> (\<lambda>m. output.Val m w) ` set (snd (update_sats_time Temporal.Past sats obs' I))" using xw perw[OF sq bs] by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m w) ` set (snd (case inner w of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding lhs_eq lhsD by (rule RHS_eq[symmetric])
qed

lemma since_op_step_TS:
  assumes wf:     "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
      and st:     "step (since_op f proj I obs attrs back_index sats_seqs) (input.TS tp ts) = (out, M)"
  shows "\<exists>back_index' sats_seqs'. M = since_op f proj I (insert_into_obsseq tp ts obs) attrs back_index' sats_seqs' \<and>
     wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I (insert_into_obsseq tp ts obs) attrs back_index' sats_seqs' \<and> 
set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (SINCE I (insert_into_obsseq tp ts obs) attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
proof -
  define obs' where "obs' = insert_into_obsseq tp ts obs"
  obtain ss' outp where it: "insert_time Temporal.Past tp obs' I back_index sats_seqs = (ss', outp)"
    by (cases "insert_time Temporal.Past tp obs' I back_index sats_seqs") auto
  have stu: "step (since_op f proj I obs attrs back_index sats_seqs) (input.TS tp ts)
             = (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp,
                since_op f proj I obs' attrs back_index ss')"
    using it by (simp add: Let_def case_prod_beta obs'_def)
  have outeq: "out = List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp"
    and Meq: "M = since_op f proj I obs' attrs back_index ss'"
    using st stu by auto
  have wf': "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' attrs back_index ss'"
  proof -
    have e: "ss' = fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)" using it by simp
    show ?thesis unfolding e by (rule wf_sincei_insert_time[OF wf obs'_def notlit tslo tshi seqmax pseqmax])
  qed
  have outeq': "set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have op: "outp = snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)" using it by simp
    have base: "(\<lambda>(w, m). output.Val m w) ` {(w, m). \<exists>is. (w, is) \<in> set outp \<and> m \<in> set is}
              = (\<lambda>(w, m). output.Val m w) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      using insert_time_out[OF wf obs'_def notlit tslo tshi seqmax pseqmax]
      unfolding op[symmetric] maps_Val_set[of "\<lambda>x. x"] .
    hence PD: "{(w, m). \<exists>is. (w, is) \<in> set outp \<and> m \<in> set is}
             = SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      by (simp add: Val_image_eq_iff)
    show ?thesis unfolding outeq maps_Val_set PD ..
  qed
  show ?thesis using Meq wf' outeq' by (auto simp: obs'_def)
qed


lemma since_op_step_Adv:
  assumes wf:    "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i"
      and st:    "step (since_op f proj I obs attrs back_index sats_seqs) (input.Adv k i) = (out, M)"
  shows "\<exists>f'. M = since_op f' proj I obs attrs back_index sats_seqs \<and>
     wf_sincei (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> f' proj I obs attrs back_index sats_seqs \<and>
    f' = f(k:=i) \<and> out = (if min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) > min wm_\<alpha> wm_\<beta> then [output.Adv (min  (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] else [])"
proof -
  from wf[unfolded wf_sincei_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>" by blast+
  have stu: "step (since_op f proj I obs attrs back_index sats_seqs) (input.Adv k i)
           = (if min (f 1) (f 2) < min ((f(k := i)) 1) ((f(k := i)) 2)
              then [output.Adv (min ((f(k := i)) 1) ((f(k := i)) 2))] else [],
              since_op (f(k := i)) proj I obs attrs back_index sats_seqs)"
    by (simp add: Let_def)
  have outeq: "out = (if min (f 1) (f 2) < min ((f(k := i)) 1) ((f(k := i)) 2)
              then [output.Adv (min ((f(k := i)) 1) ((f(k := i)) 2))] else [])"
    and Meq: "M = since_op (f(k := i)) proj I obs attrs back_index sats_seqs"
    using st stu by auto
  have feq: "min ((f(k := i)) 1) ((f(k := i)) 2) = min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)"
    using S1 S2 by simp
  have feq1: "(f(k := i)) 1 = (if k = 1 then i else wm_\<alpha>)" using S1 by simp
  have feq2: "(f(k := i)) 2 = (if k = 2 then i else wm_\<beta>)" using S2 by simp
  have wf'': "wf_sincei (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs back_index sats_seqs"
    unfolding wf_sincei_def
    by (rule conjI[OF feq1 conjI[OF feq2 wf[unfolded wf_sincei_def, THEN conjunct2, THEN conjunct2]]])
  show ?thesis
  proof (intro exI[of _ "f(k := i)"] conjI)
    show "M = since_op (f(k := i)) proj I obs attrs back_index sats_seqs" by (rule Meq)
    show "wf_sincei (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs back_index sats_seqs" by (rule wf'')
    show "f(k := i) = f(k := i)" by (rule refl)
    show "out = (if min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) > min wm_\<alpha> wm_\<beta> then [output.Adv (min  (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] else [])"
      using outeq feq S1 S2 by simp
  qed
qed

(* need to update obs in the left of tbe output   overall obs needs to updated
*)

lemma SINCE_mono:
  assumes "ooov\<alpha> \<subseteq> ooov\<alpha>'" and "ooov\<beta> \<subseteq> ooov\<beta>'"
  shows "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs attrs ooov\<alpha>' ooov\<beta>'"
  using assms by (fastforce simp: SINCE_def)

lemma SINCE_obs_mono:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I (insert_into_obsseq tp ts obs) attrs ooov\<alpha> ooov\<beta>"
proof
  fix x assume "x \<in> SINCE I obs attrs ooov\<alpha> ooov\<beta>"
  then obtain v i j where x: "x = (v, i)" and j: "j \<le> i" "(v, j) \<in> ooov\<beta>"
      "\<forall>k\<in>{j+1..<i+1}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> ooov\<alpha>"
      "tp_qualifies I obs j i"
    by (auto simp: SINCE_def)
  have "tp_qualifies I (insert_into_obsseq tp ts obs) j i"
    using j(4) by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
  thus "x \<in> SINCE I (insert_into_obsseq tp ts obs) attrs ooov\<alpha> ooov\<beta>"
    using x j by (auto simp: SINCE_def)
qed

lemma get_pseq_run_maximal:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
  shows "(proj v, up (get_pseq Temporal.Past tp pseq) + 1) \<notin> ooov\<alpha>"
proof
  assume mem: "(proj v, up (get_pseq Temporal.Past tp pseq) + 1) \<in> ooov\<alpha>"
  have run: "\<forall>k. tp < k \<and> k \<le> up (get_pseq Temporal.Past tp pseq) + 1 \<longrightarrow> (proj v, k) \<in> ooov\<alpha>"
  proof (intro allI impI, elim conjE)
    fix k assume tk: "tp < k" and ks: "k \<le> up (get_pseq Temporal.Past tp pseq) + 1"
    show "(proj v, k) \<in> ooov\<alpha>"
    proof (cases "k \<le> up (get_pseq Temporal.Past tp pseq)")
      case True show ?thesis by (rule get_pseq_run_alpha[where proj=proj and v=v, OF inv tk True])
    next
      case False with ks have "k = up (get_pseq Temporal.Past tp pseq) + 1" by simp
      with mem show ?thesis by simp
    qed
  qed
  have "up (get_pseq Temporal.Past tp pseq) + 1 \<le> up (get_pseq Temporal.Past tp pseq)"
    by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv dist run])
  thus False by simp
qed

lemma merge_sat_seqmax:
  assumes "(proj v, seq a + 1) \<notin> ooov\<alpha>" and "(proj v, seq b + 1) \<notin> ooov\<alpha>"
  shows "(proj v, seq (fst (merge_sat Temporal.Past a b)) + 1) \<notin> ooov\<alpha>"
  using assms by (auto simp: merge_sat_def Let_def max_def)

lemma chain_merge_seqmax:
  assumes "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
      and "\<forall>s\<in>set xs. (proj v, seq s + 1) \<notin> ooov\<alpha>"
  shows "(proj v, seq (fst (chain_merge Temporal.Past sat xs acc)) + 1) \<notin> ooov\<alpha>"
  using assms
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  let ?sat' = "fst (merge_sat Temporal.Past sat x)"
  have xm: "(proj v, seq x + 1) \<notin> ooov\<alpha>" using Cons.prems(2) by simp
  have cov': "(proj v, seq ?sat' + 1) \<notin> ooov\<alpha>" by (rule merge_sat_seqmax[where proj=proj and v=v, OF Cons.prems(1) xm])
  have eq: "fst (chain_merge Temporal.Past sat (x # xs) acc) = fst (chain_merge Temporal.Past ?sat' xs (List.union (snd (merge_sat Temporal.Past sat x)) acc))"
    by (simp add: case_prod_beta)
  have xsm: "\<forall>s\<in>set xs. (proj v, seq s + 1) \<notin> ooov\<alpha>" using Cons.prems(2) by simp
  show ?case unfolding eq by (rule Cons.hyps[OF cov' xsm])
qed

lemma merge_sat_into_active_seqmax:
  assumes sats: "\<forall>s\<in>set sats. (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and sat: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past sat connects sats)). (proj v, seq s + 1) \<notin> ooov\<alpha>"
proof -
  have sub: "\<And>P. set (map snd (takeWhile P (zip connects sats))) \<subseteq> set sats"
    by (auto dest!: set_takeWhileD simp: set_zip)
  have subd: "\<And>P Q. set (map snd (takeWhile P (dropWhile Q (zip connects sats)))) \<subseteq> set sats"
    by (auto dest!: set_takeWhileD set_dropWhileD simp: set_zip)
  have subp: "\<And>P Q. set (map snd (dropWhile P (dropWhile Q (zip connects sats)))) \<subseteq> set sats"
    by (auto dest!: set_dropWhileD simp: set_zip)
  let ?connects' = "map snd (takeWhile fst (dropWhile (\<lambda>p. \<not> fst p) (zip connects sats)))"
  have cm: "(proj v, seq (fst (chain_merge Temporal.Past sat ?connects' [])) + 1) \<notin> ooov\<alpha>"
    by (rule chain_merge_seqmax[where proj=proj and v=v, OF sat]) (use sats subd in blast)
  show ?thesis
  proof (intro ballI)
    fix s assume sin: "s \<in> set (fst (merge_sat_into_active Temporal.Past sat connects sats))"
    from sin[unfolded merge_sat_into_active_def Let_def case_prod_beta fst_conv]
    have "s \<in> set (map snd (takeWhile (\<lambda>p. \<not> fst p) (zip connects sats))) \<or> s = fst (chain_merge Temporal.Past sat ?connects' []) \<or> s \<in> set (map snd (dropWhile fst (dropWhile (\<lambda>p. \<not> fst p) (zip connects sats))))"
      by auto
    then consider "s \<in> set sats" | "s = fst (chain_merge Temporal.Past sat ?connects' [])"
      using sub[of "\<lambda>p. \<not> fst p"] subp[of "fst" "\<lambda>p. \<not> fst p"] by blast
    then show "(proj v, seq s + 1) \<notin> ooov\<alpha>"
    proof cases
      case 1 thus ?thesis using sats by simp
    next
      case 2 thus ?thesis using cm by simp
    qed
  qed
qed

lemma insert_into_active_inner_seqmax:
  assumes sats: "\<forall>s\<in>set sats. (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and sat: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (insert_into_active_inner Temporal.Past sats sat f)). (proj v, seq s + 1) \<notin> ooov\<alpha>"
proof (cases "list_all Not (map (\<lambda>sa. is_connected Temporal.Past sat sa \<or> is_connected Temporal.Past sa sat) sats)")
  case True
  thus ?thesis unfolding insert_into_active_inner_def Let_def using sats sat by auto
next
  case False
  thus ?thesis unfolding insert_into_active_inner_def Let_def
    using merge_sat_into_active_seqmax[where proj=proj and v=v, OF sats sat] by auto
qed

lemma apply_updates_list_seqmax:
  assumes "\<forall>s\<in>set sats. (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and "\<forall>s\<in>set updates. (proj v, seq s + 1) \<notin> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (apply_updates_list Temporal.Past sats updates res)). (proj v, seq s + 1) \<notin> ooov\<alpha>"
  using assms
proof (induct updates arbitrary: sats res)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sats' res' where ii: "insert_into_active_inner Temporal.Past sats x False = (sats', res')" by fastforce
  have sx: "(proj v, seq x + 1) \<notin> ooov\<alpha>" using Cons.prems(2) by simp
  have sats': "\<forall>s\<in>set sats'. (proj v, seq s + 1) \<notin> ooov\<alpha>"
    using insert_into_active_inner_seqmax[where proj=proj and v=v and f=False, OF Cons.prems(1) sx] ii by simp
  have xs: "\<forall>s\<in>set xs. (proj v, seq s + 1) \<notin> ooov\<alpha>" using Cons.prems(2) by simp
  have eq: "fst (apply_updates_list Temporal.Past sats (x # xs) res) = fst (apply_updates_list Temporal.Past sats' xs (res @ res'))"
    using ii by (simp add: case_prod_beta)
  show ?case unfolding eq by (rule Cons.hyps[OF sats' xs])
qed

lemma split_active_time_seqmax:
  assumes "\<forall>s\<in>set sats. (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and "\<forall>s\<in>set old. (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and "\<forall>s\<in>set new. (proj v, seq s + 1) \<notin> ooov\<alpha>"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past sats old new acc obs' I)). (proj v, seq s + 1) \<notin> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past sats old new acc obs' I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)"
  using assms
proof (induct sats arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?prev = "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?curr = "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  have p1: "\<forall>s\<in>set xs. (proj v, seq s + 1) \<notin> ooov\<alpha>" using Cons.prems(1) by simp
  show ?case
  proof (cases "new_output sat ?prev \<or> new_output sat ?curr")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?prev ?curr = (sat', out)" by fastforce
    have ss: "seq sat' = seq sat" using us update_sat_seq[of Temporal.Past sat ?prev ?curr] by simp
    have seq': "(proj v, seq sat' + 1) \<notin> ooov\<alpha>" using ss Cons.prems(1) by simp
    have p3: "\<forall>s\<in>set (sat' # new). (proj v, seq s + 1) \<notin> ooov\<alpha>" using Cons.prems(3) seq' by simp
    have eq: "split_on_opt_time_active Temporal.Past (sat # xs) old new acc obs' I = split_on_opt_time_active Temporal.Past xs old (sat' # new) (List.remdups (out @ acc)) obs' I"
      using True us by (simp add: Let_def case_prod_beta)
    show ?thesis unfolding eq by (rule Cons.hyps[OF p1 Cons.prems(2) p3])
  next
    case False
    have p2: "\<forall>s\<in>set (old @ [sat]). (proj v, seq s + 1) \<notin> ooov\<alpha>" using Cons.prems(1,2) by simp
    have eq: "split_on_opt_time_active Temporal.Past (sat # xs) old new acc obs' I = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs' I"
      using False by (simp add: Let_def)
    show ?thesis unfolding eq by (rule Cons.hyps[OF p1 p2 Cons.prems(3)])
  qed
qed

lemma compute_sat_Inl_seq:
  assumes "compute_sat Temporal.Past i I obs pseq = (Inl seq_val, r)"
  shows "seq_val = Seq i (up (get_pseq Temporal.Past i pseq))"
  using assms by (auto simp: compute_sat_def Let_def split: if_splits)

lemma split_passive_time_seqmax:
  assumes inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "(\<forall>s\<in>set xs. sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')) \<Longrightarrow>
         (\<forall>s\<in>set new. (proj v, seq s + 1) \<notin> ooov\<alpha>) \<Longrightarrow>
         (\<forall>s\<in>set old. beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>) \<Longrightarrow>
         (\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past xs old new acc obs I)). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have seqrs: "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    and restseqr: "\<forall>s'\<in>set xs. sequence s' = up (get_pseq Temporal.Past (beta_tp s') pseq')" by auto
  have tpS: "beta_tp s \<le> sequence s" using seqrs by (simp add: up_get_pseq_Past_ge)
  have gp_eq: "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)] = get_pseq Temporal.Past (beta_tp s) pseq'"
  proof -
    have "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)] = Range (beta_tp s) (sequence s)" by (rule get_pseq_upt[OF tpS])
    also have "... = Range (beta_tp s) (up (get_pseq Temporal.Past (beta_tp s) pseq'))" using seqrs by simp
    also have "... = get_pseq Temporal.Past (beta_tp s) pseq'" by (simp add: get_pseq_def)
    finally show ?thesis .
  qed
  have cs_eq: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = compute_sat Temporal.Past (beta_tp s) I obs pseq'"
    by (simp add: compute_sat_def gp_eq del: upt_Suc)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have cs_pseq: "compute_sat Temporal.Past (beta_tp s) I obs pseq' = (Inr sat_val, out)" using cs cs_eq Inr by simp
    have "seq sat_val = up (get_pseq Temporal.Past (beta_tp s) pseq')" using compute_sat_Inr_shape[OF cs_pseq] by simp
    hence svmax: "(proj v, seq sat_val + 1) \<notin> ooov\<alpha>" using get_pseq_run_maximal[where proj=proj and v=v, OF inv' dist'] by simp
    have new': "\<forall>s\<in>set (sat_val # new). (proj v, seq s + 1) \<notin> ooov\<alpha>" using svmax Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF restseqr new' Cons.prems(3)] cs Inr by (simp add: Let_def)
  next
    case (Inl seq_val)
    have cs_pseq: "compute_sat Temporal.Past (beta_tp s) I obs pseq' = (Inl seq_val, out)" using cs cs_eq Inl by simp
    have sv: "seq_val = Seq (beta_tp s) (up (get_pseq Temporal.Past (beta_tp s) pseq'))" using compute_sat_Inl_seq[OF cs_pseq] by simp
    have svmax: "(proj v, sequence seq_val + 1) \<notin> ooov\<alpha>" using sv get_pseq_run_maximal[where proj=proj and v=v, OF inv' dist'] by simp
    have svtp: "beta_tp seq_val \<le> sequence seq_val" using sv by (simp add: up_get_pseq_Past_ge)
    have old': "\<forall>s\<in>set (old @ [seq_val]). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>" using svmax svtp Cons.prems(3) by auto
    show ?thesis using Cons.IH[OF restseqr Cons.prems(2) old'] cs Inl by (simp add: Let_def)
  qed
qed

lemma update_sats_time_seqmax:
  assumes wf: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and amax: "active_seq_maximal proj ooov\<alpha> v sats"
      and pmax: "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "active_seq_maximal proj ooov\<alpha> v (fst (update_sats_time Temporal.Past sats obs' I))
       \<and> parked_seq_maximal proj ooov\<alpha> v (fst (update_sats_time Temporal.Past sats obs' I))"
proof -
  have aM: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_def)
  have seqr: "\<forall>s\<in>set (parked sats). sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    using update_time_parked'_ready[OF wf inv' dist' pmax] by simp
  have act: "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). (proj v, seq s + 1) \<notin> ooov\<alpha>)
           \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)"
    by (rule split_active_time_seqmax[where proj=proj and v=v, OF aM]) auto
  have pass: "(\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)
            \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
    by (rule split_passive_time_seqmax[where proj=proj and v=v, OF inv' dist' seqr]) auto
  obtain parked' unparked outp where sp: "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I = (parked', unparked, outp)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I") auto
  obtain kept updated outa where sa: "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I = (kept, updated, outa)"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I") auto
  obtain nact outaa where au: "apply_updates_list Temporal.Past kept (unparked @ updated) [] = (nact, outaa)"
    by (cases "apply_updates_list Temporal.Past kept (unparked @ updated) []") auto
  have keptM: "\<forall>s\<in>set kept. (proj v, seq s + 1) \<notin> ooov\<alpha>" using act sa by simp
  have updsM: "\<forall>s\<in>set (unparked @ updated). (proj v, seq s + 1) \<notin> ooov\<alpha>" using act pass sa sp by auto
  have nactM: "\<forall>s\<in>set nact. (proj v, seq s + 1) \<notin> ooov\<alpha>"
    using apply_updates_list_seqmax[where proj=proj and v=v and res="[]", OF keptM updsM] au by simp
  have parkedM: "\<forall>s\<in>set parked'. beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>" using pass sp by simp
  have res: "fst (update_sats_time Temporal.Past sats obs' I) = Sats nact parked'"
    using sp sa au by (simp add: update_sats_time_def Let_def case_prod_beta)
  show ?thesis using nactM parkedM unfolding res by (simp add: active_seq_maximal_def parked_seq_maximal_def)
qed

text \<open>Active analogue of @{thm pseq_fn_seq_ready}: when an active Sat's seq is reach-saturated over the OLD
  \<alpha>-set (its wf_Sat_pre reach @{term \<open>{highest_tp s0 + 1 .. seq s0}\<close>} \<subseteq> ooov\<alpha>), the @{const pseq_fn_sat} remap onto
  the grown pseq' pins its new seq to the full pseq'-reach @{term \<open>up (get_pseq Temporal.Past (highest_tp s0) pseq')\<close>}.\<close>
lemma pseq_fn_sat_ready:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and run:   "\<forall>k\<in>{highest_tp s0 + 1 .. seq s0}. (proj v, k) \<in> ooov\<alpha>"
  shows "seq (pseq_fn_sat Temporal.Past s0 pseq') = up (get_pseq Temporal.Past (highest_tp s0) pseq')"
proof -
  let ?b = "highest_tp s0"
  let ?R = "up (get_pseq Temporal.Past ?b pseq')"
  have run': "\<forall>m. ?b < m \<and> m \<le> seq s0 \<longrightarrow> (proj v, m) \<in> ooov\<alpha>'" using run sub by auto
  have "seq s0 \<le> ?R" using run' by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv' dist'])
  hence "max (seq s0) ?R = ?R" by simp
  thus ?thesis by (simp add: pseq_fn_sat_def Let_def)
qed

text \<open>The @{const pseq_fn_sat}-remapped active Sat is maximal over the grown \<alpha>-set: its new seq is the pseq'-reach
  (@{thm pseq_fn_sat_ready}), one past which is not in ooov\<alpha>' (@{thm get_pseq_run_maximal}).\<close>
lemma pseq_fn_sat_seqmax:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and run:   "\<forall>k\<in>{highest_tp s0 + 1 .. seq s0}. (proj v, k) \<in> ooov\<alpha>"
  shows "(proj v, seq (pseq_fn_sat Temporal.Past s0 pseq') + 1) \<notin> ooov\<alpha>'"
  using pseq_fn_sat_ready[where proj=proj and v=v, OF inv' dist' sub run]
        get_pseq_run_maximal[where proj=proj and v=v, OF inv' dist'] by simp

text \<open>Ready-variant of @{thm update_sats_time_seqmax}: takes the active-maximality (aM) and parked-readiness
  (seqr) facts DIRECTLY (rather than deriving them from a wf_Sats + pmax), so it can be fed the post-pseq_fn
  intermediate @{term \<open>Sats active' parked'\<close>} of @{const update_alpha_sats} (where wf over the grown \<alpha>-set is not
  yet to hand).  Body identical to @{thm update_sats_time_seqmax} from the split onwards.\<close>
lemma update_sats_time_seqmax_ready:
  assumes aM:    "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and seqr:  "\<forall>s\<in>set (parked sats). sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
      and inv':  "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "active_seq_maximal proj ooov\<alpha> v (fst (update_sats_time Temporal.Past sats obs' I))
       \<and> parked_seq_maximal proj ooov\<alpha> v (fst (update_sats_time Temporal.Past sats obs' I))"
proof -
  have act: "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). (proj v, seq s + 1) \<notin> ooov\<alpha>)
           \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)"
    by (rule split_active_time_seqmax[where proj=proj and v=v, OF aM]) auto
  have pass: "(\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)
            \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
    by (rule split_passive_time_seqmax[where proj=proj and v=v, OF inv' dist' seqr]) auto
  obtain parked' unparked outp where sp: "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I = (parked', unparked, outp)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I") auto
  obtain kept updated outa where sa: "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I = (kept, updated, outa)"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I") auto
  obtain nact outaa where au: "apply_updates_list Temporal.Past kept (unparked @ updated) [] = (nact, outaa)"
    by (cases "apply_updates_list Temporal.Past kept (unparked @ updated) []") auto
  have keptM: "\<forall>s\<in>set kept. (proj v, seq s + 1) \<notin> ooov\<alpha>" using act sa by simp
  have updsM: "\<forall>s\<in>set (unparked @ updated). (proj v, seq s + 1) \<notin> ooov\<alpha>" using act pass sa sp by auto
  have nactM: "\<forall>s\<in>set nact. (proj v, seq s + 1) \<notin> ooov\<alpha>"
    using apply_updates_list_seqmax[where proj=proj and v=v and res="[]", OF keptM updsM] au by simp
  have parkedM: "\<forall>s\<in>set parked'. beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>" using pass sp by simp
  have res: "fst (update_sats_time Temporal.Past sats obs' I) = Sats nact parked'"
    using sp sa au by (simp add: update_sats_time_def Let_def case_prod_beta)
  show ?thesis using nactM parkedM unfolding res by (simp add: active_seq_maximal_def parked_seq_maximal_def)
qed

text \<open>\<alpha>-path maximality core: @{const update_alpha_sats} preserves active/parked-seq-maximality from the OLD
  \<alpha>-set onto the GROWN one ooov\<alpha>'.  Active Sats are re-keyed maximal via @{thm pseq_fn_sat_seqmax} (reach from
  wf_Sat_pre); parked Seqs become reach-ready via @{thm update_alpha_parked'_ready} (C7/C8); then the
  @{const update_sats_time} stage preserves maximality via @{thm update_sats_time_seqmax_ready}.\<close>
lemma update_alpha_sats_seqmax:
  assumes wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "active_seq_maximal proj ooov\<alpha>' v (fst (update_alpha_sats Temporal.Past sats pseq' obs' I))
       \<and> parked_seq_maximal proj ooov\<alpha>' v (fst (update_alpha_sats Temporal.Past sats pseq' obs' I))"
proof -
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  have aM': "\<forall>s\<in>set active'. (proj v, seq s + 1) \<notin> ooov\<alpha>'"
    unfolding active'_def
  proof
    fix s assume "s \<in> set (map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats))"
    then obtain s0 where s0: "s0 \<in> set (active sats)" and seqs: "s = pseq_fn_sat Temporal.Past s0 pseq'" by auto
    have wfs0: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0" using wf s0 by (simp add: wf_Sats_def)
    have pre: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0" using wfs0 by (simp add: wf_Sat_def)
    have run: "\<forall>k\<in>{highest_tp s0 + 1..seq s0}. (proj v, k) \<in> ooov\<alpha>" using pre by (simp add: wf_Sat_pre_def)
    show "(proj v, seq s + 1) \<notin> ooov\<alpha>'" using seqs pseq_fn_sat_seqmax[where proj=proj and v=v, OF inv' dist' sub run] by simp
  qed
  have seqr': "\<forall>s\<in>set parked'. sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    unfolding parked'_def using update_alpha_parked'_ready[OF wf inv' dist' sub] by auto
  have res: "fst (update_alpha_sats Temporal.Past sats pseq' obs' I) = fst (update_sats_time Temporal.Past (Sats active' parked') obs' I)"
    unfolding active'_def parked'_def by (simp add: update_alpha_sats_def Let_def)
  show ?thesis unfolding res
  proof (rule update_sats_time_seqmax_ready[where ooov\<alpha>=ooov\<alpha>' and v=v and proj=proj and pseq'=pseq', OF _ _ inv' dist'])
    show "\<forall>s\<in>set (active (Sats active' parked')). (proj v, seq s + 1) \<notin> ooov\<alpha>'" using aM' by simp
    show "\<forall>s\<in>set (parked (Sats active' parked')). sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')" using seqr' by simp
  qed
qed

lemma insert_time_seqmax:
  assumes wf:     "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
  shows "(\<forall>\<alpha>_key inner pseq \<beta>_key sats. (fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)) \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats)
       \<and> (\<forall>\<alpha>_key inner pseq \<beta>_key sats. (fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)) \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats)"
proof -
  let ?ss' = "fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)"
  have dom: "sats_dom_ok back_index sats_seqs" by (rule wf_sincei_imp_sats_dom_ok[OF wf])
  from wf[unfolded wf_sincei_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index" by blast
  have key: "\<And>\<alpha>_key inner pseq \<beta>_key sats. ?ss' \<alpha>_key = Some (inner, pseq) \<Longrightarrow> inner \<beta>_key = Some sats \<Longrightarrow>
               active_seq_maximal proj ooov\<alpha> \<beta>_key sats \<and> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
  proof -
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look': "?ss' \<alpha>_key = Some (inner, pseq)" and inn': "inner \<beta>_key = Some sats"
    have a_some: "sats_seqs \<alpha>_key \<noteq> None"
    proof
      assume "sats_seqs \<alpha>_key = None"
      hence "\<alpha>_key \<notin> fst ` set back_index" using dom by (auto simp: sats_dom_ok_def)
      hence "?ss' \<alpha>_key = None" by (simp add: insert_time_dom)
      thus False using look' by simp
    qed
    then obtain old_inner opseq where sq: "sats_seqs \<alpha>_key = Some (old_inner, opseq)" by auto
    have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using sq dom unfolding sats_dom_ok_def by (metis option.distinct(1))
    define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
            (map (\<lambda>\<beta>. fst (case old_inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                 (back_index_all_\<beta> \<alpha>_key back_index)))"
    have look: "?ss' \<alpha>_key = Some (inn, opseq)"
      unfolding inn_def by (rule insert_time_lookup[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key, OF sq m\<alpha>])
    have inneq: "inner = inn" using look look' by simp
    have vkey: "distinct opseq \<and> (case old_inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set opseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})"
      using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
    have b_in: "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)"
    proof -
      have "inn \<beta>_key = Some sats" using inn' inneq by simp
      thus ?thesis unfolding inn_def by (metis map_of_SomeD set_zip_leftD)
    qed
    have inn_b: "inn \<beta>_key = Some (fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))"
      unfolding inn_def using b_in by (simp add: map_of_zip_map)
    have sats_eq: "sats = fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)"
      using inn' inneq inn_b by simp
    show "active_seq_maximal proj ooov\<alpha> \<beta>_key sats \<and> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
    proof (cases "old_inner \<beta>_key")
      case None thus ?thesis using sats_eq by (simp add: active_seq_maximal_def parked_seq_maximal_def)
    next
      case (Some os)
      have p\<beta>: "\<alpha>_key = proj \<beta>_key" using vkey Some by (auto split: option.splits)
      have wfos: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key os" using vkey Some by (auto split: option.splits)
      have amos: "active_seq_maximal proj ooov\<alpha> \<beta>_key os" by (rule seqmax[rule_format, OF sq Some])
      have pmos: "parked_seq_maximal proj ooov\<alpha> \<beta>_key os" by (rule pseqmax[rule_format, OF sq Some])
      have ivos: "set opseq = {j. (proj \<beta>_key, j) \<in> ooov\<alpha>}" using vkey p\<beta> by auto
      have dvos: "distinct opseq" using vkey by simp
      have se: "sats = fst (update_sats_time Temporal.Past os obs' I)" using sats_eq Some by simp
      show ?thesis unfolding se by (rule update_sats_time_seqmax[OF wfos amos pmos ivos dvos])
    qed
  qed
  show ?thesis using key by blast
qed

lemma tp_qualifies_insert_det:
  assumes wf: "wf_obs_seq obs"
    and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and exact_j: "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
    and exact_i: "snd (approximate_ts i obs) = enat (fst (approximate_ts i obs))"
  shows "tp_qualifies I (insert_into_obsseq tp ts obs) j i = tp_qualifies I obs j i"
proof -
  have wj: "approximate_ts j (insert_into_obsseq tp ts obs) = approximate_ts j obs"
    by (rule approximate_ts_insert_exact[OF wf notlit tslo tshi exact_j])
  have wi: "approximate_ts i (insert_into_obsseq tp ts obs) = approximate_ts i obs"
    by (rule approximate_ts_insert_exact[OF wf notlit tslo tshi exact_i])
  show ?thesis unfolding tp_qualifies_def wj wi ..
qed

lemma since_TS_delta_tp_lb:
  assumes wf: "wf_obs_seq obs"
    and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and compl:  "\<forall>p < W. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
    and compl': "\<forall>p < W. \<exists>t. find (inside_tp p) (insert_into_obsseq tp ts obs) = Some (Literal p t)"
    and mem: "(v, i) \<in> SINCE I (insert_into_obsseq tp ts obs) attrs A B - SINCE I obs attrs A B"
  shows "W \<le> i"
proof (rule ccontr)
  assume "\<not> W \<le> i"
  hence iW: "i < W" by simp
  let ?obs' = "insert_into_obsseq tp ts obs"
  from mem have inS': "(v, i) \<in> SINCE I ?obs' attrs A B" and notinS: "(v, i) \<notin> SINCE I obs attrs A B" by auto
  from inS' have "\<exists>j\<le>i. (v,j)\<in>B \<and> (\<forall>k\<in>{j+1..<i+1}. (perm_tuple (attrs 2) (attrs 1) v, k)\<in>A) \<and> tp_qualifies I ?obs' j i"
    by (simp add: SINCE_def)
  then obtain j where ji: "j\<le>i" and jB: "(v,j)\<in>B"
    and chain: "\<forall>k\<in>{j+1..<i+1}. (perm_tuple (attrs 2) (attrs 1) v, k)\<in>A"
    and ir': "tp_qualifies I ?obs' j i" by blast
  have jW: "j < W" using ji iW by simp
  from compl iW obtain ts_i where lit_i: "find (inside_tp i) obs = Some (Literal i ts_i)" by blast
  from compl' iW obtain ts_i' where lit_i'0: "find (inside_tp i) ?obs' = Some (Literal i ts_i')" by blast
  from compl jW obtain ts_j where lit_j: "find (inside_tp j) obs = Some (Literal j ts_j)" by blast
  have ai: "approximate_ts i obs = to_ts_range (Literal i ts_i)" unfolding approximate_ts_def lit_i by simp
  have exact_i: "snd (approximate_ts i obs) = enat (fst (approximate_ts i obs))" using ai by simp
  have aj: "approximate_ts j obs = to_ts_range (Literal j ts_j)" unfolding approximate_ts_def lit_j by simp
  have exact_j: "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))" using aj by simp
  have wi: "approximate_ts i ?obs' = approximate_ts i obs" by (rule approximate_ts_insert_exact[OF wf notlit tslo tshi exact_i])
  have ai': "approximate_ts i ?obs' = to_ts_range (Literal i ts_i')" unfolding approximate_ts_def lit_i'0 by simp
  have "to_ts_range (Literal i ts_i') = to_ts_range (Literal i ts_i)" using ai' wi ai by simp
  hence tseq: "ts_i' = ts_i" by simp
  have lit_i': "find (inside_tp i) ?obs' = Some (Literal i ts_i)" using lit_i'0 tseq by simp
  have noflip: "tp_qualifies I ?obs' j i = tp_qualifies I obs j i"
    by (rule tp_qualifies_insert_det[OF wf notlit tslo tshi exact_j exact_i])
  have ir: "tp_qualifies I obs j i" using ir' noflip by simp
  have "(v, i) \<in> SINCE I obs attrs A B" using ji jB chain ir by (auto simp: SINCE_def)
  thus False using notinS by simp
qed

lemma SINCE_Binsert_delta_tp:
  assumes "(v', j') \<in> SINCE I obs attrs A (insert (v, i) B) - SINCE I obs attrs A B"
  shows "i \<le> j'"
proof -
  from assms have inS: "(v', j') \<in> SINCE I obs attrs A (insert (v, i) B)" and notinS: "(v', j') \<notin> SINCE I obs attrs A B" by auto
  from inS obtain j where ji: "j \<le> j'" and jB: "(v', j) \<in> insert (v, i) B"
    and chain: "\<forall>k \<in> {j+1..<j'+1}. (perm_tuple (attrs 2) (attrs 1) v', k) \<in> A"
    and ir: "tp_qualifies I obs j j'" by (auto simp: SINCE_def)
  have "(v', j) = (v, i)"
  proof (rule ccontr)
    assume "(v', j) \<noteq> (v, i)"
    hence "(v', j) \<in> B" using jB by auto
    hence "(v', j') \<in> SINCE I obs attrs A B" using ji chain ir by (auto simp: SINCE_def)
    thus False using notinS by simp
  qed
  hence "j = i" by simp
  thus ?thesis using ji by simp
qed

lemma SINCE_Ainsert_delta_tp:
  assumes "(v', j') \<in> SINCE I obs attrs (insert (v, i) A) B - SINCE I obs attrs A B"
  shows "i \<le> j'"
proof -
  from assms have inS: "(v', j') \<in> SINCE I obs attrs (insert (v, i) A) B" and notinS: "(v', j') \<notin> SINCE I obs attrs A B" by auto
  from inS obtain j where ji: "j \<le> j'" and jB: "(v', j) \<in> B"
    and chain: "\<forall>k \<in> {j+1..<j'+1}. (perm_tuple (attrs 2) (attrs 1) v', k) \<in> insert (v, i) A"
    and ir: "tp_qualifies I obs j j'" by (auto simp: SINCE_def)
  have "\<exists>k \<in> {j+1..<j'+1}. (perm_tuple (attrs 2) (attrs 1) v', k) = (v, i)"
  proof (rule ccontr)
    assume "\<not> (\<exists>k \<in> {j+1..<j'+1}. (perm_tuple (attrs 2) (attrs 1) v', k) = (v, i))"
    hence "\<forall>k \<in> {j+1..<j'+1}. (perm_tuple (attrs 2) (attrs 1) v', k) \<in> A" using chain by auto
    hence "(v', j') \<in> SINCE I obs attrs A B" using ji jB ir by (auto simp: SINCE_def)
    thus False using notinS by simp
  qed
  then obtain k where "k \<in> {j+1..<j'+1}" and "(perm_tuple (attrs 2) (attrs 1) v', k) = (v, i)" by auto
  thus ?thesis by auto
qed

lemma compute_sat_Inr_seqmax:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}" and dist: "distinct pseq"
    and cs: "compute_sat Temporal.Past i I obs pseq = (Inr sat, r)"
  shows "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
proof -
  have "seq sat = up (get_pseq Temporal.Past i pseq)" using compute_sat_Inr_shape[OF cs] by simp
  thus ?thesis using get_pseq_run_maximal[where proj=proj and v=v, OF inv dist] by simp
qed

lemma compute_sat_Inl_seqmax:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}" and dist: "distinct pseq"
    and cs: "compute_sat Temporal.Past i I obs pseq = (Inl seq_val, r)"
  shows "beta_tp seq_val \<le> sequence seq_val \<and> (proj v, sequence seq_val + 1) \<notin> ooov\<alpha>"
proof -
  have sv: "seq_val = Seq i (up (get_pseq Temporal.Past i pseq))" by (rule compute_sat_Inl_seq[OF cs])
  have b1: "beta_tp seq_val \<le> sequence seq_val" using sv by (simp add: up_get_pseq_Past_ge)
  have b2: "(proj v, sequence seq_val + 1) \<notin> ooov\<alpha>"
    using sv get_pseq_run_maximal[where proj=proj and v=v, OF inv dist] by simp
  show ?thesis using b1 b2 by simp
qed

lemma insert_beta_in_sats_seqmax:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}" and dist: "distinct pseq"
    and amax: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>"
    and pmax: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>"
  shows "(\<forall>s\<in>set (active (fst (insert_beta_in_sats sats Temporal.Past i I obs pseq))). (proj v, seq s + 1) \<notin> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (parked (fst (insert_beta_in_sats sats Temporal.Past i I obs pseq))). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
proof -
  obtain res r where cs: "compute_sat Temporal.Past i I obs pseq = (res, r)" by fastforce
  show ?thesis
  proof (cases res)
    case (Inr sat_val)
    have satmax: "(proj v, seq sat_val + 1) \<notin> ooov\<alpha>" by (rule compute_sat_Inr_seqmax[where proj=proj and v=v, OF inv dist cs[unfolded Inr]])
    have eq: "insert_beta_in_sats sats Temporal.Past i I obs pseq = insert_into_active Temporal.Past sats sat_val True"
      using cs Inr by (simp add: insert_beta_in_sats_def Let_def case_prod_beta)
    have actmax: "\<forall>s\<in>set (active (fst (insert_into_active Temporal.Past sats sat_val True))). (proj v, seq s + 1) \<notin> ooov\<alpha>"
      using insert_into_active_inner_seqmax[where proj=proj and v=v, OF amax satmax] by (simp add: insert_into_active_def case_prod_beta)
    have parkeq: "parked (fst (insert_into_active Temporal.Past sats sat_val True)) = parked sats"
      by (simp add: insert_into_active_def case_prod_beta)
    show ?thesis using eq actmax parkeq pmax by simp
  next
    case (Inl seq_val)
    have svmax: "beta_tp seq_val \<le> sequence seq_val \<and> (proj v, sequence seq_val + 1) \<notin> ooov\<alpha>" by (rule compute_sat_Inl_seqmax[where proj=proj and v=v, OF inv dist cs[unfolded Inl]])
    have eq: "insert_beta_in_sats sats Temporal.Past i I obs pseq = insert_into_parked sats seq_val"
      using cs Inl by (simp add: insert_beta_in_sats_def Let_def case_prod_beta)
    have acteq: "active (fst (insert_into_parked sats seq_val)) = active sats"
      by (simp add: insert_into_parked_def Let_def split: if_splits)
    have parksub: "set (parked (fst (insert_into_parked sats seq_val))) \<subseteq> insert seq_val (set (parked sats))"
      by (auto simp: insert_into_parked_def Let_def split: if_splits)
    show ?thesis using eq acteq parksub pmax svmax amax by auto
  qed
qed

definition sats_maximal :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<Rightarrow> ((('a list) \<Rightarrow> Sats option) \<times> nat list) option) \<Rightarrow> bool" where
  "sats_maximal proj ooov\<alpha> sats_seqs \<longleftrightarrow>
    (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
        active_seq_maximal proj ooov\<alpha> \<beta>_key sats \<and> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats)"

lemma sats_maximalI:
  "(\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats)
   \<Longrightarrow> (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats)
   \<Longrightarrow> sats_maximal proj ooov\<alpha> sats_seqs"
  by (auto simp: sats_maximal_def)

lemma insert_beta_seqmax:
  assumes wf: "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
    and sm: "sats_maximal proj ooov\<alpha> sats_seqs"
  shows "sats_maximal proj ooov\<alpha> (fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs))"
proof -
  have wfbi: "wf_back_index proj ooov\<alpha> ooov\<beta> back_index" by (rule wf_sincei_imp_wf_back_index[OF wf])
  have dom: "sats_dom_ok back_index sats_seqs" by (rule wf_sincei_imp_sats_dom_ok[OF wf])
  show ?thesis
  proof (cases "sats_seqs (proj v)")
    case None
    obtain s' outp where ibs: "insert_beta_in_sats (Sats [] []) Temporal.Past i I obs [] = (s', outp)" by fastforce
    have res: "fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs) = sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))"
      using None ibs by (simp add: insert_beta_def Let_def case_prod_beta)
    have "proj v \<notin> fst ` set back_index" using None dom by (auto simp: sats_dom_ok_def)
    then have "proj v \<notin> fst ` ooov\<alpha>" using wfbi by (auto simp: wf_back_index_def)
    then have "{k. (proj v, k) \<in> ooov\<alpha>} = {}" by (force simp: image_iff)
    hence inv: "set ([]::nat list) = {k. (proj v, k) \<in> ooov\<alpha>}" by simp
    have "(\<forall>s\<in>set (active (fst (insert_beta_in_sats (Sats [] []) Temporal.Past i I obs []))). (proj v, seq s + 1) \<notin> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked (fst (insert_beta_in_sats (Sats [] []) Temporal.Past i I obs []))). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
      by (rule insert_beta_in_sats_seqmax[where proj=proj and v=v, OF inv]; simp)
    hence s'max: "(\<forall>s\<in>set (active s'). (proj v, seq s + 1) \<notin> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked s'). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)" using ibs by simp
    show ?thesis unfolding res sats_maximal_def
    proof (intro allI impI)
      fix \<alpha>k inn pq \<beta>k sts
      assume a: "(sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))) \<alpha>k = Some (inn, pq)" and b: "inn \<beta>k = Some sts"
      show "active_seq_maximal proj ooov\<alpha> \<beta>k sts \<and> parked_seq_maximal proj ooov\<alpha> \<beta>k sts"
      proof (cases "\<alpha>k = proj v")
        case True
        hence "inn = Map.empty(v \<mapsto> s')" using a by simp
        hence "\<beta>k = v \<and> sts = s'" using b by (auto split: if_splits)
        thus ?thesis using s'max by (auto simp: active_seq_maximal_def parked_seq_maximal_def)
      next
        case False
        hence "sats_seqs \<alpha>k = Some (inn, pq)" using a by simp
        thus ?thesis using sm b by (auto simp: sats_maximal_def)
      qed
    qed
  next
    case (Some ip)
    obtain inner0 pseq0 where ip: "ip = (inner0, pseq0)" by (cases ip)
    have spv: "sats_seqs (proj v) = Some (inner0, pseq0)" using Some ip by simp
    define s0 where "s0 = (case inner0 v of None \<Rightarrow> Sats [] [] | Some s \<Rightarrow> s)"
    obtain s' outp where ibs: "insert_beta_in_sats s0 Temporal.Past i I obs pseq0 = (s', outp)" by fastforce
    have res: "fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs) = sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> s'), pseq0))"
      using spv ibs by (simp add: insert_beta_def Let_def case_prod_beta s0_def)
    from wf[unfolded wf_sincei_def] have "\<forall>\<beta>_key. case sats_seqs (proj v) of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> proj v = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> proj v) \<and> proj v \<in> fst ` set back_index \<and> (set pseq = {i. (proj v, i) \<in> ooov\<alpha>})
      | None \<Rightarrow> proj v \<notin> fst ` set back_index" by blast
    then have inv: "set pseq0 = {k. (proj v, k) \<in> ooov\<alpha>}" and dist: "distinct pseq0" using spv by simp_all
    have inmax: "active_seq_maximal proj ooov\<alpha> v s0 \<and> parked_seq_maximal proj ooov\<alpha> v s0"
    proof (cases "inner0 v")
      case None thus ?thesis by (simp add: s0_def active_seq_maximal_def parked_seq_maximal_def)
    next
      case (Some s) thus ?thesis using sm spv by (auto simp: s0_def sats_maximal_def)
    qed
    have amax: "\<forall>s\<in>set (active s0). (proj v, seq s + 1) \<notin> ooov\<alpha>" using inmax by (simp add: active_seq_maximal_def)
    have pmax: "\<forall>s\<in>set (parked s0). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>" using inmax by (simp add: parked_seq_maximal_def)
    have "(\<forall>s\<in>set (active (fst (insert_beta_in_sats s0 Temporal.Past i I obs pseq0))). (proj v, seq s + 1) \<notin> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked (fst (insert_beta_in_sats s0 Temporal.Past i I obs pseq0))). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
      by (rule insert_beta_in_sats_seqmax[where proj=proj and v=v, OF inv dist amax pmax])
    hence s'max: "(\<forall>s\<in>set (active s'). (proj v, seq s + 1) \<notin> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked s'). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)" using ibs by simp
    show ?thesis unfolding res sats_maximal_def
    proof (intro allI impI)
      fix \<alpha>k inn pq \<beta>k sts
      assume a: "(sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> s'), pseq0))) \<alpha>k = Some (inn, pq)" and b: "inn \<beta>k = Some sts"
      show "active_seq_maximal proj ooov\<alpha> \<beta>k sts \<and> parked_seq_maximal proj ooov\<alpha> \<beta>k sts"
      proof (cases "\<alpha>k = proj v")
        case True
        hence ieq: "inn = inner0(v \<mapsto> s')" using a by simp
        show ?thesis
        proof (cases "\<beta>k = v")
          case True thus ?thesis using ieq b s'max by (auto simp: active_seq_maximal_def parked_seq_maximal_def)
        next
          case False
          hence "inner0 \<beta>k = Some sts" using ieq b by simp
          thus ?thesis using sm spv by (auto simp: sats_maximal_def)
        qed
      next
        case False
        hence "sats_seqs \<alpha>k = Some (inn, pq)" using a by simp
        thus ?thesis using sm b by (auto simp: sats_maximal_def)
      qed
    qed
  qed
qed

text \<open>\<alpha>-mapping maximality (k=1 Val producer): @{const insert_alpha} preserves @{const sats_maximal} onto the
  grown \<alpha>-set @{term \<open>insert (v, i) ooov\<alpha>\<close>}.  Structure mirrors @{thm wf_sincei_insert_alpha}: untouched keys
  (\<alpha>_key \<noteq> v) keep maximality and stay maximal over the grown set since their key proj \<beta>_key = \<alpha>_key \<noteq> v;
  the re-keyed key v drives every \<beta>\<in>back_index_all_\<beta> v through @{thm update_alpha_sats_seqmax}.\<close>
lemma insert_alpha_seqmax:
  assumes wf: "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
    and sm: "sats_maximal proj ooov\<alpha> sats_seqs"
  shows "sats_maximal proj (insert (v, i) ooov\<alpha>) (fst (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs))"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "fst (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)"
  have wfbi: "wf_back_index proj ooov\<alpha> ooov\<beta> back_index" by (rule wf_sincei_imp_wf_back_index[OF wf])
  have dom: "sats_dom_ok back_index sats_seqs" by (rule wf_sincei_imp_sats_dom_ok[OF wf])
  have Sobs: "wf_obs_seq obs" using wf by (simp add: wf_sincei_def)
  from wf[unfolded wf_sincei_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index" by blast
  show ?thesis unfolding sats_maximal_def
  proof (intro allI impI)
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look: "?ss' \<alpha>_key = Some (inner, pseq)" and inn: "inner \<beta>_key = Some sats"
    show "active_seq_maximal proj ?\<alpha>' \<beta>_key sats \<and> parked_seq_maximal proj ?\<alpha>' \<beta>_key sats"
    proof (cases "\<alpha>_key = v")
      case False
      have ss'_eq: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        using False by (auto simp: insert_alpha_def Let_def case_prod_beta split: option.splits)
      hence sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using look by simp
      have base: "active_seq_maximal proj ooov\<alpha> \<beta>_key sats \<and> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
        using sm sq inn by (auto simp: sats_maximal_def)
      have p\<beta>: "\<alpha>_key = proj \<beta>_key" using PKin[rule_format, of \<alpha>_key \<beta>_key] sq inn by (auto split: option.splits)
      hence "proj \<beta>_key \<noteq> v" using False by simp
      thus ?thesis using base by (auto simp: active_seq_maximal_def parked_seq_maximal_def)
    next
      case True
      show ?thesis
      proof (cases "sats_seqs v")
        case None
        have ss'v: "?ss' v = Some (Map.empty, [i])" using None by (simp add: insert_alpha_def Let_def)
        have "inner = Map.empty" using look True ss'v by simp
        thus ?thesis using inn by simp
      next
        case (Some a)
        obtain inner_map pseq0 where sq: "sats_seqs v = Some (inner_map, pseq0)" using Some by (cases a) auto
        define g where "g = (\<lambda>\<beta>. fst (update_alpha_sats Temporal.Past (case inner_map \<beta> of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I))"
        have ss'v: "?ss' v = Some (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)), List.insert i pseq0)"
          using sq by (simp add: insert_alpha_def Let_def case_prod_beta g_def comp_def)
        have inner_eq: "inner = map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index))" using look True ss'v by simp
        have inner_mem: "inner \<beta>_key = (if \<beta>_key \<in> set (back_index_all_\<beta> v back_index) then Some (g \<beta>_key) else None)"
          unfolding inner_eq by (rule map_of_map_self)
        have \<beta>in_all: "\<beta>_key \<in> set (back_index_all_\<beta> v back_index)" and satg: "sats = g \<beta>_key"
          using inn inner_mem by (auto split: if_splits)
        have vkey: "distinct pseq0 \<and> (case inner_map \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> v) \<and> v \<in> fst ` set back_index \<and> (set pseq0 = {i. (v, i) \<in> ooov\<alpha>})"
          using PKin[rule_format, of v \<beta>_key] sq by simp
        have dpseq: "distinct (List.insert i pseq0)" using vkey by simp
        have setpseq: "set (List.insert i pseq0) = {k. (v, k) \<in> ?\<alpha>'}" using vkey by auto
        obtain bs where vbs: "(v, bs) \<in> set back_index" and \<beta>bs: "\<beta>_key \<in> set bs"
        proof (cases "find (\<lambda>(val, _). val = v) back_index")
          case None thus thesis using \<beta>in_all by (simp add: back_index_all_\<beta>_def)
        next
          case (Some w)
          obtain ax bs' where w: "w = (ax, bs')" by (cases w)
          have "(ax, bs') \<in> set back_index" using Some w by (metis find_Some_iff nth_mem)
          moreover have "ax = v" using Some w by (auto simp: case_prod_beta dest: find_Some_iff[THEN iffD1])
          moreover have "\<beta>_key \<in> set bs'" using \<beta>in_all Some w by (simp add: back_index_all_\<beta>_def)
          ultimately show thesis using that by blast
        qed
        have p\<beta>: "v = proj \<beta>_key" using wfbi[unfolded wf_back_index_def] vbs \<beta>bs by fastforce
        have \<beta>in: "\<beta>_key \<in> fst ` ooov\<beta>"
        proof -
          have inset: "(proj \<beta>_key, bs) \<in> set back_index" using vbs by (simp add: p\<beta>[symmetric])
          show ?thesis
            by (rule back_index_beta_verdicts[OF
                  wfbi[unfolded wf_back_index_def, THEN conjunct2, THEN conjunct2, THEN conjunct2]
                  wfbi[unfolded wf_back_index_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]
                  inset \<beta>bs])
        qed
        have innersats: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key (case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x)"
          using vkey \<beta>in p\<beta> by (auto split: option.splits)
        have inv'': "set (List.insert i pseq0) = {k. (proj \<beta>_key, k) \<in> ?\<alpha>'}" using setpseq p\<beta> by simp
        have "active_seq_maximal proj ?\<alpha>' \<beta>_key (g \<beta>_key) \<and> parked_seq_maximal proj ?\<alpha>' \<beta>_key (g \<beta>_key)"
          unfolding g_def by (rule update_alpha_sats_seqmax[OF innersats inv'' dpseq subset_insertI])
        thus ?thesis using satg by simp
      qed
    qed
  qed
qed

text \<open>@{thm since_op_step_Val} strengthened with the new-state @{const sats_maximal} (needed for the case-2 IH
  of \<open>since_op_steps\<close>).  Output/wf parts reuse @{thm since_op_step_Val}; maximality via the concrete
  producer lemmas @{thm insert_alpha_seqmax} (k=1) / @{thm insert_beta_seqmax} (k\<noteq>1).\<close>
lemma since_op_step_Val_max:
  assumes wf:  "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm:  "sats_maximal proj ooov\<alpha> sats_seqs"
      and wm:  "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
      and len: "length v = length (attrs k)"
      and st:  "step (since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v) = (out, M)"
  shows "\<exists>back_index' sats_seqs'. M = since_op f proj I obs attrs back_index' sats_seqs' \<and>
     wf_sincei wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs attrs back_index' sats_seqs' \<and>
     sats_maximal proj (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) sats_seqs' \<and>
     set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (if k = 1 then SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> else SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
proof -
  have out': "set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (if k = 1 then SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> else SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    using since_op_step_Val[OF wf wm len st] by blast
  show ?thesis
  proof (cases "k = 1")
    case True
    obtain ss' outp where ia: "insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs = (ss', outp)"
      by (cases "insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs") auto
    have stu: "step (since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v)
               = (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp, since_op f proj I obs attrs (back_index_add_\<alpha> v back_index) ss')"
      using True ia by (simp add: Let_def case_prod_beta)
    have Meq: "M = since_op f proj I obs attrs (back_index_add_\<alpha> v back_index) ss'" using st stu by auto
    have e: "ss' = fst (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)" using ia by simp
    have wf': "wf_sincei wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj I obs attrs (back_index_add_\<alpha> v back_index) ss'"
      unfolding e by (rule wf_sincei_insert_alpha[OF wf])
    have max': "sats_maximal proj (insert (v, i) ooov\<alpha>) ss'"
      unfolding e by (rule insert_alpha_seqmax[OF wf sm])
    show ?thesis using Meq wf' max' out' True
      by (auto intro!: exI[where x="back_index_add_\<alpha> v back_index"] exI[where x=ss'])
  next
    case False
    obtain ss' outp where ib: "insert_beta Temporal.Past (proj v) v i I obs sats_seqs = (ss', outp)"
      by (cases "insert_beta Temporal.Past (proj v) v i I obs sats_seqs") auto
    have stu: "step (since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v)
               = (map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp, since_op f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss')"
      using False ib by (simp add: Let_def case_prod_beta)
    have Meq: "M = since_op f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'" using st stu by auto
    have e: "ss' = fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)" using ib by simp
    have wf': "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
      unfolding e by (rule wf_sincei_insert_beta[OF wf])
    have max': "sats_maximal proj ooov\<alpha> ss'"
      unfolding e by (rule insert_beta_seqmax[OF wf sm])
    show ?thesis using Meq wf' max' out' False
      by (auto intro!: exI[where x="back_index_add_\<beta> (proj v) v back_index"] exI[where x=ss'])
  qed
qed

lemma since_op_steps:
  "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<and> sats_maximal proj ooov\<alpha> sats_seqs \<Longrightarrow>
   valid_inputs f attrs is \<Longrightarrow> valid_ts f obs is \<Longrightarrow>
   steps (since_op f proj I obs attrs back_index sats_seqs) is = (out, M) \<Longrightarrow>
   (\<forall>p < min wm_\<alpha> wm_\<beta>. \<exists>t. find (inside_tp p) obs = Some (Literal p t)) \<Longrightarrow>
   (\<forall>(v, j)\<in>ooov\<beta>. length v = length (attrs 2)) \<Longrightarrow>
   valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>f' back_index' sats_seqs' obs'. M = since_op f' proj I obs' attrs back_index' sats_seqs' \<and>
     wf_sincei
     (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
     (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))
     (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is})
     (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
     {(v, i). output.Val i v \<in> set out} =
       (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
       (SINCE I obs' attrs (ooov\<alpha> \<union> {(v,i). input.Val 1 i v \<in> set is}) (ooov\<beta> \<union> {(v,i). input.Val 2 i v \<in> set is}) -
        SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
     SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is}) (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<and>
     obs' = obs_after obs is \<and>
     sats_maximal proj (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is}) sats_seqs') \<and>
   valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) )"
proof (induct f attrs "is" arbitrary: out M wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> obs back_index sats_seqs rule: valid_inputs.induct)
  case (1 f attrs)
  \<comment> \<open>empty input: state unchanged, obs' = obs, output delta = SINCE - SINCE = {}, watermarks unchanged.\<close>   from "1.prems"(4) have o: "out = []" "M = since_op f proj I obs attrs back_index sats_seqs" by auto
  show ?case using o "1.prems"(1)
    by (auto intro!: exI[where x=f] exI[where x=back_index] exI[where x=sats_seqs] exI[where x=obs])
next
  case (2 f attrs k i v "is")
  \<comment> \<open>Val k i v: @{thm since_op_step_Val_max} (obs FIXED, ooov grows by (v,i), maximality re-keyed); apply IH;
      telescope the output delta via SINCE-monotonicity in ooov (@{thm SINCE_mono}).\<close>
  have wfs2: "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs" using "2.prems"(1) by simp
  have sm2: "sats_maximal proj ooov\<alpha> sats_seqs" using "2.prems"(1) by simp
  from "2.prems"(2) have fki: "f k \<le> i" and lenv: "length v = length (attrs k)" and vis: "valid_inputs f attrs is" by auto
  have wmf2: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" using wfs2 by (simp_all add: wf_sincei_def)
  have wm: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i" using fki wmf2 by (cases "k = 1") (auto dest!: not1_2_eq_2)
  obtain out_v M_v where sv: "step (since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v) = (out_v, M_v)" by fastforce
  obtain bi' ss' where Mv: "M_v = since_op f proj I obs attrs bi' ss'"
    and wf': "wf_sincei wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs attrs bi' ss'"
    and max': "sats_maximal proj (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) ss'"
    and outv: "set out_v = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (if k = 1 then SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> else SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    using since_op_step_Val_max[OF wfs2 sm2 wm lenv sv] by blast
  obtain o_r M_r where sr: "steps (since_op f proj I obs attrs bi' ss') is = (o_r, M_r)" by fastforce
  have outM: "out = out_v @ o_r" "M = M_r" using "2.prems"(4) sv Mv sr unfolding steps_Cons by (auto simp: split_beta)
  have vts: "valid_ts f obs is" using "2.prems"(3) by simp
  note compl2 = "2.prems"(5)
  have D2': "\<forall>(va, j)\<in>(if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>). length va = length (attrs 2)"
  proof (cases "k = 1")
    case True thus ?thesis using "2.prems"(6) by simp
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    have "length v = length (attrs 2)" using lenv k2 by simp
    thus ?thesis using "2.prems"(6) False by auto
  qed
  note IH = 2(1)[OF conjI[OF wf' max'] vis vts sr compl2 D2']
  from IH have vo_r: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) o_r"
    and adv_r: "valid_Adv {ia. output.Adv ia \<in> set o_r} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})))" by auto
  from IH obtain f'' bi'' ss'' obs'' where Mr_eq: "M_r = since_op f'' proj I obs'' attrs bi'' ss''"
    and wf_i: "wf_sincei (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
    and val_i: "{(w, m). output.Val m w \<in> set o_r} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (SINCE I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))"
    and mono_i: "SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<subseteq> SINCE I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is})"
    and obsp: "obs'' = obs_after obs is"
    and sm_i: "sats_maximal proj ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ss''" by blast
  have advset: "{ia. input.Adv 1 ia \<in> set (input.Val k i v # is)} = {ia. input.Adv 1 ia \<in> set is}"
               "{ia. input.Adv 2 ia \<in> set (input.Val k i v # is)} = {ia. input.Adv 2 ia \<in> set is}" by auto
  have union\<alpha>: "ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)} = (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}"
    by (cases "k = 1") auto
  have union\<beta>: "ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)} = (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}"
    by (cases "k = 1") (auto dest!: not1_2_eq_2)
  have sub\<alpha>: "ooov\<alpha> \<subseteq> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)" by auto
  have sub\<beta>: "ooov\<beta> \<subseteq> (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)" by auto
  have BsubA: "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)" by (rule SINCE_mono[OF sub\<alpha> sub\<beta>])
  have deltaeq: "(if k = 1 then SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> else SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>) = SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    by (cases "k = 1") auto
  have valout_v: "{(w, m). output.Val m w \<in> set out_v} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding outv deltaeq by (fastforce simp: image_iff split: prod.splits)
  have allvals: "\<forall>x\<in>set out_v. \<exists>w e. x = output.Val e w" using outv by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (SINCE I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<union> (SINCE I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)) = SINCE I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(w, m). output.Val m w \<in> set out} = {(w, m). output.Val m w \<in> set out_v} \<union> {(w, m). output.Val m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "... = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` ((SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<union> (SINCE I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)))"
      by (simp add: valout_v val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  show ?case
  proof (intro conjI)
    have voa: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out_v"
    proof (rule valid_outputs_all_Val, intro ballI)
      fix x assume xin: "x \<in> set out_v"
      then obtain w m where xeq: "x = output.Val m w" using outv by (auto simp: image_iff split: prod.splits)
      have vmem: "output.Val m w \<in> set out_v" using xin xeq by simp
      have "(w, m) \<in> (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      proof -
        have "(w, m) \<in> {(w, m). output.Val m w \<in> set out_v}" using vmem by simp
        thus ?thesis using valout_v by blast
      qed
      then obtain w' where mem: "(w', m) \<in> SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
        and weq: "w = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w'" by auto
      have wj: "min wm_\<alpha> wm_\<beta> \<le> m"
      proof (cases "k = 1")
        case True
        have "(w', m) \<in> SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" using mem True by simp
        hence im: "i \<le> m" by (rule SINCE_Ainsert_delta_tp)
        have "wm_\<alpha> \<le> i" using wm True by simp
        hence "wm_\<alpha> \<le> m" using im by simp
        thus ?thesis by (rule min.coboundedI1)
      next
        case False
        have "(w', m) \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>" using mem False by simp
        hence im: "i \<le> m" by (rule SINCE_Binsert_delta_tp)
        have "wm_\<beta> \<le> i" using wm False by simp
        hence "wm_\<beta> \<le> m" using im by simp
        thus ?thesis by (rule min.coboundedI2)
      qed
      have "length w = length (sane_union (attrs 1) (attrs 2))" using weq by simp
      thus "\<exists>ia va. x = output.Val ia va \<and> min wm_\<alpha> wm_\<beta> \<le> ia \<and> length va = length (sane_union (attrs 1) (attrs 2))" using xeq wj by auto
    qed
    show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out"
      unfolding outM(1) by (rule valid_outputs_append[OF voa vo_r allvals])
  next
    show "\<exists>f' back_index' sats_seqs' obs'. M = since_op f' proj I obs' attrs back_index' sats_seqs' \<and>
       wf_sincei (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
       {(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (SINCE I obs' attrs (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<and>
       obs' = obs_after obs (input.Val k i v # is) \<and>
       sats_maximal proj (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) sats_seqs'"
    proof (intro exI[where x=f''] exI[where x=bi''] exI[where x=ss''] exI[where x=obs''] conjI)
      show "M = since_op f'' proj I obs'' attrs bi'' ss''" using outM(2) Mr_eq by simp
      show "wf_sincei (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
        using wf_i unfolding advset union\<alpha> union\<beta> by simp
      show "{(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (SINCE I obs'' attrs (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
        using telescope unfolding union\<alpha> union\<beta> by simp
      show "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs'' attrs (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)})"
        using BsubA mono_i unfolding union\<alpha> union\<beta> by blast
      show "obs'' = obs_after obs (input.Val k i v # is)" using obsp by simp
      show "sats_maximal proj (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) ss''"
        using sm_i unfolding union\<alpha> by simp
    qed
  next
    show "valid_Adv {ia. output.Adv ia \<in> set out} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})))"
    proof -
      have "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set o_r}" unfolding outM(1) using allvals by auto
      thus ?thesis using adv_r unfolding advset by simp
    qed
  qed
next
  case (3 f attrs k i "is")
  \<comment> \<open>Adv k i: @{thm since_op_step_Adv}; apply IH (over f(k:=i)); valid_outputs/valid_Adv accumulate the Adv.\<close>
  from "3.prems"(1)[unfolded wf_sincei_def] have wmf: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" by blast+
  from "3.prems"(2) have ki: "f k < i" and vis: "valid_inputs (f(k := i)) attrs is" by auto
  have wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i" using ki wmf by (cases "k = 1") (auto dest!: not1_2_eq_2)
  have wle: "wm_\<alpha> \<le> (if k = 1 then i else wm_\<alpha>)" "wm_\<beta> \<le> (if k = 2 then i else wm_\<beta>)" using wm_gt by (auto split: if_splits)
  obtain out_a M_a where sa: "step (since_op f proj I obs attrs back_index sats_seqs) (input.Adv k i) = (out_a, M_a)" by fastforce   from since_op_step_Adv[OF conjunct1[OF "3.prems"(1)] wm_gt sa] obtain f' where
      Ma: "M_a = since_op f' proj I obs attrs back_index sats_seqs"
    and wfa: "wf_sincei (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> f' proj I obs attrs back_index sats_seqs"
    and outa: "out_a = (if min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) > min wm_\<alpha> wm_\<beta> then [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] else [])"
    and f'eq: "f' = f(k := i)" by auto
  obtain oi Mi where si: "steps (since_op f' proj I obs attrs back_index sats_seqs) is = (oi, Mi)" by fastforce
  have outM: "out = out_a @ oi" "M = Mi" using "3.prems"(4) sa Ma si unfolding steps_Cons by (auto simp: split_beta)
  have vts: "valid_ts (f(k := i)) obs is" using "3.prems"(3) by simp
  have advprec: "\<forall>p < i. \<exists>t. find (inside_tp p) obs = Some (Literal p t)" using "3.prems"(3) by simp
  have minle3: "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) \<le> i" using not1_2_eq_2 by (cases "k = 1") auto
  have compl3: "\<forall>p < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
  proof (intro allI impI)
    fix p assume "p < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)"
    hence "p < i" using minle3 by linarith
    thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" using advprec by blast
  qed
  have sm3: "sats_maximal proj ooov\<alpha> sats_seqs" using "3.prems"(1) by simp
  note IH = 3(1)[OF conjI[OF wfa[unfolded f'eq] sm3] vis vts si[unfolded f'eq] compl3 "3.prems"(6)]
  from IH have vo_i: "valid_outputs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) oi"
    and adv_i: "valid_Adv {ia. output.Adv ia \<in> set oi} (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) (min (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})))" by auto
  from IH obtain f'' bi' ss' obs' where Mi_eq: "Mi = since_op f'' proj I obs' attrs bi' ss'"
    and wf_i: "wf_sincei (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) \<alpha> \<beta> f'' proj I obs' attrs bi' ss'"
    and val_i: "{(v, ia). output.Val ia v \<in> set oi} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    and mono_i: "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is})"
    and obsp: "obs' = obs_after obs is"
    and sm_i: "sats_maximal proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) ss'" by blast
  have fina: "finite {ia. input.Adv 1 ia \<in> set is}" "finite {ia. input.Adv 2 ia \<in> set is}" by (rule finite_adv)+
  have advset: "{ia. input.Adv 1 ia \<in> set (input.Adv k i # is)} = (if k = 1 then insert i {ia. input.Adv 1 ia \<in> set is} else {ia. input.Adv 1 ia \<in> set is})"
               "{ia. input.Adv 2 ia \<in> set (input.Adv k i # is)} = (if k = 2 then insert i {ia. input.Adv 2 ia \<in> set is} else {ia. input.Adv 2 ia \<in> set is})" by auto
  have valset: "{(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)} = {(v, ia). input.Val 1 ia v \<in> set is}"
               "{(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)} = {(v, ia). input.Val 2 ia v \<in> set is}" by auto
  have mxa: "Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}) = Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})"
  proof (cases "k = 1")
    case True
    have "Max (insert wm_\<alpha> (insert i {ia. input.Adv 1 ia \<in> set is})) = max wm_\<alpha> (Max (insert i {ia. input.Adv 1 ia \<in> set is}))"
      using fina(1) by (simp add: Max_insert)
    also have "\<dots> = Max (insert i {ia. input.Adv 1 ia \<in> set is})"
    proof -
      have "i \<le> Max (insert i {ia. input.Adv 1 ia \<in> set is})" by (rule Max_ge[OF finite.insertI[OF fina(1)] insertI1])
      thus ?thesis using True wm_gt by (simp add: max.absorb2)
    qed
    finally show ?thesis using True advset(1) by simp
  next
    case False thus ?thesis by (simp add: advset(1))
  qed
  have mxb: "Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}) = Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})"
  proof (cases "k = 2")
    case True
    have "Max (insert wm_\<beta> (insert i {ia. input.Adv 2 ia \<in> set is})) = max wm_\<beta> (Max (insert i {ia. input.Adv 2 ia \<in> set is}))"
      using fina(2) by (simp add: Max_insert)
    also have "\<dots> = Max (insert i {ia. input.Adv 2 ia \<in> set is})"
    proof -
      have "i \<le> Max (insert i {ia. input.Adv 2 ia \<in> set is})" by (rule Max_ge[OF finite.insertI[OF fina(2)] insertI1])
      thus ?thesis using True wm_gt by (simp add: max.absorb2)
    qed
    finally show ?thesis using True advset(2) by simp
  next
    case False thus ?thesis using not2_2_eq_1 by (auto simp: advset(2))
  qed
  show ?case
  proof (intro conjI)
    show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out"
    proof (cases "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) > min wm_\<alpha> wm_\<beta>")
      case True with outa outM(1) vo_i show ?thesis by simp
    next
      case False
      with outa have e: "out_a = []" by simp
      have "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) = min wm_\<alpha> wm_\<beta>" using False wle by (auto simp: min_def split: if_splits)
      with e outM(1) vo_i show ?thesis by simp
    qed
  next
    show "\<exists>f' back_index' sats_seqs' obs'. M = since_op f' proj I obs' attrs back_index' sats_seqs' \<and>
       wf_sincei (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))
         (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
       {(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<and>
       obs' = obs_after obs (input.Adv k i # is) \<and>
       sats_maximal proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) sats_seqs'"
    proof (intro exI[where x=f''] exI[where x=bi'] exI[where x=ss'] exI[where x=obs'] conjI)
      show "M = since_op f'' proj I obs' attrs bi' ss'" using outM(2) Mi_eq by simp
      show "wf_sincei (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f'' proj I obs' attrs bi' ss'"
        using wf_i unfolding mxa mxb valset by simp
      show "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
        using val_i outM(1) outa unfolding valset by (auto split: if_splits)
      show "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)})"
        using mono_i unfolding valset by simp
      show "obs' = obs_after obs (input.Adv k i # is)" using obsp by simp
      show "sats_maximal proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) ss'"
        using sm_i unfolding valset by simp
    qed
  next
    show "valid_Adv {ia. output.Adv ia \<in> set out} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})))"
    proof (cases "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) > min wm_\<alpha> wm_\<beta>")
      case True
      have oa: "out_a = [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))]" using outa True by simp
      have setout: "{ia. output.Adv ia \<in> set out} = insert (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) {ia. output.Adv ia \<in> set oi}"
        unfolding outM(1) oa by auto
      have iAdv: "inj output.Adv" by (simp add: inj_def)
      have finA: "finite {ia. output.Adv ia \<in> set oi}" using finite_vimageI[OF finite_set[of oi] iAdv] by (simp add: vimage_def)
      have nmxa: "Max (insert wm_\<alpha> (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) = Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})"
        by (cases "k = 1") (auto simp: advset(1) insert_commute insert_Collect_compr)
      have nmxb: "Max (insert wm_\<beta> (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})) = Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})"
        by (cases "k = 2") (auto simp: advset(2) insert_commute insert_Collect_compr dest!: not2_2_eq_1)
      show ?thesis unfolding setout
        using valid_Adv_mono[OF adv_i refl refl finA fina(1) fina(2) True wle(1) wle(2) refl refl refl] nmxa nmxb by simp
    next
      case False
      have oa: "out_a = []" using outa False by simp
      have mineq: "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) = min wm_\<alpha> wm_\<beta>" using False wle by (auto simp: min_def split: if_splits)
      have "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set oi}" unfolding outM(1) oa by simp
      thus ?thesis using adv_i mineq mxa mxb by simp
    qed
  qed
next
  case (4 f attrs k i "is")
  \<comment> \<open>TS k i (k=tp, i=ts): obs \<rightarrow> obs' = insert_into_obsseq k i obs, ooov FIXED. Concrete step (mirror
      since_op_step_TS) \<rightarrow> wf'/seqmax'/outt via the building blocks; IH over is; telescope (B\<subseteq>A via
      SINCE_obs_mono, A\<subseteq>C via IH mono). TS adds no Adv/Val so Max/ooov sets are unchanged.\<close>
  define obs' where "obs' = insert_into_obsseq k i obs"
  have wfobs: "wf_obs_seq obs" using "4.prems"(1) by (simp add: wf_sincei_def)
  have wfs4: "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs" using "4.prems"(1) by simp
  have sm4: "sats_maximal proj ooov\<alpha> sats_seqs" using "4.prems"(1) by simp
  have sm4a: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats" using sm4 by (auto simp: sats_maximal_def)
  have sm4p: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats" using sm4 by (auto simp: sats_maximal_def)
  from "4.prems"(2) have vis: "valid_inputs f attrs is" by simp
  have C3: "min (f 1) (f 2) \<le> k \<and> (\<forall>t. obs ! (find_index_obs k compare_tp obs) \<noteq> Literal k t)
         \<and> fst (to_ts_range (obs ! (find_index_obs k compare_tp obs))) \<le> i
         \<and> enat i \<le> snd (to_ts_range (obs ! (find_index_obs k compare_tp obs)))
         \<and> valid_ts f (insert_into_obsseq k i obs) is"
    using "4.prems"(3) by simp
  have tpc: "min (f 1) (f 2) \<le> k" using C3 by simp
  have notlit: "\<And>t. obs ! (find_index_obs k compare_tp obs) \<noteq> Literal k t" using C3 by simp
  have tslo: "fst (to_ts_range (obs ! (find_index_obs k compare_tp obs))) \<le> i" using C3 by simp
  have tshi: "enat i \<le> snd (to_ts_range (obs ! (find_index_obs k compare_tp obs)))" using C3 by simp
  have vts': "valid_ts f obs' is" using C3 by (simp add: obs'_def)
  obtain ss_t outp_t where it: "insert_time Temporal.Past k obs' I back_index sats_seqs = (ss_t, outp_t)"
    by (cases "insert_time Temporal.Past k obs' I back_index sats_seqs") auto
  have stu: "step (since_op f proj I obs attrs back_index sats_seqs) (input.TS k i)
             = (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t, since_op f proj I obs' attrs back_index ss_t)"
    using it by (simp add: Let_def case_prod_beta obs'_def)
  obtain o_r M_r where sr: "steps (since_op f proj I obs' attrs back_index ss_t) is = (o_r, M_r)" by fastforce
  have outM: "out = List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t @ o_r" "M = M_r"     using "4.prems"(4) stu sr unfolding steps_Cons by (auto simp: split_beta)
  have e: "ss_t = fst (insert_time Temporal.Past k obs' I back_index sats_seqs)" using it by simp
  have wf': "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' attrs back_index ss_t"
    unfolding e by (rule wf_sincei_insert_time[OF wfs4 obs'_def notlit tslo tshi sm4a sm4p])
  have smpm: "(\<forall>\<alpha>_key inner pseq \<beta>_key sats. ss_t \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats)
          \<and> (\<forall>\<alpha>_key inner pseq \<beta>_key sats. ss_t \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats)"
    unfolding e by (rule insert_time_seqmax[OF wfs4 obs'_def notlit tslo tshi sm4a sm4p])
  have seqmax': "\<forall>\<alpha>_key inner pseq \<beta>_key sats. ss_t \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats" using smpm by simp
  have pseqmax': "\<forall>\<alpha>_key inner pseq \<beta>_key sats. ss_t \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats" using smpm by simp
  have op: "outp_t = snd (insert_time Temporal.Past k obs' I back_index sats_seqs)" using it by simp
  have outt: "set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t) = (\<lambda>(v, j). output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have base: "(\<lambda>(w, m). output.Val m w) ` {(w, m). \<exists>is. (w, is) \<in> set outp_t \<and> m \<in> set is}
              = (\<lambda>(w, m). output.Val m w) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      using insert_time_out[OF wfs4 obs'_def notlit tslo tshi sm4a sm4p]
      unfolding op[symmetric] maps_Val_set[of "\<lambda>x. x"] .
    hence PD: "{(w, m). \<exists>is. (w, is) \<in> set outp_t \<and> m \<in> set is}
             = SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      by (simp add: Val_image_eq_iff)
    show ?thesis unfolding maps_Val_set PD ..
  qed
  have wmf4: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" using "4.prems"(1) by (simp_all add: wf_sincei_def)
  have complTS: "\<forall>p < min wm_\<alpha> wm_\<beta>. \<exists>t. find (inside_tp p) obs' = Some (Literal p t)"
  proof (intro allI impI)
    fix p assume pm: "p < min wm_\<alpha> wm_\<beta>"
    then obtain t where lp: "find (inside_tp p) obs = Some (Literal p t)" using "4.prems"(5) by blast
    have tpne: "k \<noteq> 0" using tpc pm wmf4 by auto
    have "find (inside_tp p) obs' = Some (Literal p t)" unfolding obs'_def by (rule insert_preserves_lit_cover[OF wfobs notlit tslo tshi tpne lp])
    thus "\<exists>t. find (inside_tp p) obs' = Some (Literal p t)" by blast
  qed
  have sm_t: "sats_maximal proj ooov\<alpha> ss_t" by (rule sats_maximalI[OF seqmax' pseqmax'])
  note IH = 4(1)[OF conjI[OF wf' sm_t] vis vts' sr complTS "4.prems"(6)]
  from IH have vo_i: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) o_r"
    and adv_i: "valid_Adv {ia. output.Adv ia \<in> set o_r} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})))" by auto
  from IH obtain f'' bi'' ss'' obs'' where Mr_eq: "M_r = since_op f'' proj I obs'' attrs bi'' ss''"
    and wf_i: "wf_sincei (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
    and val_i: "{(v, ia). output.Val ia v \<in> set o_r} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - SINCE I obs' attrs ooov\<alpha> ooov\<beta>)"
    and mono_i: "SINCE I obs' attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs'' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is})"
    and obsp: "obs'' = obs_after obs' is"
    and sm_i: "sats_maximal proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) ss''" by blast
  have BsubA: "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs ooov\<alpha> ooov\<beta>"
    unfolding obs'_def by (rule SINCE_obs_mono[OF wfobs notlit tslo tshi])
  have advset: "{ia. input.Adv 1 ia \<in> set (input.TS k i # is)} = {ia. input.Adv 1 ia \<in> set is}"
               "{ia. input.Adv 2 ia \<in> set (input.TS k i # is)} = {ia. input.Adv 2 ia \<in> set is}" by auto
  have valset: "{(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)} = {(v, ia). input.Val 1 ia v \<in> set is}"
               "{(v, ia). input.Val 2 ia v \<in> set (input.TS k i # is)} = {(v, ia). input.Val 2 ia v \<in> set is}" by auto
  have valout_t: "{(v, ia). output.Val ia v \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding outt by (fastforce simp: image_iff split: prod.splits)
  have telescope: "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<union> (SINCE I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - SINCE I obs' attrs ooov\<alpha> ooov\<beta>) = SINCE I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(v, ia). output.Val ia v \<in> set out} = {(v, ia). output.Val ia v \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)} \<union> {(v, ia). output.Val ia v \<in> set o_r}"
      unfolding outM(1) by auto
    also have "... = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` ((SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<union> (SINCE I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - SINCE I obs' attrs ooov\<alpha> ooov\<beta>))"
      by (simp only: valout_t val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  show ?case
  proof (intro conjI)
    have voa: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)"
    proof (rule valid_outputs_all_Val, intro ballI)
      fix x assume xin: "x \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)"
      then obtain v j where xeq: "x = output.Val j v" by (auto simp: List.maps_eq)
      have vmem: "output.Val j v \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)" using xin xeq by simp
      have "(v, j) \<in> (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      proof -
        have "(v, j) \<in> {(v, ia). output.Val ia v \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)}" using vmem by simp
        thus ?thesis using valout_t by blast
      qed
      then obtain v' where mem: "(v', j) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
        and veq: "v = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v'" by auto
      have wj: "min wm_\<alpha> wm_\<beta> \<le> j" using since_TS_delta_tp_lb[OF wfobs notlit tslo tshi "4.prems"(5) complTS[unfolded obs'_def] mem[unfolded obs'_def]] .
      have "length v = length (sane_union (attrs 1) (attrs 2))" using veq by simp
      thus "\<exists>i va. x = output.Val i va \<and> min wm_\<alpha> wm_\<beta> \<le> i \<and> length va = length (sane_union (attrs 1) (attrs 2))" using xeq wj by auto
    qed
    have allvals: "\<forall>x\<in>set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t). \<exists>v e. x = output.Val e v" by (auto simp: List.maps_eq)
    show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out"
      unfolding outM(1) by (rule valid_outputs_append[OF voa vo_i allvals])
  next
    show "\<exists>f' back_index' sats_seqs' obs'. M = since_op f' proj I obs' attrs back_index' sats_seqs' \<and>
       wf_sincei (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS k i # is)}))
         (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS k i # is)}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
       {(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.TS k i # is)}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS k i # is)}) \<and>
       obs' = obs_after obs (input.TS k i # is) \<and>
       sats_maximal proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) sats_seqs'"
    proof (intro exI[where x=f''] exI[where x=bi''] exI[where x=ss''] exI[where x=obs''] conjI)
      show "M = since_op f'' proj I obs'' attrs bi'' ss''" using outM(2) Mr_eq by simp
      show "wf_sincei (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS k i # is)}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
        using wf_i unfolding advset valset by simp
      show "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.TS k i # is)}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
        using telescope unfolding valset by simp
      show "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs'' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS k i # is)})"
        using BsubA mono_i unfolding valset by blast
      show "obs'' = obs_after obs (input.TS k i # is)" using obsp by (simp add: obs'_def)
      show "sats_maximal proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) ss''"
        using sm_i unfolding valset by simp
    qed
  next
    show "valid_Adv {ia. output.Adv ia \<in> set out} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS k i # is)})))"
    proof -
      have "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set o_r}" unfolding outM(1) by (auto simp: List.maps_eq)
      thus ?thesis using adv_i unfolding advset by simp
    qed
  qed
qed




definition "ooolowertp \<pi> j = Max {i. i \<le> j \<and> ooo\<tau> \<pi> i \<noteq> None}"

lemma ooolowertp_le: "0 < wm_pred \<pi> \<Longrightarrow> ooolowertp \<pi> j \<le> j"
proof - 
  assume somes: "0 < wm_pred \<pi>"
  from somes have has_somes: "ooo\<tau> \<pi> 0 \<noteq> None"
    apply (auto simp: wm_pred_def ooo\<tau>_def)
    by (metis nonzero_wm_pred_ooo\<tau> not_None_eq ooo\<tau>.rep_eq wm_pred.rep_eq) 
  then show ?thesis
    unfolding ooolowertp_def
    by (metis (mono_tags, lifting) Collect_mono_iff Max_in bot_least finite_ooo\<tau> finite_subset le_0_eq mem_Collect_eq)
qed

lemma ooolowertp_not_None: "0 < wm_pred \<pi> \<Longrightarrow> ooo\<tau> \<pi> (ooolowertp \<pi> j) = Some (ooolower \<pi> j)"
proof - 
  assume somes: "0 < wm_pred \<pi>"
  from somes have has_somes: "ooo\<tau> \<pi> 0 \<noteq> None"
    apply (auto simp: wm_pred_def ooo\<tau>_def)
    by (metis nonzero_wm_pred_ooo\<tau> not_None_eq ooo\<tau>.rep_eq wm_pred.rep_eq) 
  then show ?thesis
    unfolding ooolowertp_def ooolower_def Option.these_def
    apply (subst mono_Max_commute_postproc[where f="ooo\<tau> \<pi>" and g = the and h = Some])
        apply (auto simp: mono_on_def ooo\<tau>_Some_mono intro!: Max_eq_if)
    done
qed

lemma extend_pinput_wm: "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> wm \<pi> \<alpha> \<le> wm \<pi>' \<alpha>"
  apply (induct \<alpha>)
          apply (auto simp: extend_pinput_wm_pred)
  apply (rule cInf_mono)
  subgoal
    apply (subst Set.ex_in_conv[symmetric])
    apply (rule exI[of _ \<open>wm_pred \<pi>'\<close>])
    apply (subst mem_Collect_eq)
    apply (rule allI)
    by (meson add_increasing2 dual_order.trans enat_ord_simps(1) ooolower_le_oooupper wm_pred_ooolower zero_le)
   apply auto
  subgoal premises prems for \<alpha> I \<beta> j
    apply (cases \<open>wm_pred \<pi>\<close>)
     apply fastforce
    using prems
    apply (intro exI[of _ "ooolowertp \<pi> j"])
    apply (rule conjI)
     apply safe
    subgoal for n k
      apply (cases "k < j")
      subgoal
        apply (drule nonzero_wm_pred_ooo\<tau>)
        apply (subst (asm) not_None_eq)
        apply (erule exE)
        subgoal for \<tau>'
          apply (drule (1) ooolower_ge[of k j])
          apply (subgoal_tac \<open>ooolowertp \<pi> j \<le> j\<close>)
           apply (simp add: add_increasing2 ooo\<tau>_Some_eq_oooupper ooolowertp_not_None)
          using ooolowertp_le by force
        done
      apply (drule spec[of _ k])
      apply (frule nonzero_wm_pred_ooo\<tau>)
      apply (subst (asm) not_None_eq)
      apply (erule exE)
      apply (frule extend_pinput_ooo\<tau>_Some, assumption)
      apply simp
      subgoal for \<tau>'
        apply (rule order_trans)
         apply (erule mp)
        using extend_pinput_wm_pred apply fastforce
        apply (subgoal_tac \<open>j \<le> n\<close>)
         apply (metis (no_types) extend_pinput_ooo\<tau>_Some less_Suc_eq_le nonzero_wm_pred_ooo\<tau> ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper ooolowertp_not_None option.exhaust_sel order_le_less zero_less_Suc)
        by simp
      done
    using ooolowertp_le by force
  done

lemma wm_Until_le_min:
  \<open>wm \<pi> (Until \<alpha> I \<beta>) \<le> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)\<close>
  apply (cases \<open>wm_pred \<pi>\<close>)
  using Inf_UNIV_nat apply force
  apply auto
   apply (rule cInf_lower2[of \<open>ooolowertp \<pi> (wm \<pi> \<alpha>)\<close>])
     apply safe
    apply (metis add_increasing2 enat_ord_simps(1) i0_lb less_zeroE nonzero_wm_pred_ooo\<tau> not_gr0 ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper
      ooolower_ge ooolowertp_not_None option.exhaust_sel order_le_less)
  using ooolowertp_le apply force
  apply (rule cInf_lower2[of \<open>ooolowertp \<pi> (wm \<pi> \<beta>)\<close>])
    apply safe
   apply (metis add_increasing2 enat_ord_simps(1) i0_lb less_zeroE nonzero_wm_pred_ooo\<tau> not_gr0 ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper
      ooolower_ge ooolowertp_not_None option.exhaust_sel order_le_less)
  using ooolowertp_le apply force
  done

lemma extend_pinput_ooomon:
  assumes "extend_pinput input \<pi> = Some \<pi>'"
  shows "ooomon \<pi> v i \<alpha> \<Longrightarrow> ooomon \<pi>' v i \<alpha>"
    "ooomon \<pi>' v i \<alpha> \<Longrightarrow> \<not> ooomon \<pi> v i \<alpha> \<Longrightarrow> i \<ge> wm \<pi> \<alpha>"
  using assms
proof (induct \<alpha> arbitrary: i v)
  case (Pred p ts)
  {
    case 1
    then show ?case by (auto dest: extend_pinput_ooo\<Gamma>)
  next
    case 2
    then show ?case
      unfolding wm.simps ooomon.simps
      apply transfer
      apply (auto simp: Let_def eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq ooo\<Gamma>.abs_eq
    safe_list_update_def nth_append nth_list_update_alt
    split: if_splits pinput.splits)
      done
  }
next
  case (AntiJoin \<alpha>1 \<alpha>2)
  {
    case 1
    with AntiJoin extend_pinput_wm[of input \<pi> \<pi>'] show ?case
      apply auto
      apply (meson linorder_not_less)
      using order_less_le_trans apply blast
      done
  next
    case 2
    with AntiJoin show ?case by (fastforce simp: min_def)
  }
next
  case (Union \<alpha>1 \<alpha>2)
  {
    case 1
    then show ?case
      using extend_pinput_wm[of input \<pi> \<pi>']
      apply auto
      using Union.hyps(1) apply blast
      using Union.hyps(3) by auto
  next
    case 2
    then show ?case
      by (metis Union.hyps(2,4) min_le_iff_disj ooomon.simps(4) wm.simps(4))
  }
next
  case (Since \<alpha> I \<beta>)
  {
    case 1
    then show ?case
      by (smt (verit) Since.hyps(1,3) dual_order.trans
          extend_pinput_ooolower_leq extend_pinput_oooupper_leq
          ooomon.simps(8))
  next
    case 2 
    with Since[where v="v"] show ?case
      apply (auto)
      subgoal for j
        apply (cases "ooomon \<pi> v j \<beta>")
         apply auto
         apply (drule spec)
         apply (drule mp)
          apply assumption
         apply auto
        subgoal for \<tau> \<tau>'
          apply (rule ccontr)
          apply (simp add: not_le)
          by (smt (verit, del_insts) extend_pinput_ooolower_eq
              extend_pinput_oooupper_eq le_trans linorder_not_less
              wm_wm_pred)
        subgoal
          apply (rule ccontr)
          apply (simp add: not_le)
          apply (smt (verit, del_insts) extend_pinput_ooolower_eq
              extend_pinput_oooupper_eq le_trans linorder_not_less
              wm_wm_pred)
          done
        apply (metis greaterThanAtMost_iff linorder_not_le   min.strict_boundedE min_absorb2)
        apply (meson le_trans min.cobounded2)
        done
      done
  }
next
  case (Until \<alpha> I \<beta>)
  {
    case 1
    then show ?case
      by (smt (verit, ccfv_threshold) Until.hyps(1,3) extend_pinput_ooolower_leq
          extend_pinput_oooupper_leq min_absorb2 min_le_iff_disj ooomon.simps(9))
  next
    case 2
    show ?case
    proof (rule ccontr)
      assume not_wm: "\<not> wm \<pi> (Until \<alpha> I \<beta>) \<le> i"
      hence i_less_wm: "i < wm \<pi> (Until \<alpha> I \<beta>)" by simp
      have i_less_pred: "i < wm_pred \<pi>"
        using i_less_wm wm_wm_pred[of \<pi> "Until \<alpha> I \<beta>"] by (meson order_less_le_trans)
      have i_eqs:
        "ooolower \<pi>' i = ooolower \<pi> i"
        "oooupper \<pi>' i = oooupper \<pi> i"
        using assms i_less_pred extend_pinput_ooolower_eq extend_pinput_oooupper_eq by blast+
      let ?X = "{i. \<forall>k. k < wm_pred \<pi> \<and> k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<longrightarrow> oooupper \<pi> i + right I \<ge> the (ooo\<tau> \<pi> k)}"
      have "i < \<Sqinter> ?X" using i_less_wm by simp
      hence "i \<notin> ?X" using order.strict_iff_not wellorder_Inf_le1 by meson
      then obtain k where k:
        "k < wm_pred \<pi>"
        "k \<le> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
        "oooupper \<pi> i + right I < the (ooo\<tau> \<pi> k)"
        by auto
      then obtain tk where tk: "ooo\<tau> \<pi> k = Some tk"
        using nonzero_wm_pred_ooo\<tau> by blast
      have tk': "ooo\<tau> \<pi>' k = Some tk"
        using assms tk extend_pinput_ooo\<tau>_Some by blast
      obtain j where j:
        "j \<ge> i"
        "\<forall>\<tau> \<tau>'. ooolower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi>' i \<longrightarrow> ooolower \<pi>' j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi>' j \<longrightarrow> mem (\<tau>' - \<tau>) I"
        "ooomon \<pi>' v j \<beta>"
        "\<forall>m\<in>{i..<j}. ooomon \<pi>' v m \<alpha>"
        using 2(1) by auto
      have j_less_k: "j < k"
      proof (rule ccontr)
        assume "\<not> j < k"
        hence k_le_j: "k \<le> j" by simp
        have tk_le_lower_j: "tk \<le> ooolower \<pi>' j"
        proof (cases "k < j")
          case True
          with tk' show ?thesis by (metis ooolower_ge)
        next
          case False
          with k_le_j have "k = j" by simp
          with tk' show ?thesis by (simp add: ooo\<tau>_Some_eq_ooolower)
        qed
        have not_mem: "\<not> mem (ooolower \<pi>' j - ooolower \<pi>' i) I"
        proof
          assume mem: "mem (ooolower \<pi>' j - ooolower \<pi>' i) I"
          have lower_i_le_lower_j: "ooolower \<pi>' i \<le> ooolower \<pi>' j"
          proof -
            have "enat (ooolower \<pi>' i) \<le> oooupper \<pi> i"
              using i_eqs(2) ooolower_le_oooupper[of \<pi>' i] by simp
            also have "... \<le> oooupper \<pi> i + right I" by simp
            also have "... < enat tk" using k(3) tk by simp
            also have "... \<le> enat (ooolower \<pi>' j)" using tk_le_lower_j by simp
            finally show ?thesis by simp
          qed
          have "enat (ooolower \<pi>' j - ooolower \<pi>' i) \<le> right I"
            using mem by auto
          with lower_i_le_lower_j have "enat (ooolower \<pi>' j) \<le> enat (ooolower \<pi>' i) + right I"
            by (simp add: enat_flip)
          also have "... \<le> oooupper \<pi> i + right I"
            using i_eqs(2) ooolower_le_oooupper[of \<pi>' i] by simp
          finally have upper: "enat (ooolower \<pi>' j) \<le> oooupper \<pi> i + right I" .
          have "oooupper \<pi> i + right I < enat tk" using k(3) tk by simp
          moreover have "enat tk \<le> enat (ooolower \<pi>' j)" using tk_le_lower_j by simp
          ultimately have "oooupper \<pi> i + right I < enat (ooolower \<pi>' j)" by (meson dual_order.strict_trans1)
          with upper show False by simp
        qed
        have mem: "mem (ooolower \<pi>' j - ooolower \<pi>' i) I"
          using j(2)[rule_format, of "ooolower \<pi>' i" "ooolower \<pi>' j"] ooolower_le_oooupper[of \<pi>' i] ooolower_le_oooupper[of \<pi>' j]
          by blast
        from not_mem mem show False by contradiction
      qed
      have j_less_wm_beta: "j < wm \<pi> \<beta>"
        using j_less_k k(2) by auto
      have beta_old: "ooomon \<pi> v j \<beta>"
      proof (rule ccontr)
        assume "\<not> ooomon \<pi> v j \<beta>"
        from Until.hyps(4)[of v j, OF j(3) this] j_less_wm_beta show False by (simp add: assms)
      qed
      have alpha_old: "\<forall>m\<in>{i..<j}. ooomon \<pi> v m \<alpha>"
      proof
        fix m
        assume m: "m \<in> {i..<j}"
        have m_old': "ooomon \<pi>' v m \<alpha>" using j(4) m by auto
        show "ooomon \<pi> v m \<alpha>"
        proof (rule ccontr)
          assume m_not_old: "\<not> ooomon \<pi> v m \<alpha>"
          have "m < wm \<pi> \<alpha>"
            using m j_less_k k(2) by auto
          from Until.hyps(2)[of v m, OF m_old' m_not_old] this show False by (simp add: assms)
        qed
      qed
      have j_less_pred: "j < wm_pred \<pi>"
        using j_less_k k(1) by auto
      have j_eqs:
        "ooolower \<pi>' j = ooolower \<pi> j"
        "oooupper \<pi>' j = oooupper \<pi> j"
        using assms j_less_pred extend_pinput_ooolower_eq extend_pinput_oooupper_eq by blast+
      have time_old:
        "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
        using j(2) i_eqs j_eqs by simp
      hence "ooomon \<pi> v i (Until \<alpha> I \<beta>)"
        using j(1) beta_old alpha_old by auto
      with 2(2) show False by contradiction
    qed
  }
qed fastforce+

definition shift_fvs :: "nat list \<Rightarrow> nat list" where
  "shift_fvs xs = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) xs)"

lemma shift_fvs_Nil[simp]: "shift_fvs [] = []"
  by (simp add: shift_fvs_def)
lemma shift_fvs_single[simp]: "shift_fvs [x] = (if 0 < x then [x - 1] else [])"
  by (simp add: shift_fvs_def)
lemma shift_fvs_append[simp]: "shift_fvs (xs @ ys) = shift_fvs xs @ shift_fvs ys"
  by (simp add: shift_fvs_def)
lemma shift_fvs_rev[simp]: "shift_fvs (rev xs) = rev (shift_fvs xs)"
  by (simp add: shift_fvs_def rev_map rev_filter)
lemma shift_fvs_concat: "shift_fvs (concat xss) = concat (map shift_fvs xss)"
  apply (simp add: shift_fvs_def filter_concat map_concat o_def)
  by (metis One_nat_def shift_fvs_def)
lemma set_shift_fvs: "set (shift_fvs xs) = (\<lambda>x. x - 1) ` {x \<in> set xs. 0 < x}"
  by (auto simp: shift_fvs_def)
lemma in_set_shift_fvs_pos: "0 < x \<Longrightarrow> ((x - 1) \<in> set (shift_fvs xs)) = (x \<in> set xs)"
  by (auto simp: shift_fvs_def image_iff) (metis Suc_pred)

lemma shift_fvs_insert:
  "shift_fvs (List.insert x xs)
   = (if 0 < x then List.insert (x - 1) (shift_fvs xs) else shift_fvs xs)"
  apply (auto simp: List.insert_def shift_fvs_def in_set_shift_fvs_pos)
  using Suc_pred by fastforce

lemma shift_fvs_union[simp]:
  "shift_fvs (List.union xs ys) = List.union (shift_fvs xs) (shift_fvs ys)"
  apply (induct xs arbitrary: ys)
  apply (simp_all add: List.union_def shift_fvs_insert shift_fvs_def)
  using One_nat_def shift_fvs_def shift_fvs_insert by presburger

lemma shift_fvs_sane_union[simp]:
  "shift_fvs (sane_union xs ys) = sane_union (shift_fvs xs) (shift_fvs ys)"
  by (simp add: sane_union_def)

lemma shift_fvs_remdups: "shift_fvs (remdups xs) = remdups (shift_fvs xs)"
  unfolding shift_fvs_def
  apply (auto simp: remdups_filter[symmetric] map_remdups_inj inj_on_def)
  by (smt (verit) Suc_pred inj_on_def map_remdups_inj mem_Collect_eq set_filter)

lemma shift_fvs_sane_remdups[simp]:
  "shift_fvs (sane_remdups xs) = sane_remdups (shift_fvs xs)"
  by (simp add: sane_remdups_def shift_fvs_remdups)

lemma fvi_trm_Suc: "fvi_trm (Suc b) t = shift_fvs (fvi_trm b t)"
  by (induct t) (auto simp: Suc_le_eq)

lemma fvi_tra_Suc: "fvi_tra (Suc b) \<alpha> = shift_fvs (fvi_tra b \<alpha>)"
  by (induct \<alpha> arbitrary: b)
     (auto simp: fvi_trm_Suc shift_fvs_concat o_def cong: map_cong)

lemma fv_tra_Exists_shift:
  "fv_tra (Exists \<alpha>) = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>))"
  using fvi_tra_Suc[of 0 \<alpha>] by (simp add: fv_tra_def shift_fvs_def)

lemma map_fvi_trm_Suc:
  "map (fvi_trm (Suc b)) ts = map (\<lambda>t. shift_fvs (fvi_trm b t)) ts"
  by (rule map_cong[OF refl]) (simp add: fvi_trm_Suc)

lemma exists_tuple:
  "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (the \<circ> w) (fv_tra \<alpha>))
   = map (the \<circ> (\<lambda>n. w (Suc n))) (fv_tra (Exists \<alpha>))"
proof -
  have "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (the \<circ> w) (fv_tra \<alpha>))
      = map (the \<circ> w) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>))"
      by (simp add: perm_tuple_def comp_def)
  also have "\<dots> = map (the \<circ> (\<lambda>n. w (Suc n))) (fv_tra (Exists \<alpha>))"
    unfolding fv_tra_Exists_shift map_map
    by (intro map_cong[OF refl]) (auto simp: comp_def)
  finally show ?thesis .
qed

lemma card_FV_tra_Exists: "card (FV_tra (Exists \<alpha>)) = length (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
  using distinct_card[OF distinct_fv_tra, of "Exists \<alpha>"] by (simp add: fv_tra_Exists_shift)

lemma find_index_obs_cover:
  assumes wf: "wf_obs_seq obs"
  shows "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs"
proof -
  have il: "find_index_obs tp compare_tp obs < length obs"
    and ins: "inside_tp tp (obs ! find_index_obs tp compare_tp obs)"
    using find_index_obs_inside[OF wf] by auto
  have mem: "obs ! find_index_obs tp compare_tp obs \<in> set obs" using il by simp
  have f: "find (inside_tp tp) obs = Some (obs_cover tp obs)" by (rule wf_obs_seq_find[OF wf])
  have cm: "obs_cover tp obs \<in> set obs" using f by (metis find_Some_iff nth_mem)
  have ci: "inside_tp tp (obs_cover tp obs)" using f by (metis find_Some_iff)
  show ?thesis by (rule cover_entry_unique[OF wf mem cm ins ci])
qed

lemma obs_cover_zero:
  assumes wf: "wf_obs_seq obs"
  shows "obs_cover 0 obs = obs ! 0"
proof -
  have nz: "obs \<noteq> []" using wf by (simp add: wf_obs_seq_def)
  have "obs_start (hd obs) = 0" using wf by (simp add: wf_obs_seq_def)
  hence ins0: "inside_tp 0 (obs ! 0)" using nz by (cases "obs ! 0") (auto simp: hd_conv_nth)
  have mem0: "obs ! 0 \<in> set obs" using nz by auto
  have f: "find (inside_tp 0) obs = Some (obs_cover 0 obs)" by (rule wf_obs_seq_find[OF wf])
  have cm: "obs_cover 0 obs \<in> set obs" using f by (metis find_Some_iff nth_mem)
  have ci: "inside_tp 0 (obs_cover 0 obs)" using f by (metis find_Some_iff)
  show ?thesis by (rule cover_entry_unique[OF wf cm mem0 ci ins0])
qed

lemma insert_mem_preserve:
  assumes wf: "wf_obs_seq obs" and mem: "e \<in> set obs" and ne: "\<not> inside_tp tp e"
  shows "e \<in> set (insert_into_obsseq tp ts obs)"
proof (cases "tp = 0")
  case False show ?thesis by (rule insert_into_obsseq_mem_preserve[OF wf mem ne False])
next
  case True
  have nz: "obs \<noteq> []" using wf by (simp add: wf_obs_seq_def)
  have "obs_start (hd obs) = 0" using wf by (simp add: wf_obs_seq_def)
  hence ins0: "inside_tp 0 (obs ! 0)" using nz by (cases "obs ! 0") (auto simp: hd_conv_nth)
  have ne0: "e \<noteq> obs ! 0" using ne True ins0 by auto
  have e_tl: "e \<in> set (tl obs)" using mem ne0 nz by (metis hd_conv_nth list.collapse set_ConsD)
  have tl_eq: "rev (butlast (rev obs)) = tl obs" by (simp add: butlast_rev)
  show ?thesis
  proof (cases "1 < length obs")
    case llen: True
    show ?thesis using e_tl llen True tl_eq
      unfolding insert_into_obsseq_def Let_def by (auto split: obs.splits)
  next
    case False
    hence "tl obs = []" using nz by (cases obs) auto
    thus ?thesis using e_tl by simp
  qed
qed

lemma insert_frag_lit:
  assumes wf: "wf_obs_seq obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
  shows "Literal tp ts \<in> set (insert_into_obsseq tp ts obs)"
proof (cases "tp = 0")
  case False
  show ?thesis unfolding insert_into_obsseq_def Let_def
    using False by (auto split: obs.splits if_splits)
next
  case True
  have c0: "obs ! 0 = obs_cover tp obs" using obs_cover_zero[OF wf] True by simp
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wf])
  have nl0: "\<And>u. obs ! 0 \<noteq> Literal tp u" using notlit c0 idx by metis
  have nz: "obs \<noteq> []" using wf by (simp add: wf_obs_seq_def)
  have st0: "obs_start (obs ! 0) = 0" using wf nz by (simp add: wf_obs_seq_def hd_conv_nth)
  show ?thesis
  proof (cases "obs ! 0")
    case (Literal a x)
    have "a = 0" using st0 Literal by simp
    thus ?thesis using nl0[of x] Literal True by simp
  next
    case (Interval a x b y)
    thus ?thesis unfolding insert_into_obsseq_def Let_def using True by (auto split: if_splits)
  next
    case (InfInterval a x)
    thus ?thesis unfolding insert_into_obsseq_def Let_def using True by (auto split: if_splits)
  qed
qed

lemma insert_frag_pre:
  assumes wf: "wf_obs_seq obs"
      and cvI: "obs_cover tp obs = Interval a x b y \<and> a < tp \<or> obs_cover tp obs = InfInterval a x \<and> a < tp"
  shows "Interval a x (tp - 1) ts \<in> set (insert_into_obsseq tp ts obs)"
proof -
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wf])
  have tpne: "tp \<noteq> 0" using cvI by auto
  show ?thesis using cvI unfolding insert_into_obsseq_def Let_def idx
    using tpne by (auto split: if_splits)
qed

lemma insert_frag_post_int:
  assumes wf: "wf_obs_seq obs"
      and cvI: "obs_cover tp obs = Interval a x b y" and bgt: "tp < b"
  shows "Interval (tp + 1) ts b y \<in> set (insert_into_obsseq tp ts obs)"
proof -
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wf])
  show ?thesis
  proof (cases "tp = 0")
    case False
    show ?thesis using cvI bgt unfolding insert_into_obsseq_def Let_def idx
      using False by (auto split: if_splits)
  next
    case True
    have c0: "obs ! 0 = Interval a x b y" using obs_cover_zero[OF wf] True cvI by simp
    show ?thesis unfolding insert_into_obsseq_def Let_def
      using True c0 bgt by (auto split: if_splits)
  qed
qed

lemma insert_frag_post_inf:
  assumes wf: "wf_obs_seq obs"
      and cvI: "obs_cover tp obs = InfInterval a x"
  shows "InfInterval (tp + 1) ts \<in> set (insert_into_obsseq tp ts obs)"
proof -
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wf])
  show ?thesis
  proof (cases "tp = 0")
    case False
    show ?thesis using cvI unfolding insert_into_obsseq_def Let_def idx
      using False by (auto split: if_splits)
  next
    case True
    have c0: "obs ! 0 = InfInterval a x" using obs_cover_zero[OF wf] True cvI by simp
    show ?thesis unfolding insert_into_obsseq_def Let_def
      using True c0 by (auto split: if_splits)
  qed
qed

lemma insert_cover_at:
  assumes wf: "wf_obs_seq obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "find (inside_tp tp) (insert_into_obsseq tp ts obs) = Some (Literal tp ts)"
proof -
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)" by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have mem: "Literal tp ts \<in> set (insert_into_obsseq tp ts obs)" by (rule insert_frag_lit[OF wf notlit])
  have ins: "inside_tp tp (Literal tp ts)" by simp
  have "obs_cover tp (insert_into_obsseq tp ts obs) = Literal tp ts"
    by (rule cover_entry_unique[OF wf' obs_cover_mem_inside(1)[OF wf'] mem obs_cover_mem_inside(2)[OF wf'] ins])
  thus ?thesis using wf_obs_seq_find[OF wf'] by simp
qed

lemma insert_cover_preserve:
  assumes wf: "wf_obs_seq obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and nk: "\<not> inside_tp k (obs_cover tp obs)"
  shows "find (inside_tp k) (insert_into_obsseq tp ts obs) = find (inside_tp k) obs"
proof -
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)" by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  let ?e = "obs_cover k obs"
  have em: "?e \<in> set obs" and ei: "inside_tp k ?e" using obs_cover_mem_inside[OF wf] by auto
  have netp: "\<not> inside_tp tp ?e"
  proof
    assume "inside_tp tp ?e"
    hence "?e = obs_cover tp obs"
      by (rule cover_entry_unique[OF wf em obs_cover_mem_inside(1)[OF wf] _ obs_cover_mem_inside(2)[OF wf]])
    thus False using nk ei by simp
  qed
  have mem': "?e \<in> set (insert_into_obsseq tp ts obs)" by (rule insert_mem_preserve[OF wf em netp])
  have "obs_cover k (insert_into_obsseq tp ts obs) = ?e"
    by (rule cover_entry_unique[OF wf' obs_cover_mem_inside(1)[OF wf'] mem' obs_cover_mem_inside(2)[OF wf'] ei])
  thus ?thesis using wf_obs_seq_find[OF wf'] wf_obs_seq_find[OF wf] by simp
qed

lemma insert_cover_inside_lt:
  assumes wf: "wf_obs_seq obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and ik: "inside_tp k (obs_cover tp obs)" and klt: "k < tp"
  shows "find (inside_tp k) (insert_into_obsseq tp ts obs)
         = Some (Interval (obs_start (obs_cover tp obs)) (fst (to_ts_range (obs_cover tp obs))) (tp - 1) ts)"
proof -
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)" by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wf])
  have cvtp: "inside_tp tp (obs_cover tp obs)" by (rule obs_cover_mem_inside(2)[OF wf])
  have notlitcv: "\<And>u. obs_cover tp obs \<noteq> Literal tp u" using notlit idx by metis
  show ?thesis
  proof (cases "obs_cover tp obs")
    case (Literal m u)
    have "m = tp" using cvtp Literal by simp
    thus ?thesis using notlitcv[of u] Literal by simp
  next
    case (Interval a x b y)
    have ak: "a \<le> k" using ik Interval by simp
    hence alt: "a < tp" using klt by simp
    have frag: "Interval a x (tp - 1) ts \<in> set (insert_into_obsseq tp ts obs)"
      using insert_frag_pre[OF wf] Interval alt by simp
    have insf: "inside_tp k (Interval a x (tp - 1) ts)" using ak klt by simp
    have "obs_cover k (insert_into_obsseq tp ts obs) = Interval a x (tp - 1) ts"
      by (rule cover_entry_unique[OF wf' obs_cover_mem_inside(1)[OF wf'] frag obs_cover_mem_inside(2)[OF wf'] insf])
    thus ?thesis using wf_obs_seq_find[OF wf'] Interval by simp
  next
    case (InfInterval a x)
    have ak: "a \<le> k" using ik InfInterval by simp
    hence alt: "a < tp" using klt by simp
    have frag: "Interval a x (tp - 1) ts \<in> set (insert_into_obsseq tp ts obs)"
      using insert_frag_pre[OF wf] InfInterval alt by simp
    have insf: "inside_tp k (Interval a x (tp - 1) ts)" using ak klt by simp
    have "obs_cover k (insert_into_obsseq tp ts obs) = Interval a x (tp - 1) ts"
      by (rule cover_entry_unique[OF wf' obs_cover_mem_inside(1)[OF wf'] frag obs_cover_mem_inside(2)[OF wf'] insf])
    thus ?thesis using wf_obs_seq_find[OF wf'] InfInterval by simp
  qed
qed

lemma insert_cover_inside_gt:
  assumes wf: "wf_obs_seq obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and ik: "inside_tp k (obs_cover tp obs)" and kgt: "tp < k"
  shows "approximate_ts k (insert_into_obsseq tp ts obs) = (ts, snd (to_ts_range (obs_cover tp obs)))
       \<and> (\<forall>u. find (inside_tp k) (insert_into_obsseq tp ts obs) \<noteq> Some (Literal k u))"
proof -
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)" by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wf])
  have cvtp: "inside_tp tp (obs_cover tp obs)" by (rule obs_cover_mem_inside(2)[OF wf])
  have notlitcv: "\<And>u. obs_cover tp obs \<noteq> Literal tp u" using notlit idx by metis
  show ?thesis
  proof (cases "obs_cover tp obs")
    case (Literal m u)
    have "m = tp" using cvtp Literal by simp
    thus ?thesis using notlitcv[of u] Literal by simp
  next
    case (Interval a x b y)
    have kb: "k \<le> b" using ik Interval by simp
    hence bgt: "tp < b" using kgt by simp
    have frag: "Interval (tp + 1) ts b y \<in> set (insert_into_obsseq tp ts obs)"
      using insert_frag_post_int[OF wf] Interval bgt by simp
    have insf: "inside_tp k (Interval (tp + 1) ts b y)" using kgt kb by simp
    have cv': "obs_cover k (insert_into_obsseq tp ts obs) = Interval (tp + 1) ts b y"
      by (rule cover_entry_unique[OF wf' obs_cover_mem_inside(1)[OF wf'] frag obs_cover_mem_inside(2)[OF wf'] insf])
    have fnd: "find (inside_tp k) (insert_into_obsseq tp ts obs) = Some (Interval (tp + 1) ts b y)"
      using wf_obs_seq_find[OF wf'] cv' by simp
    have ap: "approximate_ts k (insert_into_obsseq tp ts obs) = to_ts_range (obs_cover k (insert_into_obsseq tp ts obs))"
      by (rule approximate_ts_cover[OF wf' obs_cover_mem_inside(2)[OF wf'] obs_cover_mem_inside(1)[OF wf']])
    show ?thesis using ap cv' fnd Interval by simp
  next
    case (InfInterval a x)
    have frag: "InfInterval (tp + 1) ts \<in> set (insert_into_obsseq tp ts obs)"
      using insert_frag_post_inf[OF wf] InfInterval by simp
    have insf: "inside_tp k (InfInterval (tp + 1) ts)" using kgt by simp
    have cv': "obs_cover k (insert_into_obsseq tp ts obs) = InfInterval (tp + 1) ts"
      by (rule cover_entry_unique[OF wf' obs_cover_mem_inside(1)[OF wf'] frag obs_cover_mem_inside(2)[OF wf'] insf])
    have fnd: "find (inside_tp k) (insert_into_obsseq tp ts obs) = Some (InfInterval (tp + 1) ts)"
      using wf_obs_seq_find[OF wf'] cv' by simp
    have ap: "approximate_ts k (insert_into_obsseq tp ts obs) = to_ts_range (obs_cover k (insert_into_obsseq tp ts obs))"
      by (rule approximate_ts_cover[OF wf' obs_cover_mem_inside(2)[OF wf'] obs_cover_mem_inside(1)[OF wf']])
    show ?thesis using ap cv' fnd InfInterval by simp
  qed
qed

lemma cover_order:
  assumes wf: "wf_obs_seq obs" and mn: "m < n" and nin: "\<not> inside_tp n (obs_cover m obs)"
  shows "snd (to_ts_range (obs_cover m obs)) \<le> enat (fst (to_ts_range (obs_cover n obs)))"
proof -
  let ?cm = "obs_cover m obs" and ?cn = "obs_cover n obs"
  have cmm: "?cm \<in> set obs" and cmi: "inside_tp m ?cm" using obs_cover_mem_inside[OF wf] by auto
  have cnm: "?cn \<in> set obs" and cni: "inside_tp n ?cn" using obs_cover_mem_inside[OF wf] by auto
  obtain i where i: "i < length obs" "obs ! i = ?cm" using cmm by (metis in_set_conv_nth)
  obtain j where j: "j < length obs" "obs ! j = ?cn" using cnm by (metis in_set_conv_nth)
  have srt: "obs_sorted obs" and wfo: "list_all wf_obs obs" using wf by (simp_all add: wf_obs_seq_def)
  have ij: "i < j"
  proof (rule ccontr)
    assume "\<not> i < j"
    then consider (eq) "i = j" | (gt) "j < i" by linarith
    thus False
    proof cases
      case eq
      hence "?cm = ?cn" using i j by simp
      thus False using nin cni by simp
    next
      case gt
      have gap: "obs_end (obs ! j) < obs_start (obs ! i)" by (rule entry_gap[OF wf gt i(1)])
      have ninf: "\<not> is_Inf (obs ! j)" using not_last_not_Inf[OF wf] gt i(1) by simp
      have "n \<le> obs_end ?cn" using cni ninf j(2) by (cases "obs_cover n obs") auto
      moreover have "obs_start ?cm \<le> m" using cmi by (cases "obs_cover m obs") auto
      ultimately show False using gap i j mn by simp
    qed
  qed
  have sij: "Suc i \<le> j" using ij by simp
  have step: "obs_lt (obs ! i) (obs ! Suc i)" by (rule obs_sorted_nth[OF srt]) (use sij j(1) in simp)
  have a: "snd (to_ts_range (obs ! i)) \<le> enat (fst (to_ts_range (obs ! Suc i)))"
    using step by (simp add: obs_lt_alt)
  have b: "fst (to_ts_range (obs ! Suc i)) \<le> fst (to_ts_range (obs ! j))"
    using to_ts_mono_idx[OF srt wfo sij j(1)] by simp
  show ?thesis using a b i j by (metis enat_ord_simps(1) order_trans)
qed

lemma oooTsInterval_cong:
  assumes tau: "\<And>k. ooo\<tau> \<pi>' k = ooo\<tau> \<pi> k"
  shows "oooTsInterval \<pi>' j = oooTsInterval \<pi> j"
proof -
  have lo: "ooolower \<pi>' j = ooolower \<pi> j"
    unfolding ooolower_def using tau by (simp cong: image_cong)
  have seteq: "Option.these (ooo\<tau> \<pi>' ` {x. j \<le> x \<and> x < ooolength \<pi>'}) = Option.these (ooo\<tau> \<pi> ` {x. j \<le> x \<and> x < ooolength \<pi>})"
  proof (intro equalityI subsetI)
    fix u assume "u \<in> Option.these (ooo\<tau> \<pi>' ` {x. j \<le> x \<and> x < ooolength \<pi>'})"
    then obtain x where x: "j \<le> x" "x < ooolength \<pi>'" "ooo\<tau> \<pi>' x = Some u" by (auto simp: Option.these_def)
    have "ooo\<tau> \<pi> x = Some u" using x(3) tau by simp
    moreover have "x < ooolength \<pi>" using calculation ooo\<tau>_beyond by (metis linorder_not_less option.distinct(1))
    ultimately show "u \<in> Option.these (ooo\<tau> \<pi> ` {x. j \<le> x \<and> x < ooolength \<pi>})" using x(1) by (auto simp: Option.these_def image_iff)
  next
    fix u assume "u \<in> Option.these (ooo\<tau> \<pi> ` {x. j \<le> x \<and> x < ooolength \<pi>})"
    then obtain x where x: "j \<le> x" "x < ooolength \<pi>" "ooo\<tau> \<pi> x = Some u" by (auto simp: Option.these_def)
    have "ooo\<tau> \<pi>' x = Some u" using x(3) tau by simp
    moreover have "x < ooolength \<pi>'" using calculation ooo\<tau>_beyond by (metis linorder_not_less option.distinct(1))
    ultimately show "u \<in> Option.these (ooo\<tau> \<pi>' ` {x. j \<le> x \<and> x < ooolength \<pi>'})" using x(1) by (auto simp: Option.these_def image_iff)
  qed
  have up: "oooupper \<pi>' j = oooupper \<pi> j" unfolding oooupper_def seteq ..
  show ?thesis unfolding oooTsInterval_def lo up ..
qed

lemma wf_since_imp_obs_reflects:
  "wf_since \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow> obs_reflects_trace \<pi> obs"
  unfolding wf_since_def obs_reflects_trace_def by blast

lemma obs_reflects_cong:
  assumes refl: "obs_reflects_trace \<pi> obs" and tau: "\<And>k. ooo\<tau> \<pi>' k = ooo\<tau> \<pi> k"
  shows "obs_reflects_trace \<pi>' obs"
  using refl oooTsInterval_cong[OF tau] unfolding obs_reflects_trace_def 
  by (metis tau)

lemma obs_reflects_Val:
  "obs_reflects_trace \<pi> obs \<Longrightarrow> extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>' \<Longrightarrow> obs_reflects_trace \<pi>' obs"
  by (erule obs_reflects_cong) (rule extend_pinput_Val_ooo\<tau>')

lemma obs_reflects_Adv:
  "obs_reflects_trace \<pi> obs \<Longrightarrow> extend_pinput (pinput.Adv j) \<pi> = Some \<pi>' \<Longrightarrow> obs_reflects_trace \<pi>' obs"
  by (erule obs_reflects_cong) (rule extend_pinput_Adv_ooo\<tau>')

lemma obs_reflects_TS_conditions:
  assumes refl: "obs_reflects_trace \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_pinput (pinput.TS tp t) \<pi> = Some \<pi>'"
  shows "(\<forall>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u)
       \<and> fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t
       \<and> enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
proof -
  have B: "\<And>k u. find (inside_tp k) obs = Some (Literal k u) \<Longrightarrow> ooo\<tau> \<pi> k = Some u"
    and C: "\<And>k. approximate_ts k obs = oooTsInterval \<pi> k"
    using refl unfolding obs_reflects_trace_def by blast+
  have vnone: "ooo\<tau> \<pi> tp = None" and vlo: "ooolower \<pi> tp \<le> t" and vhi: "enat t \<le> oooupper \<pi> tp"
    using extend_pinput_TS_validD[OF ext] by blast+
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wfobs])
  have cvm: "obs_cover tp obs \<in> set obs" and cvi: "inside_tp tp (obs_cover tp obs)"
    using obs_cover_mem_inside[OF wfobs] by auto
  have cvr: "to_ts_range (obs_cover tp obs) = (ooolower \<pi> tp, oooupper \<pi> tp)"
    using approximate_ts_cover[OF wfobs cvi cvm] C[of tp] by (simp add: oooTsInterval_def)
  have notlit: "\<forall>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
  proof (intro allI notI)
    fix u assume "obs ! (find_index_obs tp compare_tp obs) = Literal tp u"
    hence "obs_cover tp obs = Literal tp u" using idx by simp
    hence "find (inside_tp tp) obs = Some (Literal tp u)" using wf_obs_seq_find[OF wfobs] by simp
    hence "ooo\<tau> \<pi> tp = Some u" by (rule B)
    thus False using vnone by simp
  qed
  have tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t" using idx cvr vlo by simp
  have tshi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))" using idx cvr vhi by simp
  show ?thesis using notlit tslo tshi by blast
qed

lemma obs_reflects_TS:
  assumes refl: "obs_reflects_trace \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_pinput (pinput.TS tp t) \<pi> = Some \<pi>'"
  shows "obs_reflects_trace \<pi>' (insert_into_obsseq tp t obs)"
proof -
  let ?cv = "obs_cover tp obs"
  let ?obs' = "insert_into_obsseq tp t obs"
  have A: "\<And>k u. ooo\<tau> \<pi> k = Some u \<Longrightarrow> find (inside_tp k) obs = Some (Literal k u)"
    and B: "\<And>k u. find (inside_tp k) obs = Some (Literal k u) \<Longrightarrow> ooo\<tau> \<pi> k = Some u"
    and C: "\<And>k. approximate_ts k obs = oooTsInterval \<pi> k"
    using refl unfolding obs_reflects_trace_def by blast+
  have vnone: "ooo\<tau> \<pi> tp = None" and vlo: "ooolower \<pi> tp \<le> t" and vhi: "enat t \<le> oooupper \<pi> tp"
    using extend_pinput_TS_validD[OF ext] by blast+
  have nl: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    using obs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have idx: "obs ! (find_index_obs tp compare_tp obs) = ?cv" by (rule find_index_obs_cover[OF wfobs])
  have cvm: "?cv \<in> set obs" and cvi: "inside_tp tp ?cv" using obs_cover_mem_inside[OF wfobs] by auto
  have cvr: "to_ts_range ?cv = (ooolower \<pi> tp, oooupper \<pi> tp)"
    using approximate_ts_cover[OF wfobs cvi cvm] C[of tp] by (simp add: oooTsInterval_def)
  have tau: "\<And>m. ooo\<tau> \<pi>' m = (if m = tp then Some t else ooo\<tau> \<pi> m)" using extend_pinput_TS_ooo\<tau>'[OF ext] .
  have wlo: "\<And>m. ooolower \<pi>' m = (if tp \<le> m then max (ooolower \<pi> m) t else ooolower \<pi> m)"
    using extend_TS_ooolower[OF ext] .
  have wup: "\<And>m. oooupper \<pi>' m = (if m \<le> tp then min (oooupper \<pi> m) (enat t) else oooupper \<pi> m)"
    using extend_TS_oooupper[OF ext] .
  have A': "\<And>k u. ooo\<tau> \<pi>' k = Some u \<Longrightarrow> find (inside_tp k) ?obs' = Some (Literal k u)"
  proof -
    fix k u assume ku: "ooo\<tau> \<pi>' k = Some u"
    show "find (inside_tp k) ?obs' = Some (Literal k u)"
    proof (cases "k = tp")
      case True
      have "u = t" using ku tau True by simp
      thus ?thesis using insert_cover_at[OF wfobs nl lo hi] True by simp
    next
      case False
      have old: "ooo\<tau> \<pi> k = Some u" using ku tau False by simp
      have fk: "find (inside_tp k) obs = Some (Literal k u)" by (rule A[OF old])
      have memk: "Literal k u \<in> set obs" using fk by (metis find_Some_iff nth_mem)
      have nik: "\<not> inside_tp k ?cv"
      proof
        assume "inside_tp k ?cv"
        hence "Literal k u = ?cv" by (intro cover_entry_unique[OF wfobs memk cvm]) simp_all
        hence "inside_tp tp (Literal k u)" using cvi by simp
        thus False using False by simp
      qed
      show ?thesis using insert_cover_preserve[OF wfobs nl lo hi nik] fk by simp
    qed
  qed
  have B': "\<And>k u. find (inside_tp k) ?obs' = Some (Literal k u) \<Longrightarrow> ooo\<tau> \<pi>' k = Some u"
  proof -
    fix k u assume F: "find (inside_tp k) ?obs' = Some (Literal k u)"
    show "ooo\<tau> \<pi>' k = Some u"
    proof (cases "k = tp")
      case True
      have "Some (Literal tp t) = Some (Literal k u)" using insert_cover_at[OF wfobs nl lo hi] F True by simp
      thus ?thesis using tau True by simp
    next
      case False
      show ?thesis
      proof (cases "inside_tp k ?cv")
        case ik: True
        show ?thesis
        proof (cases "k < tp")
          case True
          have "find (inside_tp k) ?obs' = Some (Interval (obs_start ?cv) (fst (to_ts_range ?cv)) (tp - 1) t)"
            by (rule insert_cover_inside_lt[OF wfobs nl lo hi ik True])
          thus ?thesis using F by simp
        next
          case fls: False
          have kgt: "tp < k" using fls False by simp
          have "\<forall>u'. find (inside_tp k) ?obs' \<noteq> Some (Literal k u')"
            using insert_cover_inside_gt[OF wfobs nl lo hi ik kgt] by blast
          thus ?thesis using F by blast
        qed
      next
        case nik: False
        have "find (inside_tp k) obs = Some (Literal k u)"
          using insert_cover_preserve[OF wfobs nl lo hi nik] F by simp
        hence "ooo\<tau> \<pi> k = Some u" by (rule B)
        thus ?thesis using tau False by simp
      qed
    qed
  qed
  have C': "\<And>k. approximate_ts k ?obs' = oooTsInterval \<pi>' k"
  proof -
    fix k
    show "approximate_ts k ?obs' = oooTsInterval \<pi>' k"
    proof (cases "k = tp")
      case True
      have "find (inside_tp tp) ?obs' = Some (Literal tp t)" by (rule insert_cover_at[OF wfobs nl lo hi])
      hence l: "approximate_ts tp ?obs' = (t, enat t)"
        by (simp add: approximate_ts_def del: inside_tp.simps)
      have rlo: "ooolower \<pi>' tp = t" using wlo[of tp] vlo by (simp add: max_absorb2)
      have rup: "oooupper \<pi>' tp = enat t" using wup[of tp] vhi by (simp add: min_absorb2)
      have r: "oooTsInterval \<pi>' tp = (t, enat t)" unfolding oooTsInterval_def rlo rup ..
      show ?thesis using l r True by simp
    next
      case kne: False
      show ?thesis
      proof (cases "inside_tp k ?cv")
        case ik: True
        have samewin: "ooolower \<pi> k = ooolower \<pi> tp \<and> oooupper \<pi> k = oooupper \<pi> tp"
          using approximate_ts_cover[OF wfobs ik cvm] C[of k] cvr by (simp add: oooTsInterval_def)
        show ?thesis
        proof (cases "k < tp")
          case True
          have "find (inside_tp k) ?obs' = Some (Interval (obs_start ?cv) (fst (to_ts_range ?cv)) (tp - 1) t)"
            by (rule insert_cover_inside_lt[OF wfobs nl lo hi ik True])
          hence l: "approximate_ts k ?obs' = (fst (to_ts_range ?cv), enat t)" by (simp add: approximate_ts_def del: inside_tp.simps)
          have lo'': "ooolower \<pi>' k = ooolower \<pi> k" using wlo True by simp
          have kle: "k \<le> tp" using True by simp
          have up'': "oooupper \<pi>' k = enat t"
            using wup[of k] kle samewin vhi by (simp add: min_absorb2)
          show ?thesis using l lo'' up'' samewin cvr by (simp add: oooTsInterval_def)
        next
          case fls: False
          have kgt: "tp < k" using fls kne by simp
          have l: "approximate_ts k ?obs' = (t, snd (to_ts_range ?cv))"
            using insert_cover_inside_gt[OF wfobs nl lo hi ik kgt] by blast
          have kge: "tp \<le> k" using kgt by simp
          have lo'': "ooolower \<pi>' k = t"
            using wlo[of k] kge samewin vlo by (simp add: max_absorb2)
          have up'': "oooupper \<pi>' k = oooupper \<pi> k" using wup kgt by simp
          show ?thesis using l lo'' up'' samewin cvr by (simp add: oooTsInterval_def)
        qed
      next
        case nik: False
        have same: "approximate_ts k ?obs' = approximate_ts k obs"
          using insert_cover_preserve[OF wfobs nl lo hi nik] by (simp add: approximate_ts_def del: inside_tp.simps)
        let ?ck = "obs_cover k obs"
        have ckm: "?ck \<in> set obs" and cki: "inside_tp k ?ck" using obs_cover_mem_inside[OF wfobs] by auto
        have ckr: "to_ts_range ?ck = (ooolower \<pi> k, oooupper \<pi> k)"
          using approximate_ts_cover[OF wfobs cki ckm] C[of k] by (simp add: oooTsInterval_def)
        have nitp: "\<not> inside_tp tp ?ck"
        proof
          assume "inside_tp tp ?ck"
          hence "?ck = ?cv" by (intro cover_entry_unique[OF wfobs ckm cvm _ cvi])
          thus False using nik cki by simp
        qed
        from nik consider (before) "k < obs_start ?cv" | (after) "\<not> is_Inf ?cv \<and> obs_end ?cv < k"
          by (cases "obs_cover tp obs") (auto simp: nat_neq_iff)
        thus "approximate_ts k ?obs' = oooTsInterval \<pi>' k"
        proof cases
          case before
          have klt: "k < tp" using before cvi by (cases "obs_cover tp obs") auto
          have ord: "snd (to_ts_range ?ck) \<le> enat (fst (to_ts_range ?cv))"
            by (rule cover_order[OF wfobs klt nitp])
          have uple: "oooupper \<pi> k \<le> enat t" using ord ckr cvr vlo
            by simp (metis enat_ord_simps(1) order_trans)
          have kle2: "k \<le> tp" using klt by simp
          have up'': "oooupper \<pi>' k = oooupper \<pi> k"
            using wup[of k] kle2 uple by (simp add: min_absorb1)
          have lo'': "ooolower \<pi>' k = ooolower \<pi> k" using wlo klt by simp
          show ?thesis using same C[of k] lo'' up'' by (simp add: oooTsInterval_def)
        next
          case after
          have kgt: "tp < k" using after cvi by (cases "obs_cover tp obs") auto
          have ord: "snd (to_ts_range ?cv) \<le> enat (fst (to_ts_range ?ck))"
            by (rule cover_order[OF wfobs kgt nik])
          have tge: "t \<le> ooolower \<pi> k" using ord ckr cvr vhi
            by simp (metis enat_ord_simps(1) order_trans)
          have kge2: "tp \<le> k" using kgt by simp
          have lo'': "ooolower \<pi>' k = ooolower \<pi> k"
            using wlo[of k] kge2 tge by (simp add: max_absorb1)
          have up'': "oooupper \<pi>' k = oooupper \<pi> k" using wup kgt by simp
          show ?thesis using same C[of k] lo'' up'' by (simp add: oooTsInterval_def)
        qed
      qed
    qed
  qed
  show ?thesis unfolding obs_reflects_trace_def
    using A' B' C' by blast
qed

lemma obs_reflects_compl:
  assumes refl: "obs_reflects_trace \<pi> obs" and W: "W \<le> wm_pred \<pi>"
  shows "\<forall>p < W. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
proof (intro allI impI)
  fix p assume "p < W"
  hence "p < wm_pred \<pi>" using W by simp
  hence "ooo\<tau> \<pi> p \<noteq> None" by (rule nonzero_wm_pred_ooo\<tau>)
  then obtain t where "ooo\<tau> \<pi> p = Some t" by auto
  thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)"
    using refl unfolding obs_reflects_trace_def by blast
qed

lemma valid_ts_no_ts_batch:
  assumes refl: "obs_reflects_trace \<pi> obs"
  shows "(\<And>k i. input.Adv k i \<in> set is \<Longrightarrow> i \<le> wm_pred \<pi>) \<Longrightarrow>
         (\<And>tp ts. input.TS tp ts \<notin> set is) \<Longrightarrow> valid_ts f obs is"
proof (induct "is" arbitrary: f)
  case Nil show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases x)
    case (Val k i v)
    have "valid_ts f obs xs" by (rule Cons.hyps) (use Cons.prems in auto)
    thus ?thesis unfolding Val by simp
  next
    case (Adv k i)
    have "i \<le> wm_pred \<pi>" using Cons.prems(1)[of k i] Adv by simp
    hence lit: "\<forall>p < i. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      by (rule obs_reflects_compl[OF refl])
    have rest: "valid_ts (f(k := i)) obs xs" by (rule Cons.hyps) (use Cons.prems in auto)
    show ?thesis unfolding Adv using lit rest by simp
  next
    case (TS tp ts)
    thus ?thesis using Cons.prems(2)[of tp ts] by simp
  qed
qed

lemma since_valid_ts_discharge:
  assumes refl: "obs_reflects_trace \<pi> obs"
      and wfobs: "wf_obs_seq obs"
      and ext: "extend_pinput input \<pi> = Some \<pi>'"
      and adv: "\<And>k i. input.Adv k i \<in> set batch \<Longrightarrow> i \<le> wm_pred \<pi>'"
      and nots: "\<And>tp ts. input.TS tp ts \<notin> set batch"
      and fwm: "min (f 1) (f 2) \<le> wm_pred \<pi>"
  shows "valid_ts f obs (ii input @ batch)"
proof (cases input)
  case (Val p i v)
  have refl': "obs_reflects_trace \<pi>' obs" using obs_reflects_Val[OF refl] ext Val by simp
  show ?thesis unfolding Val using valid_ts_no_ts_batch[OF refl' adv nots] by simp
next
  case (Adv i)
  have refl': "obs_reflects_trace \<pi>' obs" using obs_reflects_Adv[OF refl] ext Adv by simp
  show ?thesis unfolding Adv using valid_ts_no_ts_batch[OF refl' adv nots] by simp
next
  case (TS tp t)
  have extTS: "extend_pinput (pinput.TS tp t) \<pi> = Some \<pi>'" using ext TS by simp
  have conds: "(\<forall>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u)
       \<and> fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t
       \<and> enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    by (rule obs_reflects_TS_conditions[OF refl wfobs extTS])
  have wmtp: "wm_pred \<pi> \<le> tp" using extend_pinput_TS_validD[OF extTS] by blast
  have mintp: "min (f 1) (f 2) \<le> tp" using fwm wmtp by simp
  have refl': "obs_reflects_trace \<pi>' (insert_into_obsseq tp t obs)"
    by (rule obs_reflects_TS[OF refl wfobs extTS])
  have rest: "valid_ts f (insert_into_obsseq tp t obs) batch"
    by (rule valid_ts_no_ts_batch[OF refl' adv nots])
  show ?thesis unfolding TS using mintp conds rest by simp
qed

text \<open>The spec-side anchor: under the obs\<leftrightarrow>\<pi> reflection, @{const tp_qualifies} is EQUIVALENT to the
  \<forall>-pairs window condition of @{const ooomon}'s Since clause.\<close>
text \<open>THE Since bridge: under the obs-reflection invariant, the ooomon verdicts of Since are exactly
  the (output-normalized) anchored beta-alpha sequences qualified by @{const tp_qualifies}.\<close>
lemma oooverdicts_Since_qualifies:
  assumes refl: "obs_reflects_trace \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "oooverdicts \<pi> (Since \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
proof -
  have setsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) = set (fv_tra \<beta>)"
    using fv by (auto simp: sane_union_def)
  have set\<alpha>\<beta>: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra \<beta>)" using fv by simp
  have subsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) \<subseteq> set (fv_tra \<beta>)" using setsu by simp
  have fvS: "fv_tra (Since \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: fv_tra_def)
  show ?thesis
  proof (intro equalityI subsetI)
    fix x assume "x \<in> oooverdicts \<pi> (Since \<alpha> I \<beta>)"
    then obtain w i where xeq: "x = (map (the \<circ> w) (fv_tra (Since \<alpha> I \<beta>)), i)"
      and mon: "ooomon \<pi> w i (Since \<alpha> I \<beta>)" and dm: "FV_tra (Since \<alpha> I \<beta>) \<subseteq> dom w"
      unfolding oooverdicts_def by blast
    have dm\<beta>: "FV_tra \<beta> \<subseteq> dom w" and dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w" using dm fv by auto
    from mon obtain j where ji: "j \<le> i"
      and win: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow>
                 ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
      and mon\<beta>: "ooomon \<pi> w j \<beta>" and chain: "\<forall>k \<in> {j <.. i}. ooomon \<pi> w k \<alpha>" by auto
    define v where "v = map (the \<circ> w) (fv_tra \<beta>)"
    have v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>" unfolding oooverdicts_def v_def using mon\<beta> dm\<beta> by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w) (fv_tra \<alpha>)"
      unfolding v_def by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chain': "\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {j+1..<i+1}"
      hence "ooomon \<pi> w k \<alpha>" using chain by auto
      thus "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
        unfolding permv oooverdicts_def using dm\<alpha> by blast
    qed
    have q: "tp_qualifies I obs j i" using tp_qualifies_window[OF refl] win by blast
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (the \<circ> w) (fv_tra (Since \<alpha> I \<beta>))"
      unfolding v_def fvS by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
      unfolding xeq using ji v\<beta> chain' q permu by (auto intro!: image_eqI[of _ _ "(v, i)"])
  next
    fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
    then obtain v i j where xeq: "x = (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)"
      and ji: "j \<le> i" and v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>"
      and chain: "\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
      and q: "tp_qualifies I obs j i" by auto
    from v\<beta> obtain w' where veq: "v = map (the \<circ> w') (fv_tra \<beta>)"
      and mon\<beta>: "ooomon \<pi> w' j \<beta>" and dm\<beta>: "FV_tra \<beta> \<subseteq> dom w'"
      unfolding oooverdicts_def by blast
    have dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w'" using dm\<beta> fv by auto
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w') (fv_tra \<alpha>)"
      unfolding veq by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chainw: "\<forall>k \<in> {j <.. i}. ooomon \<pi> w' k \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {j <.. i}"
      hence "(map (the \<circ> w') (fv_tra \<alpha>), k) \<in> oooverdicts \<pi> \<alpha>" using chain permv by auto
      then obtain wk where tup: "map (the \<circ> wk) (fv_tra \<alpha>) = map (the \<circ> w') (fv_tra \<alpha>)"
        and monk: "ooomon \<pi> wk k \<alpha>" and dmk: "FV_tra \<alpha> \<subseteq> dom wk"
        unfolding oooverdicts_def by force
      have agree: "\<forall>y \<in> FV_tra \<alpha>. wk y = w' y"
      proof
        fix y assume yin: "y \<in> FV_tra \<alpha>"
        hence ymem: "y \<in> set (fv_tra \<alpha>)" by simp
        have "the (wk y) = the (w' y)" using tup ymem by (auto simp: map_eq_conv)
        moreover obtain a where "wk y = Some a" using dmk yin by blast
        moreover obtain b where "w' y = Some b" using dm\<alpha> yin by blast
        ultimately show "wk y = w' y" by simp
      qed
      show "ooomon \<pi> w' k \<alpha>" using monk ooomon_cong[OF agree] by blast
    qed
    have win: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow>
                 ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
      using tp_qualifies_window[OF refl] q by blast
    have mon: "ooomon \<pi> w' i (Since \<alpha> I \<beta>)" using ji win mon\<beta> chainw by auto
    have dmS: "FV_tra (Since \<alpha> I \<beta>) \<subseteq> dom w'" using dm\<beta> fv by auto
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (the \<circ> w') (fv_tra (Since \<alpha> I \<beta>))"
      unfolding veq fvS by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> oooverdicts \<pi> (Since \<alpha> I \<beta>)"
      unfolding xeq permu oooverdicts_def using mon dmS by blast
  qed
qed

text \<open>obs\<leftrightarrow>\<pi> timestamp link (the invariant @{const wf_since} currently lacks): every KNOWN trace timestamp
  @{term \<open>ooo\<tau> \<pi> k = Some t\<close>} is recorded in obs as @{term \<open>Literal k t\<close>}.  This is the foundation for discharging
  @{thm since_op_steps}'s completeness premise (5) and the Adv-cases of its @{const valid_ts} premise (3).\<close>
definition obs_known_lit where
  "obs_known_lit \<pi> obs \<longleftrightarrow> (\<forall>k t. ooo\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t))"

lemma obs_known_lit_compl:
  assumes "obs_known_lit \<pi> obs"
  shows "\<forall>p < wm_pred \<pi>. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
proof (intro allI impI)
  fix p assume "p < wm_pred \<pi>"
  then have "ooo\<tau> \<pi> p \<noteq> None" by (rule nonzero_wm_pred_ooo\<tau>)
  then obtain t where "ooo\<tau> \<pi> p = Some t" by auto
  thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" using assms unfolding obs_known_lit_def by blast
qed

text \<open>Premise (1) discharger for @{thm since_op_steps} in the ooomon Since case: the inlined maximality
  conjunct of @{const wf_since} IS @{const sats_maximal} over @{term \<open>oooverdicts \<pi> \<alpha>\<close>}.\<close>
lemma wf_since_imp_sats_maximal:
  "wf_since \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow> sats_maximal proj (oooverdicts \<pi> \<alpha>) sats_seqs"
  unfolding wf_since_def sats_maximal_def active_seq_maximal_def parked_seq_maximal_def by blast

lemma oooverdicts_imp_length_attrs2:
  assumes "wf_since \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  shows "\<forall>(va, j)\<in>oooverdicts \<pi> \<beta>. length va = length (attrs 2)"
proof -
  have "attrs 2 = fv_tra \<beta>" using assms by (simp add: wf_since_def)
  thus ?thesis by (auto simp: oooverdicts_def)
qed

lemma obs_after_append: "obs_after obs (xs @ ys) = obs_after (obs_after obs xs) ys"
proof (induct xs arbitrary: obs)
  case Nil show ?case by simp
next
  case (Cons a xs) thus ?case by (cases a) auto
qed

lemma obs_after_no_TS:
  assumes "\<And>tp ts. input.TS tp ts \<notin> set es"
  shows "obs_after obs es = obs"
  using assms
proof (induct es arbitrary: obs)
  case Nil show ?case by simp
next
  case (Cons a es)
  have IH: "obs_after obs' es = obs'" for obs' by (rule Cons.hyps) (use Cons.prems in auto)
  show ?case using Cons.prems by (cases a) (auto simp: IH)
qed

text \<open>Repackaging: the operator-side invariant at the post-step trace, plus maximality and the
  obs-reflection, yields @{const wf_since} at \<pi>.\<close>
lemma wf_since_repack:
  assumes wfi: "wf_sincei (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm: "sats_maximal proj (oooverdicts \<pi> \<alpha>) sats_seqs"
      and refl: "obs_reflects_trace \<pi> obs"
  shows "wf_since \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  using wfi sm refl
  unfolding wf_since_def wf_sincei_def sats_maximal_def active_seq_maximal_def parked_seq_maximal_def obs_reflects_trace_def
  by fast

text \<open>The Since bridge in @{const SINCE} form: ooomon's Since verdicts are the perm-wrapped image of
  @{const SINCE} over the children's verdict sets.\<close>
lemma oooverdicts_Since_SINCE:
  assumes refl: "obs_reflects_trace \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (Since \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_Since_qualifies[OF refl fv] SINCE_def a1 a2 ..


end
