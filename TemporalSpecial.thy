theory TemporalSpecial
imports
  Temporal
begin

definition insert_beta_special_in_sats :: "Sats \<Rightarrow> Temporal \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (Sats \<times> nat list)" where
 "insert_beta_special_in_sats sats mode tp I obs = (
   let (result, out) = compute_sat mode tp I obs (if mode = Temporal.Past then [tp+1] else [tp-1])
   in (case result of
         Inl seq_val \<Rightarrow> insert_into_parked sats seq_val
       | Inr sat_val \<Rightarrow> insert_into_active mode sats sat_val True
      ))"

definition insert_beta_special :: "Temporal \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> 'a list list \<Rightarrow> ('a list \<rightharpoonup> Sats) \<Rightarrow> 'a list list \<times> ('a list \<rightharpoonup> Sats) \<times> nat list" where
  "insert_beta_special mode \<beta>_key tp I obs_seq \<beta>s mapping = (
   let (\<beta>s', sats) = (case mapping \<beta>_key of Some sats \<Rightarrow> (\<beta>s, sats) | None \<Rightarrow> (\<beta>s @ [\<beta>_key], Sats [] []));
      (sats', output) = insert_beta_special_in_sats sats mode tp I obs_seq;
      new_mapping = mapping(\<beta>_key \<mapsto> sats')
    in (\<beta>s', new_mapping, output))"

definition insert_time_special :: "Temporal \<Rightarrow> tp \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> 'a list list \<Rightarrow>
  ('a list \<rightharpoonup> Sats) \<Rightarrow> ('a list \<rightharpoonup> Sats) \<times> ('a list \<times> nat list) list" where 
  "insert_time_special mode tp obs_seq I \<beta>s mapping = (
   let 
    new_map = (map (\<lambda>\<beta>. (case mapping \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time mode sats obs_seq I)) \<beta>s);
    new_sats = map fst new_map;          
    outputs = zip \<beta>s (map snd new_map);
    mapping' = map_of (zip \<beta>s new_sats)
   in (mapping', outputs))"


definition clean_up_sats_special :: "Temporal \<Rightarrow> tp \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> ('a list \<times> Sats) option" where
  "clean_up_sats_special mode f_tp \<beta> sats = (
    let 
       cond_active = (\<lambda>sat. \<not>((if mode = Temporal.Future then (highest_tp sat) else (seq sat)) < f_tp));
       cond_passive = (\<lambda>sat. \<not>((beta_tp sat) < f_tp));
        active' = filter cond_active (active sats);
        parked' = filter cond_passive (parked sats)
      in
       if active' = [] \<and> parked' = [] then None else Some (\<beta>, Sats active' parked'))"


definition clean_up_special :: "Temporal \<Rightarrow> tp \<Rightarrow> 'a list list \<Rightarrow> ('a list \<rightharpoonup> Sats) \<Rightarrow> ('a list list \<times> ('a list \<rightharpoonup> Sats))" where
 "clean_up_special mode f_tp \<beta>s mapping = (
    let 
      flat_mapping = map (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None 
               | Some sats \<Rightarrow> clean_up_sats_special mode f_tp \<beta> sats) \<beta>s;
      flat_mapping' = filter (\<lambda>i.  i \<noteq> None) flat_mapping;
      flat_mapping'' = map the flat_mapping';
      \<beta>s' = map (\<lambda>(\<beta>, _). \<beta>) flat_mapping''
    in (\<beta>s', map_of flat_mapping''))"

primcorec next_op :: "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> 'a list list  \<Rightarrow> ('a list \<rightharpoonup> Sats) \<Rightarrow> 'a binary_operator" where
  "next_op f I obs \<beta>s sats_seqs = Op (\<lambda>i. case i of 
     input.Val k i v \<Rightarrow> (let
                (\<beta>s', sats_seqs, output) = insert_beta_special Temporal.Future v i I obs \<beta>s sats_seqs
             in (map (\<lambda>i. output.Val i v) output, next_op f I obs \<beta>s' sats_seqs))
   |  input.TS i t \<Rightarrow> (let obs' = insert_into_obsseq i t obs;
                         (sats_seqs, output) = insert_time_special Temporal.Future i obs' I \<beta>s sats_seqs
                      in (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i v) is) output, next_op f I obs' \<beta>s sats_seqs))
   | input.Adv k i  \<Rightarrow> (let f' = i;
            (\<beta>s', sats_seqs') = clean_up_special Temporal.Future i \<beta>s sats_seqs
            in (if f < f' then [output.Adv (f - 1)] else [], next_op f' I obs \<beta>s' sats_seqs'))
)"

primcorec prev_op :: "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> 'a list list  \<Rightarrow> ('a list \<rightharpoonup> Sats) \<Rightarrow> 'a binary_operator" where
  "prev_op f I obs \<beta>s sats_seqs = Op (\<lambda>i. case i of 
     input.Val k i v \<Rightarrow> (let
                (\<beta>s', sats_seqs, output) = insert_beta_special Temporal.Past v i I obs \<beta>s sats_seqs
             in (map (\<lambda>i. output.Val i v) output, prev_op f I obs \<beta>s' sats_seqs))
   |  input.TS i t \<Rightarrow> (let obs' = insert_into_obsseq i t obs;
                         (sats_seqs, output) = insert_time_special Temporal.Past i obs' I \<beta>s sats_seqs
                      in (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i v) is) output, prev_op f I obs' \<beta>s sats_seqs))
   | input.Adv k i  \<Rightarrow> (let f' = i;
            (\<beta>s', sats_seqs') = clean_up_special Temporal.Past i \<beta>s sats_seqs
            in (if f < f' then [output.Adv f] else [], prev_op f' I obs \<beta>s' sats_seqs'))
)"

end