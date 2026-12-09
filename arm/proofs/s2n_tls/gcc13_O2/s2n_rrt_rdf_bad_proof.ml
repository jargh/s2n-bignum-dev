(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the header of the record is  *)
(* rejected (an established version with a type outside 20 to 23, or a       *)
(* version that is not the expected one: S2N_RRT_RDF_BAD of                  *)
(* s2n_rrt_outcomes_spec.ml).                                                *)
(*                                                                           *)
(* The callee has read m bytes of the input (the five bytes of the header    *)
(* are in the stream, and exactly them when bytes were received and the      *)
(* receive is not buffered), applied the error blinding and returns -1 with *)
(* an error that is not of the blocked type. The ghost state of the outcome  *)
(* is s2n_rio_gf g m and the heap is that of the callee. The outcome is the  *)
(* failed one of s2n_rio_rdf: the machine fails (the bytes are at most one   *)
(* record), and the environment and the checks of the configuration, the     *)
(* heap and the owned blocks hold at the state after the call by the         *)
(* blindness lemmas for the 25 pieces of the connection (S2N_RRT_KBN25,      *)
(* KAM25 and KX25: the blinding changes AWS-LC's region, whose decoders keep *)
(* their values by the tie of its random state), and the shape and the       *)
(* blobs of the stuffers by s2n_rrt_fail_lemmas.ml (buffer_in has its flags  *)
(* and the stuffer in has its blob as before).                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_fail_common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_ka.ml";;

(* the heap part of the invariant, the configuration part and the checks at *)
(* the state after the call, for the case bz of the block of buffer_in      *)

let rrt_bd_parts (bz:bool) (hp:term) : thm list =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  rrt_ok_stage_c ();
  let g1 = `s2n_rio_gf (g:tls_ghost) m` in
  rrt_rf_gf `m:num`;
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let sc = if bz then EQT_INTRO case else EQF_INTRO case in
  let ph0 = rrt_pq_flatc (REWRITE_RULE [sc] (rrt_rf_get rrt_ph0)) in
  (* Kn and the configuration check *)
  let kn = rrt_ok_kapply S2N_RRT_KBN25 g1 hp (fun _ -> failwith "no jfn") in
  let knf = rrt_pq_flatc (REWRITE_RULE [s2n_rio_Kn] kn) in
  (* the decoders of AWS-LC's region: the tie of its random state *)
  let rko_tie = el 6 (rrt_ok_ties_list ()) in
  let eqs = rrt_pq_flatc (MP (SPECL [`am':num`; `am:num`] rko_tie)
                            (n "(rko:num->R) am' = rko am")) in
  let find_eq nm = find (fun th ->
    try fst(dest_var(rator(lhand(concl th)))) = nm
    with Failure _ -> false) eqs in
  let mdr_eq = find_eq "mdr" in
  let mdr_fn p =
    rrt_pq_prove [("m",mdr_eq)] p
      (REWRITE_TAC (rrt_ok_am_rw ()) THEN ASM_REWRITE_TAC[]) in
  let kam = rrt_ok_kapply S2N_RRT_KAM25 g1 hp
    (rrt_ok_dec_jfn (map find_eq ["aeadv"; "blkv"; "cipv"; "kv"; "pkv"])
                    mdr_fn) in
  let cfgrel = el 0 (rrt_pq_flatc kam) in
  (* the values of the blob of buffer_in and of the stuffer in *)
  let hyps = rrt_pq_flatc
    (if bz then
       MP (n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
              ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5 /\\ \
              val len <= 16384") case
     else
       MP (n "~(bdata = word 0) ==> \
              MEM (bdata,val ball) (live2 h) /\\ val bsize <= val ball /\\ \
              val bdata + val bsize < 2 EXP 64 /\\ 5 <= val bsize /\\ \
              val len <= val bsize") case) in
  let (bdv,bsv,bav,bgv) =
    if bz then (`pb:int64`,`word 16384:int32`,`word 16384:int32`,
                rrt_fc_rd 8 1688 "s'")
    else (`bdata:int64`,`bsize:int32`,`ball:int32`,`bg:byte`) in
  let ph = if bz then (fun i -> el (i+1) ph0) else (fun i -> el i ph0) in
  let b1672 = ph 1 and b1680 = ph 2 and b1684 = ph 3 in
  let b1688 = if bz then REFL bgv else ph 4 in
  let a8 = n "read (memory :> bytes8 (word_add conn (word 1708))) s' = bfl" in
  let bflv = `bfl:byte` in
  let bit k = rrt_pq_prove [("a",eqv "bfl")]
    (rrt_parse (Printf.sprintf
       "bit %d bfl <=> bit %d (read (memory :> bytes8 (word_add conn \
          (word 1708))) s)" k k)) (ASM_REWRITE_TAC[]) in
  let a7 = n "read (memory :> bytes64 (word_add conn (word 1712))) s' = idata"
  and a6 = n "read (memory :> bytes32 (word_add conn (word 1720))) s' = isize"
  and a5 = n "read (memory :> bytes32 (word_add conn (word 1724))) s' = iall"
  and a4 = n "read (memory :> bytes8 (word_add conn (word 1748))) s' = \
              word_and ifl (word 251)" in
  let idv = `idata:int64` and isv = `isize:int32` and iav = `iall:int32`
  and iflv = `word_and ifl (word 251):byte` in
  let defs_in = [rrt_rf_def "idata"; rrt_rf_def "isize"; rrt_rf_def "iall";
                 rrt_rf_def "ifl"] in
  let bit_and = SPEC (rrt_t2v "ifl") S2N_RRT_BIT0_AND251 in
  (* the facts F1 to F3 of the antecedent of the lemma Kx (F2 also gives   *)
  (* the facts of the new block, when the callee allocated one)             *)
  rrt_ok_hs_in ();
  let f1 = rrt_pq_prove [("a",a8); ("b",eqv "bfl")]
    (rrt_parse "(bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) \
                  s') <=> \
                 bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) \
                  s))")
    (ASM_REWRITE_TAC[]) in
  let f2 = rrt_ok_kx_f2 bz in
  let f3 = rrt_pq_prove
    ([("a4",a4); ("a7",a7); ("a6",a6); ("b",bit_and)] @
     map (fun th -> ("d",th)) defs_in)
    (rrt_parse "(~bit 0 (read (memory :> bytes8 (word_add conn (word 1748))) \
                  s') \\/ \
                 (bit 0 (read (memory :> bytes8 (word_add conn \
                  (word 1748))) s) /\\ \
                  read (memory :> bytes64 (word_add conn (word 1712))) s' = \
                  read (memory :> bytes64 (word_add conn (word 1712))) s /\\ \
                  read (memory :> bytes32 (word_add conn (word 1720))) s' = \
                  read (memory :> bytes32 (word_add conn (word 1720))) s))")
    (ASM_CASES_TAC (rrt_parse "bit 0 (read (memory :> bytes8 (word_add conn \
                      (word 1748))) s)") THENL
      [DISJ2_TAC THEN ASM_REWRITE_TAC[]; DISJ1_TAC THEN ASM_REWRITE_TAC[]]) in
  (* the parts at the state before *)
  let shape_s = n "s2n_int_shape conn s" in
  let blobs_s0 = n "s2n_int_blobs conn live h s" in
  let blobs_s =
    if bz then MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                          `h1:H`; `s:armstate`] S2N_RRT_BLOBS_MONO)
                  (CONJ (rrt_rf_th "live_mono") blobs_s0)
    else blobs_s0 in
  let sh_fs = rrt_fc_flat s2n_int_shape shape_s in
  let bl_fs = rrt_fc_flat s2n_int_blobs blobs_s in
  (* the conditions of the shape and of the blobs *)
  let bd_nz0 = if bz then rrt_rf_th "c5" else case in
  let bs_c = rrt_pq_prove [("c",bd_nz0)]
    (if bz then `(pb:int64) = word 0 ==> (word 16384:int32) = word 0`
     else `(bdata:int64) = word 0 ==> (bsize:int32) = word 0`)
    (ASM_REWRITE_TAC[]) in
  let is_c = rrt_pq_prove
    [("d1",rrt_rf_def "idata"); ("d2",rrt_rf_def "isize");
     ("s",find (fun th -> is_imp(concl th) &&
         can (find_term (fun u -> u = `1712`)) (concl th)) sh_fs)]
    `(idata:int64) = word 0 ==> (isize:int32) = word 0`
    (ASM_MESON_TAC[]) in
  let bdef = rrt_rf_def "bdata" in
  let bi =
    if bz then
      rrt_pq_prove
        [("c5",rrt_rf_th "c5"); ("mem",rrt_rf_th "mem_pb");
         ("nb",CONJUNCT1 (rrt_rf_th "nb")); ("g",el 5 ph0)]
        (vsubst [bdv,`bd:int64`; bsv,`bs:int32`; bav,`ba:int32`;
                 bgv,`bg:byte`; bflv,`bfl':byte`; hp,`h':H`] rrt_fl_bi)
        (REWRITE_TAC[rrs_val16384; LE_REFL] THEN ASM_REWRITE_TAC[] THEN
         CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[])
    else begin
      let case' = REWRITE_RULE [bdef] case in
      let mem_h = CONJUNCT1 (REWRITE_RULE [eqv "live2"; S2N_HSEE_CARVES_LIVE]
                               (el 0 hyps)) in
      let imp_with k = find (fun th -> is_imp(concl th) &&
        aconv (lhand(concl th)) (concl case') &&
        can (find_term (fun u -> u = k)) (concl th)) bl_fs in
      let bg_bit = REWRITE_RULE [SYM (rrt_rf_def "bg")]
                     (MP (imp_with `1688`) case') in
      let big = REWRITE_RULE [SYM (rrt_rf_def "bsize")]
                  (MP (imp_with `16384`) case') in
      rrt_pq_prove
        [("c",case); ("mem",mem_h); ("a",el 1 hyps); ("b",el 2 hyps);
         ("g",bg_bit); ("big",big)]
        (vsubst [bdv,`bd:int64`; bsv,`bs:int32`; bav,`ba:int32`;
                 bgv,`bg:byte`; bflv,`bfl':byte`; hp,`h':H`] rrt_fl_bi)
        (ASM_REWRITE_TAC[])
    end in
  (* the conditions on the blob of in: those of the state before, as its    *)
  (* blob and its allocation bit are the same                               *)
  let in_facts = filter (fun th ->
    can (find_term (fun u -> u = `1712` || u = `1720` || u = `1724` ||
                             u = `1748`)) (concl th)) bl_fs in
  let in_c = rrt_pq_prove
    (map (fun th -> ("f",th)) in_facts @ map (fun th -> ("d",th)) defs_in @
     [("b",bit_and)])
    (vsubst [idv,`id:int64`; isv,`is:int32`; iav,`ia:int32`;
             iflv,`ifl:byte`; hp,`h':H`] rrt_fl_in)
    (REPEAT CONJ_TAC THEN ASM_MESON_TAC[]) in
  let vals_b = [b1672; b1680; b1684; b1688; a8; bit 0; bit 1] in
  let vals_i = [a7; a6; a5; a4] in
  let feq = rrt_fc_feq_of [1629,27; 1668,4; 1752,40; 1796,300] in
  let (shape',blobs') =
    rrt_fc_parts hp feq bdv bsv bav bgv bflv idv isv iav iflv
      vals_b vals_i [bs_c; is_c] bi in_c shape_s blobs_s in
  (* the owned blocks: the blindness lemma Kx *)
  let js = [f1; f2; f3] in
  let kx = rrt_ok_kapply S2N_RRT_KX25 g1 hp
             (fun p -> find (fun th -> aconv (concl th) p) js) in
  let ms = mk_comb(`tls_ev_msgs`,
             mk_comb(mk_comb(`APPEND:tls_ev list->tls_ev list->tls_ev list`,
                             mk_comb(`tls_g_tr`,g1)),
                     mk_comb(`tls_g_fl`,g1))) in
  let int_heap = EQ_MP (SYM (SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
      `live:H->(int64#num)list`; hp; ms; `s':armstate`]
      S2N_MP_INT_HEAP_SPLIT))
    (end_itlist CONJ [shape'; blobs'; el 1 (rrt_pq_flatc kx)]) in
  [rrt_rf_pick "s2n_srv_env" knf; rrt_rf_pick "s2n_cfg_ok" knf; cfgrel;
   rrt_rf_pick "s2n_srv_heap" knf; int_heap];;

(* the failed outcome *)

let rrt_bd_final (bz:bool) (hp:term) : tactic =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let parts = rrt_bd_parts bz hp in
  let [env; cfgok; cfgrel; srvheap; int_heap0] = parts in
  let gfs = map snd (filter (fun (nm,_) -> nm = "gf") !rrt_rf_f) in
  let rw = REWRITE_RULE [eqv "inp"; eqv "outp"; eqv "st";
    n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g";
    n "outpf (read (memory :> bytes (io,iol)) s) = tls_g_S g"] in
  let m_le = rw (n "m <= LENGTH (inp st)") in
  let hdrm1 = n "5 <= val hwc + ucnt + m" in
  let hdrm2 = n "~bit 21 cfl /\\ ~(m = 0) ==> val hwc + ucnt + m = 5" in
  let s8 = n "LENGTH (tls_g_rest g) = val hwc + ucnt" in
  let lm = MP (SPECL [`tls_g_inp g`; `m:num`] S2N_RRS_LENGTH_PREFIX) m_le in
  let nbit21 = rrt_ok_nbit21 () in
  let incompl = rrt_ok_incomplete () in
  let atmost = rrt_pq_prove
    [("s8",s8); ("l",lm); ("h1",hdrm1); ("h2",hdrm2);
     ("nb",nbit21); ("inc",incompl)]
    (rrt_parse "tls_rec_atmost_one \
                (APPEND (tls_g_rest g) (SUB_LIST(0,m) (tls_g_inp g)))")
    (ASM_CASES_TAC `m = 0` THENL
      [ASM_REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL] THEN
       MATCH_MP_TAC S2N_RRT_ATMOST_OF_INCOMPLETE THEN ASM_REWRITE_TAC[];
       SUBGOAL_THEN `val (hwc:int32) + ucnt + m = 5` ASSUME_TAC THENL
        [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
       REWRITE_TAC[tls_rec_atmost_one] THEN DISJ2_TAC THEN
       REWRITE_TAC[LENGTH_APPEND] THEN ASM_REWRITE_TAC[] THEN
       ASM_ARITH_TAC]) in
  let step_failed =
    MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
               `g:tls_ghost`; `m:num`] S2N_RRT_STEP_FAILED_G)
       (end_itlist CONJ
          [n "tls_srv_reads P cfg g"; n "tls_inv_abs P cfg g";
           n "tls_g_S g = tls_g_wire P g"; m_le; atmost]) in
  let not_blocked = REWRITE_RULE [S2N_RRT_RFC_DRV_BLOCKED]
    (n "~s2n_rfc_blocked_type (read (memory :> bytes32 (word_add tlsb \
         (word 32))) s')") in
  let intheap = REWRITE_RULE (gfs @ [APPEND_NIL]) int_heap0 in
  let cfg_s' = CONJUNCT1 (MP
    (n "read X0 s' = word 4294967295 ==> \
        read (memory :> bytes64 (word_add conn (word 8))) s' = cfgp /\\ \
        read (memory :> bytes8 (word_add conn (word 160))) s' = sid0")
    (n "read X0 s' = word 4294967295")) in
  let a29 = rw (n "inp (read (memory :> bytes (io,iol)) s') = \
                   SUB_LIST (m,LENGTH (inp st) - m) (inp st)")
  and a30 = rw (n "outp (read (memory :> bytes (io,iol)) s') = outp st") in
  EXISTS_TAC `s2n_rio_gf (g:tls_ghost) m` THEN EXISTS_TAC hp THEN
  CONJ_TAC THENL [ACCEPT_TAC (n "read X0 s' = word 4294967295"); ALL_TAC] THEN
  REWRITE_TAC[s2n_rio_rdf] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC (CONJUNCT1 (rrt_rf_th "carved_repr"));
    ACCEPT_TAC (CONJUNCT1 (rrt_rf_th "mem_hp"));
    ACCEPT_TAC env;
    REWRITE_TAC (a29 :: gfs);
    REWRITE_TAC (a30 :: gfs);
    DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [ACCEPT_TAC not_blocked;
      ACCEPT_TAC step_failed;
      ACCEPT_TAC cfgok;
      ACCEPT_TAC cfgrel;
      ACCEPT_TAC srvheap;
      REWRITE_TAC[n "tls_g_fl g = []"; APPEND_NIL] THEN
      ACCEPT_TAC intheap;
      REWRITE_TAC[cfg_s'] THEN
      ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (rrt_rf_th "mem_hp")))]];;

let rrt_bd_branch (bz:bool) : tactic =
  W(fun (asl,w) ->
    rrt_rn_prepare rrt_pc25 asl;
    let hp = rrt_ok_hp bz in
    rrt_bd_final bz hp);;

let S2N_RRT_RDF_BAD = prove(S2N_RRT_RDF_BAD_STMT,
  rrt_rf_setup_tac THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `am':num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      (try fst(dest_var(fst(dest_exists(concl th)))) = "am'"
       with Failure _ -> false))) THEN
  ASM_CASES_TAC `bdata = word 0:int64` THENL
   [rrt_bd_branch true; rrt_bd_branch false]);;
