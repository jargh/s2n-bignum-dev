(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BLINDNESS OF THE REST OF THE INVARIANT TO THE MESSAGE SEND            *)
(* (S2N_IMS_BLIND of s2n_imw_ms_spec.ml): the proof. The window of the       *)
(* statement is the stack window and the thread-local block, the local above *)
(* the stack pointer, errno, the region of the callbacks, the fields of the  *)
(* connection that the call writes (the bytes of the output stuffer that it  *)
(* does not keep, the write cursor of handshake.io, its flags byte and the   *)
(* counter of the bytes written), the blob of out, the sequence numbers of   *)
(* the crypto parameters and the memory of AWS-LC. The stages: the bytes of  *)
(* the window from the statement (S2N_IMB_BAG) and the unfolding of the      *)
(* invariant; the facts about the out blob and the connection (the window is *)
(* apart from the zone of the pieces of the connection without those fields, *)
(* the known regions and the live blocks, in the zone with the parameter     *)
(* blocks as pieces: imb_zf1_tac to imb_zfout_tac); the crypto parameters    *)
(* (non-NULL: the part s2n_int_aead of the invariant says so), the zone with *)
(* their prefixes in place of the blocks (imb_zf2_tac); the package of facts *)
(* about the blocks (imb_pkg_tac) and the zone of the carved model           *)
(* (imb_zrio_tac); the decoders (imb_ties_tac); and the transfer of each     *)
(* part of s2n_ims_rest (imb_fin_tac, the lemmas of the table imb_tbl; the   *)
(* parts that mention the live blocks first by monotonicity).                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_blind_lib.ml";;

let imb_unfold_tac : tactic =
  negw_fl_unfold "s2n_drv_inv" [s2n_drv_inv] THEN
  negw_fl_unfold "s2n_drv_core" [s2n_drv_core] THEN
  negw_fl_unfold "s2n_drv_mem" [s2n_drv_mem] THEN
  negw_fl_unfold "s2n_drv_int_core" [s2n_drv_int_core];;

let imb_env_tac : tactic =
  blind_mem_tac THEN
  MP_TAC(SPEC_ALL S2N_NEGW_ZONE_APART2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  MP_TAC(SPEC_ALL S2N_IKH_ENV_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  MP_TAC(SPEC_ALL S2N_IMB_ENV_FACTS4) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC];;

let imb_abbrev_tac : tactic =
  ABBREV_TAC `odata:int64 = read (memory :> bytes64 (word_add conn (word
    1752))) s` THEN
  ABBREV_TAC `osize:num = val(read (memory :> bytes32 (word_add conn (word
    1760))) s)` THEN
  ABBREV_TAC `oalc:num = val(read (memory :> bytes32 (word_add conn (word
    1764))) s)`;;

let imb_k0 = `[word 0:int64,4096; word pc,846976; word(pc + 1016080),205832]`;;

let imb_hb = `[(odata:int64,osize:num)]`;;

let imb_z = vsubst [imb_cp,`CP:(num#num)list`; imb_k0,`K:(int64#num)list`;
                    imb_hb,`HB:(int64#num)list`];;

let imb_cpb = `ALL (\p. FST p + SND p <= s2n_connection_size) ([(0,1769);
  (1788,1); (1792,104); (1900,8); (1909,195); (2112,2168)]:(num#num)list)`;;

let imb_known_tac : tactic =
  SUBGOAL_THEN `ALL (\x. nonoverlapping x (io:int64,iol:num))
     [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
      ka:int64,kl:num]` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL S2N_IKH_ENV_FACTS2) THEN ANTS_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th else NO_TAC);
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\x. nonoverlapping x (ka:int64,kl:num))
     [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832]`
    ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL S2N_IMB_ENV_FACTS3) THEN ANTS_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th else NO_TAC);
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\x. nonoverlapping x (io:int64,iol:num))
     [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832]`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if aconv (concl th) `ALL (\x. nonoverlapping x (io:int64,iol:num))
     [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
      ka:int64,kl:num]` then MP_TAC th THEN REWRITE_TAC[ALL] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] else NO_TAC);
    ALL_TAC] THEN
  (* the known regions against the connection *)
  SUBGOAL_THEN `nonoverlapping (io:int64,iol:num)
    (conn:int64,s2n_connection_size)`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if aconv (concl th) `ALL (\x. nonoverlapping x
          (conn:int64,s2n_connection_size)) (s2n_negw_known pc ka kl io iol)`
      then MP_TAC th THEN REWRITE_TAC[s2n_negw_known; ALL] THEN STRIP_TAC THEN
           FIRST_ASSUM ACCEPT_TAC
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (ka:int64,kl:num)
    (conn:int64,s2n_connection_size)`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if aconv (concl th) `ALL (\x. nonoverlapping x
          (conn:int64,s2n_connection_size)) (s2n_negw_known pc ka kl io iol)`
      then MP_TAC th THEN REWRITE_TAC[s2n_negw_known; ALL] THEN STRIP_TAC THEN
           FIRST_ASSUM ACCEPT_TAC
      else NO_TAC);
    ALL_TAC] THEN
  (* against the live blocks *)
  SUBGOAL_THEN `ALL (nonoverlapping (io:int64,iol:num))
                  ((live:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(io:int64,iol:num)`; `s2n_negw_known pc ka kl io iol`;
                  `(live:H->(int64#num)list) (h:H)`]
                 S2N_IKH_MEM_ALL_APART) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[s2n_negw_known; MEM];
        FIRST_ASSUM(fun th ->
          if aconv (concl th) `ALL (\b. ALL (\x. nonoverlapping x b)
              (s2n_negw_known pc ka kl io iol)) ((live:H->(int64#num)list)
                  (h:H))`
          then ACCEPT_TAC th else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (nonoverlapping (ka:int64,kl:num))
                  ((live:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(ka:int64,kl:num)`; `s2n_negw_known pc ka kl io iol`;
                  `(live:H->(int64#num)list) (h:H)`]
                 S2N_IKH_MEM_ALL_APART) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[s2n_negw_known; MEM];
        FIRST_ASSUM(fun th ->
          if aconv (concl th) `ALL (\b. ALL (\x. nonoverlapping x b)
              (s2n_negw_known pc ka kl io iol)) ((live:H->(int64#num)list)
                  (h:H))`
          then ACCEPT_TAC th else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let imb_zf1_tac : tactic =
  SUBGOAL_THEN imb_cpb ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN (imb_z `s2n_ikh_zf (conn:int64) CP K
      (FILTER (\b. ~(MEM b HB)) ((live:H->(int64#num)list) (h:H)))
      [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
       tlsb:int64,36; blocked:int64,4; eloc:int64,4]`) ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; imb_cp; imb_k0; `live:H->(int64#num)list`;
                  `h:H`; imb_hb;
                  `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
                    tlsb:int64,36; blocked:int64,4; eloc:int64,4]`]
                 S2N_IKH_ZF_OLD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if negw_has_head "s2n_zf" th then ACCEPT_TAC th
         else NO_TAC);
        FIRST_ASSUM(fun th ->
          if aconv (concl th) `ALL (\w. nonoverlapping w
            (conn:int64,s2n_connection_size))
             [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
              tlsb:int64,36; blocked:int64,4; eloc:int64,4]` then ACCEPT_TAC th
                else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ALL; MEM; s2n_negw_known] THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let imb_out_tac : tactic =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_heap" th then
      MP_TAC(MATCH_MP S2N_IMB_OUT_FACTS th) THEN
      MP_TAC(MATCH_MP S2N_IMB_OUT_OWNED th) else NO_TAC) THEN
  REWRITE_TAC[ASSUME `read (memory :> bytes64 (word_add (conn:int64) (word
    1752))) (s:armstate) = odata`;
              ASSUME `val (read (memory :> bytes32 (word_add (conn:int64) (word
                1760))) (s:armstate)) = osize`;
              ASSUME `val (read (memory :> bytes32 (word_add (conn:int64) (word
                1764))) (s:armstate)) = oalc`] THEN
  STRIP_TAC THEN STRIP_TAC;;

(* ---- stage 3: the regions of the window one by one (the out buffer has a
   blob) ---- *)
let imb_zone_of w = imb_z (subst [w,`WW:int64#num`]
  `ALL (nonoverlapping (WW:int64#num))
     (s2n_ikh_zone (conn:int64) CP K
       (FILTER (\b. ~(MEM b HB)) ((live:H->(int64#num)list) (h:H))))`);;

let imb_zfk_tac (k0:term) (w:term) : tactic =
  SUBGOAL_THEN (imb_zone_of w) ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; imb_cp; imb_k0; `live:H->(int64#num)list`;
                  `h:H`; imb_hb; k0; w] S2N_IKH_ZF_KNOWN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if aconv (concl th) (imb_z (subst [k0,`KK:int64#num`] `ALL (\x.
            nonoverlapping x (KK:int64#num)) K`)) then ACCEPT_TAC th else
            NO_TAC);
        FIRST_ASSUM(fun th ->
          if aconv (concl th) (subst [k0,`KK:int64#num`] `nonoverlapping
            (KK:int64#num) (conn:int64,s2n_connection_size)`) then ACCEPT_TAC
            th else NO_TAC);
        FIRST_ASSUM(fun th ->
          if aconv (concl th) (subst [k0,`KK:int64#num`] `ALL (nonoverlapping
            (KK:int64#num)) ((live:H->(int64#num)list) (h:H))`) then ACCEPT_TAC
            th else NO_TAC);
        REWRITE_TAC[CONTAINED_REFL];
        FIRST_ASSUM(fun th -> if aconv (concl th) imb_cpb then ACCEPT_TAC th
          else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let imb_zff_tac (wk:int) (wn:int) : tactic =
  let wkt = mk_small_numeral wk and wnt = mk_small_numeral wn in
  SUBGOAL_THEN (imb_zone_of
    (mk_pair(mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
    mk_comb(`word:num->int64`, wkt)), wnt))) ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; imb_cp; imb_k0; `live:H->(int64#num)list`;
                  `h:H`; imb_hb; wkt; wnt] S2N_IKH_ZF_FIELD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
        CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM(fun th -> if negw_has_head "PAIRWISE" th then ACCEPT_TAC th
          else NO_TAC);
        FIRST_ASSUM(fun th -> if aconv (concl th) `MEM
          (conn:int64,s2n_connection_size) ((live:H->(int64#num)list) (h:H))`
          then ACCEPT_TAC th else NO_TAC);
        FIRST_ASSUM(fun th ->
          if aconv (concl th) `ALL (\x. nonoverlapping x
            (conn:int64,s2n_connection_size)) (s2n_negw_known pc ka kl io iol)`
          then MP_TAC th THEN REWRITE_TAC[s2n_negw_known; ALL] THEN STRIP_TAC
            THEN
               ASM_REWRITE_TAC[ALL] else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* ---- stage 4: the local, the out region ---- *)
let imb_loc = `(word_add (stackpointer:int64) (word 120),4)`;;

let imb_zfloc_tac : tactic =
  SUBGOAL_THEN `ALL (nonoverlapping (word_add (stackpointer:int64) (word
    120),4)) (s2n_negw_known pc ka kl io iol)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if aconv (concl th) `ALL (nonoverlapping (word_add (stackpointer:int64)
        (word 120),4))
       [tlsb:int64,36; blocked:int64,4; eloc:int64,4; ka:int64,kl:num;
         io:int64,iol:num;
        word pc:int64,846976; word(pc + 1016080):int64,205832;
        word 0:int64,4096; ea:int64,el:num; word(pc + 1016080):int64,205832;
        word 0:int64,1]` then
        MP_TAC th THEN REWRITE_TAC[s2n_negw_known; ALL] THEN STRIP_TAC THEN
          ASM_REWRITE_TAC[]
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_add (stackpointer:int64) (word 120),4)
    (conn:int64,s2n_connection_size)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN EXISTS_TAC
     `regions:(int64#num)list` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (imb_zone_of imb_loc) ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; imb_cp; imb_k0; `live:H->(int64#num)list`;
                  `h:H`; imb_hb; imb_loc] S2N_IKH_ZF_OLD1) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                      `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                      `regions:(int64#num)list`; imb_loc] S2N_ZONE_APART_X)
                        THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN ACCEPT_TAC];
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(fun th -> if aconv (concl th) imb_cpb then ACCEPT_TAC th
          else NO_TAC);
        REWRITE_TAC[ALL; MEM; s2n_negw_known] THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the out region: empty, or the hole block *)
let imb_zfout_tac : tactic =
  SUBGOAL_THEN (imb_zone_of `(odata:int64,osize:num)`) ASSUME_TAC THENL
   [ASM_CASES_TAC `osize = 0` THENL
     [ASM_REWRITE_TAC[S2N_IMB_ALL_NONOV_EMPTY];
      MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                    `conn:int64`; imb_cp; imb_k0; `live:H->(int64#num)list`;
                    `h:H`; `(odata:int64,osize:num)`] S2N_IMB_ZF_HOLE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM(fun th -> if negw_has_head "PAIRWISE" th then ACCEPT_TAC
           th else NO_TAC);
          FIRST_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) =
            `~(osize = 0)` &&
              ikh_has_const "MEM" (concl th) then
            ACCEPT_TAC(MP th (ASSUME `~(osize = 0)`)) else NO_TAC);
          REWRITE_TAC[SND] THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM(fun th ->
            if aconv (concl th) `nonoverlapping
              (conn:int64,s2n_connection_size) (odata:int64,osize:num)`
            then ACCEPT_TAC th else NO_TAC);
          FIRST_ASSUM(fun th -> if aconv (concl th) `MEM
            (conn:int64,s2n_connection_size) ((live:H->(int64#num)list) (h:H))`
            then ACCEPT_TAC th else NO_TAC);
          FIRST_ASSUM(fun th -> if aconv (concl th) `ALL (\b. ALL (\x.
            nonoverlapping x b) (s2n_negw_known pc ka kl io iol))
            ((live:H->(int64#num)list) (h:H))` then ACCEPT_TAC th else NO_TAC);
          REWRITE_TAC[ALL; MEM; s2n_negw_known] THEN CONV_TAC NUM_REDUCE_CONV;
          FIRST_ASSUM(fun th -> if aconv (concl th) imb_cpb then ACCEPT_TAC th
            else NO_TAC)];
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC];;

let imb_outconn_tac : tactic =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_heap" th then
      MP_TAC(MATCH_MP S2N_IMB_OUT_CONN th) else NO_TAC) THEN
  REWRITE_TAC[ASSUME `read (memory :> bytes64 (word_add (conn:int64) (word
    1752))) (s:armstate) = odata`;
              ASSUME `val (read (memory :> bytes32 (word_add (conn:int64) (word
                1760))) (s:armstate)) = osize`] THEN
  DISCH_TAC;;

let imb_nz168 = `~(read (memory :> bytes64 (word_add (conn:int64) (word 168)))
  (s:armstate) = word 0)`;;

let imb_nz176 = `~(read (memory :> bytes64 (word_add (conn:int64) (word 176)))
  (s:armstate) = word 0)`;;

let imb_ini_rd = `read (memory :> bytes64 (word_add (conn:int64) (word 168)))
  (s:armstate)`;;

let imb_sec_rd = `read (memory :> bytes64 (word_add (conn:int64) (word 176)))
  (s:armstate)`;;

let imb_b1 = `(read (memory :> bytes64 (word_add (conn:int64) (word 168)))
  (s:armstate),952)`;;

let imb_b2 = `(read (memory :> bytes64 (word_add (conn:int64) (word 176)))
  (s:armstate),952)`;;

let imb_p1 = `(read (memory :> bytes64 (word_add (conn:int64) (word 168)))
  (s:armstate),936)`;;

let imb_p2 = `(read (memory :> bytes64 (word_add (conn:int64) (word 176)))
  (s:armstate),936)`;;

let imb_hb0 = `(odata:int64,osize:num)`;;

let imb_hb2 = `[(odata:int64,osize:num);
   (read (memory :> bytes64 (word_add (conn:int64) (word 168)))
     (s:armstate),952);
   (read (memory :> bytes64 (word_add (conn:int64) (word 176)))
     (s:armstate),952)]`;;

let imb_cblk = `(conn:int64,s2n_connection_size)`;;

let imb_fact (asl:(string*thm)list) (t:term) : thm =
  snd(find (fun (_,th) -> aconv (concl th) t) asl);;

(* rewrite the facts about the owned blocks with the abbreviations of the
   out blob *)
let imb_params_tac : tactic =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_aead" th then
      let nz = MATCH_MP S2N_IMB_AEAD_PARAMS th in
      MAP_EVERY ASSUME_TAC [CONJUNCT2 nz; CONJUNCT1 nz]
    else NO_TAC) THEN
  (fun (asl,w) ->
    let od = imb_fact asl `read (memory :> bytes64 (word_add (conn:int64) (word
      1752))) (s:armstate) = odata`
    and os = imb_fact asl `val (read (memory :> bytes32 (word_add (conn:int64)
      (word 1760))) (s:armstate)) = osize` in
    let hp = snd(find (fun (_,th) -> negw_has_head "s2n_int_heap" th) asl) in
    let nz = CONJ hp (CONJ (imb_fact asl imb_nz168) (imb_fact asl imb_nz176))
      in
    let of_ = MATCH_MP S2N_IMB_OWNED_FACTS nz
    and pi = MATCH_MP S2N_IMB_PKG_INPUTS nz in
    MAP_EVERY (fun th -> ASSUME_TAC (REWRITE_RULE[od; os] th))
      (CONJUNCTS of_ @ CONJUNCTS pi) (asl,w));;

let imb_nov = `nonoverlapping:int64#num->int64#num->bool`;;

let imb_mk_nov a b = mk_comb(mk_comb(imb_nov,a),b);;

(* the six facts about the crypto parameter blocks *)
let imb_pb_tac : tactic = fun (asl,w) ->
  let f a b = imb_fact asl (imb_mk_nov a b) in
  let th = MP (SPECL [`conn:int64`; imb_hb0; imb_ini_rd; imb_sec_rd]
    S2N_IMB_PARAM_BLOCKS)
    (end_itlist CONJ [f imb_cblk imb_b1; f imb_cblk imb_b2; f imb_hb0 imb_b1; f
      imb_hb0 imb_b2]) in
  MAP_EVERY ASSUME_TAC (CONJUNCTS th) (asl,w);;

let imb_live = `(live:H->(int64#num)list) (h:H)`;;

let imb_w2_terms =
  [`(word_sub (stackpointer:int64) (word(sk + n)),sk + n)`;
   `(tlsb:int64,36)`; `(word_add (stackpointer:int64) (word 120),4)`;
   `(eloc:int64,4)`; `(io:int64,iol:num)`;
   `(word_add (conn:int64) (word 1769),19)`;
   `(word_add (conn:int64) (word 1789),3)`;
   `(word_add (conn:int64) (word 1896),4)`;
   `(word_add (conn:int64) (word 1908),1)`;
   `(word_add (conn:int64) (word 2104),8)`;
   `(ka:int64,kl:num)`; `(odata:int64,osize:num)`];;

let imb_tail1 = `(word_add (read (memory :> bytes64 (word_add (conn:int64)
  (word 168))) (s:armstate)) (word 936),16)`;;

let imb_tail2 = `(word_add (read (memory :> bytes64 (word_add (conn:int64)
  (word 176))) (s:armstate)) (word 936),16)`;;

let imb_w2 = mk_list(imb_w2_terms @ [imb_tail1; imb_tail2], `:int64#num`);;

let imb_l1 = `FILTER (\b. ~(MEM b [(odata:int64,osize:num)]))
  ((live:H->(int64#num)list) (h:H))`;;

let imb_l2 = vsubst [imb_hb2,`HB:(int64#num)list`] `FILTER (\b. ~(MEM b HB))
  ((live:H->(int64#num)list) (h:H))`;;

let imb_zone k l = list_mk_icomb "s2n_ikh_zone" [`conn:int64`; imb_cp; k; l];;

let imb_zmid = imb_zone imb_k0 imb_l1;;

let imb_z2 = imb_zone imb_kk imb_l2;;

let imb_all_nov w z =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    mk_comb(imb_nov, w)), z);;

let imb_mem x l = mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`, x),
  l);;

let imb_live_t = `(live:H->(int64#num)list) (h:H)`;;

let imb_tail_in (p:term) (b:term) : thm =
  (* contained (word_add p (word 936),16) (p,952) *)
  MP (SPECL [p; `936`; `16`; `952`] S2N_NEGW_CONTAINED_OFF)
     (EQT_ELIM(NUM_REDUCE_CONV `936 + 16 <= 952 /\ 952 < 2 EXP 64`));;

(* the theorem  s2n_ikh_zf conn CP K'' L2 W2  from the facts of the stages *)
let imb_zf2_thm (asl:(string*thm)list) : thm list =
  let f t = imb_fact asl t in
  let mem1 = f (imb_mem imb_b1 imb_live_t) and mem2 = f (imb_mem imb_b2
    imb_live_t) in
  let ne1 = f (mk_neg(mk_eq(imb_b1,imb_hb0))) and ne2 = f
    (mk_neg(mk_eq(imb_b2,imb_hb0)))
  and ne3 = f (mk_neg(mk_eq(imb_b1,imb_cblk))) and ne4 = f
    (mk_neg(mk_eq(imb_b2,imb_cblk)))
  and c1 = f
    (mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,imb_p1),imb_b1))
  and c2 = f
    (mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,imb_p2),imb_b2)) in
  let core = CONJUNCTS (REWRITE_RULE[s2n_ikh_zf; ALL]
      (snd(find (fun (_,th) -> negw_has_head "s2n_ikh_zf" th) asl))) in
  let olds = core @ map snd asl in
  let old_fact w = find (fun th -> aconv (concl th) (imb_all_nov w imb_zmid))
    olds in
  let mono w =
    let inst = REWRITE_RULE[APPEND] (SPECL
      [`conn:int64`; imb_cp; imb_k0; `live:H->(int64#num)list`; `h:H`; imb_hb0;
       imb_b1; imb_b2; imb_p1; imb_p2; w] S2N_IMB_ZONE_MONO) in
    MP inst (end_itlist CONJ [old_fact w; mem1; mem2; ne1; ne2; ne3; ne4; c1;
      c2]) in
  let facts12 = map mono imb_w2_terms in
  (* the tails: inside the blocks, which are holes of the zone *)
  let nov_k0_b (b:term) (memb:thm) : thm =
    let all5 = f `ALL (\b. ALL (\x. nonoverlapping x b) (s2n_negw_known pc ka
      kl io iol)) ((live:H->(int64#num)list) (h:H))` in
    let sp = CONV_RULE(DEPTH_CONV BETA_CONV)
               (MP (SPEC b (ONCE_REWRITE_RULE[GSYM ALL_MEM] all5)) memb) in
    let cs = CONJUNCTS (REWRITE_RULE[s2n_negw_known; ALL] sp) in
    let ant = mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
      mk_abs(`x:int64#num`, imb_mk_nov `x:int64#num` b)), imb_k0) in
    let conv = REWRITE_CONV[ALL] ant in
    EQ_MP (SYM conv) (end_itlist CONJ [el 0 cs; el 1 cs; el 2 cs]) in
  let pw = f `PAIRWISE nonoverlapping ((live:H->(int64#num)list) (h:H))` in
  let memc = f (imb_mem imb_cblk imb_live_t) in
  let cpb = f imb_cpb in
  let memhb (b:term) : thm =
    EQT_ELIM(REWRITE_CONV[MEM] (imb_mem b imb_hb2)) in
  let nov_b1_b2 = f (imb_mk_nov imb_b1 imb_b2) in
  let sym th = ONCE_REWRITE_RULE[S2N_NEGW_NONOV_SYM] th in
  let nov_sub (w:term) (b:term) (r:term) (th:thm) (cth:thm) : thm =
    MP (SPECL [w; b; r] S2N_IMB_NOV_SUB2) (CONJ th cth) in
  let tail (rd:term) (b:term) (memb:thm) (neb:thm) (t:term) (p_own:term)
           (nov_own:thm) (nov_oth:thm) (p_oth:term) : thm =
    let cont = MP (SPECL [rd; `936`; `16`; `952`] S2N_NEGW_CONTAINED_OFF)
                  (EQT_ELIM(NUM_REDUCE_CONV `936 + 16 <= 952 /\ 952 < 2 EXP
                    64`)) in
    let hole = MP (SPECL [`conn:int64`; imb_cp; imb_k0;
      `live:H->(int64#num)list`;
                          `h:H`; imb_hb2; b; t] S2N_IKH_ZF_HOLE)
      (end_itlist CONJ [pw; memb; memhb b; cont; neb; memc; nov_k0_b b memb;
        cpb]) in
    let add = MP (SPECL [`conn:int64`; imb_cp; imb_k0; imb_p1; imb_p2; imb_l2;
      t]
                        S2N_IMB_ZONE_ADD2)
      (end_itlist CONJ [hole; nov_own; nov_oth]) in
    REWRITE_RULE[APPEND] add in
  (* tail1 against p1 and p2; tail2 against p1 and p2 *)
  let t1_p1 = SPEC imb_ini_rd S2N_IMB_TAIL_PREFIX in
  let t2_p2 = SPEC imb_sec_rd S2N_IMB_TAIL_PREFIX in
  let cont1 = MP (SPECL [imb_ini_rd; `936`; `16`; `952`]
    S2N_NEGW_CONTAINED_OFF)
                 (EQT_ELIM(NUM_REDUCE_CONV `936 + 16 <= 952 /\ 952 < 2 EXP
                   64`)) in
  let cont2 = MP (SPECL [imb_sec_rd; `936`; `16`; `952`]
    S2N_NEGW_CONTAINED_OFF)
                 (EQT_ELIM(NUM_REDUCE_CONV `936 + 16 <= 952 /\ 952 < 2 EXP
                   64`)) in
  (* tail1 against p2: b1 against b2, p2 inside b2, tail1 inside b1 *)
  let b1_p2 = nov_sub imb_b1 imb_b2 imb_p2 nov_b1_b2 c2 in
  let p2_t1 = nov_sub imb_p2 imb_b1 imb_tail1 (sym b1_p2) cont1 in
  let t1_p2 = sym p2_t1 in
  let b2_p1 = nov_sub imb_b2 imb_b1 imb_p1 (sym nov_b1_b2) c1 in
  let p1_t2 = nov_sub imb_p1 imb_b2 imb_tail2 (sym b2_p1) cont2 in
  let t2_p1 = sym p1_t2 in
  let tail1_th = tail imb_ini_rd imb_b1 mem1 ne3 imb_tail1 imb_p1 t1_p1 t1_p2
    imb_p2 in
  let tail2_th = tail imb_sec_rd imb_b2 mem2 ne4 imb_tail2 imb_p2 t2_p1 t2_p2
    imb_p1 in
  facts12 @ [tail1_th; tail2_th];;

let imb_zf2_term = list_mk_icomb "s2n_ikh_zf" [`conn:int64`; imb_cp; imb_kk;
  imb_l2; imb_w2];;

let imb_zf2_tac : tactic = fun (asl,w) ->
  let thms = imb_zf2_thm asl in
  let conv = REWRITE_CONV[s2n_ikh_zf; ALL] imb_zf2_term in
  let th = EQ_MP (SYM conv) (end_itlist CONJ thms) in
  ASSUME_TAC th (asl,w);;

let imb_od_rd = `read (memory :> bytes64 (word_add (conn:int64) (word 1752)))
  (s:armstate)`;;

let imb_os_rd = `val(read (memory :> bytes32 (word_add (conn:int64) (word
  1760))) (s:armstate))`;;

let imb_carves = `s2n_hsee_carves (bl:(int64#num)list)
  (regions:(int64#num)list)`;;

let imb_carves_live = `s2n_hsee_carves_live (live:H->(int64#num)list)
  (bl:(int64#num)list) (h:H)`;;

(* the byte-wise agreement of the statement for the window without the     *)
(* connection pieces that are kept                                          *)
let imb_bag_tac : tactic = fun (asl,w) ->
  let t1 = `word_add (read (memory :> bytes64 (word_add (conn:int64) (word
    168))) (s:armstate)) (word 936)`
  and t2 = `word_add (read (memory :> bytes64 (word_add (conn:int64) (word
    176))) (s:armstate)) (word 936)` in
  let inst = SPECL [`stackpointer:int64`; `sk:num`; `n:num`; `tlsb:int64`;
    `eloc:int64`; `io:int64`; `iol:num`; `conn:int64`; `ka:int64`; `kl:num`;
    imb_od_rd; imb_os_rd; t1; t2; imb_carves; imb_carves_live;
    `s:armstate`; `s':armstate`] S2N_IMB_BAG in
  let (ant,_) = dest_imp (concl inst) in
  let facts = map (fun t -> imb_fact asl t) (conjuncts ant) in
  ASSUME_TAC (MP inst (end_itlist CONJ facts)) (asl,w);;

let imb_page = `(word 0:int64,4096)`;;

let imb_page1 = `(word 0:int64,1)`;;

let imb_ivlist = `(live:H->(int64#num)list) (h:H)`;;

(* the facts of the environment about the regions of the allocator *)
let imb_env5_tac : tactic = fun (asl,w) ->
  let env = snd(find (fun (_,th) -> negw_has_head "s2n_srv_env_hyp" th) asl) in
  let hr = imb_fact asl `(heap_repr:H->armstate->bool) (h:H) (s:armstate)` in
  let th = SPEC_ALL (MATCH_MP S2N_IMB_ENV_FACTS5 (CONJ env hr)) in
  let cs = CONJUNCTS th in
  let c1 = MP (SPECL [imb_page; imb_page1; `regions:(int64#num)list`]
    S2N_IMB_ALL_NOV_SUB)
               (CONJ (el 0 cs) S2N_IMB_PAGE1) in
  MAP_EVERY ASSUME_TAC (c1 :: cs) (asl,w);;

let imb_kmem (t:term) : thm =
  EQT_ELIM(REWRITE_CONV[MEM] (imb_mem t imb_kk));;

(* the package of the facts about the blocks, for the zone with the prefixes *)
let imb_pkg_tac : tactic = fun (asl,w) ->
  let hp = snd(find (fun (_,th) -> negw_has_head "s2n_int_heap" th) asl) in
  let args = snd(strip_comb (concl hp)) in
  let (pc,cfg,conn,live,h,ms,s) = (match args with
      [a;b;c;d;e;g;i] -> (a,b,c,d,e,g,i) | _ -> failwith "imb_pkg_tac: heap")
        in
  let owned = snd(find (fun (_,th) -> ikh_head_is "ALL" (concl th) &&
      ikh_has_const "s2n_owned" (concl th) && ikh_has_const "MEM" (concl th) &&
      not (ikh_has_const "SND" (concl th)) &&
      (try rand(concl th) = imb_hb2 with _ -> false)) asl) in
  let apart = snd(find (fun (_,th) -> negw_has_head "s2n_imb_apart" th) asl) in
  let th = SPECL [pc; `ka:int64`; `kl:num`; cfg; ms; conn; imb_cp; imb_kk;
    live;
                  h; imb_hb2; imb_sel; s] S2N_IMB_PKG_OF in
  let pk = MP th (end_itlist CONJ [hp; imb_kmem `(word 0:int64,4096)`;
                   imb_kmem `(word pc:int64,846976)`;
                   imb_kmem `(word(pc + 1016080):int64,205832)`; owned; apart])
                     in
  ASSUME_TAC pk (asl,w);;

let imb_live_rio_tm = `!b:int64#num. MEM b ((live:H->(int64#num)list) (h:H))
    ==> ALL (nonoverlapping b) (s2n_hsee_carves (bl:(int64#num)list)
      (regions:(int64#num)list)) \/
        EX (contained b) (s2n_hsee_carves_live live bl h)`;;

let imb_zrio_tm =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    `\z:int64#num. ALL (nonoverlapping z) (s2n_hsee_carves (bl:(int64#num)list)
      (regions:(int64#num)list)) \/ EX (contained z) (s2n_hsee_carves_live
      (live:H->(int64#num)list) bl (h:H))`), imb_z2);;

let imb_zrio_tac : tactic =
  SUBGOAL_THEN imb_live_rio_tm ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC S2N_IMB_LIVE_RIO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN imb_zrio_tm ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; imb_cp; imb_kk; imb_l2; imb_carves;
                  imb_carves_live] S2N_IMB_ZONE_RIO) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if aconv (concl th) imb_cpb then ACCEPT_TAC th
                              else NO_TAC);
        MP_TAC(SPECL [`bl:(int64#num)list`; `regions:(int64#num)list`;
                      `conn:int64`; `4280`] S2N_HSEE_CARVES_BLOCK) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
        REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
         [DISJ1_TAC THEN
          MP_TAC(SPECL [`bl:(int64#num)list`; `regions:(int64#num)list`;
                        `word 0:int64`; `4096`] S2N_HSEE_CARVES_APART) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
          DISJ1_TAC THEN
          MP_TAC(SPECL [`bl:(int64#num)list`; `regions:(int64#num)list`;
                        `word pc:int64`; `846976`] S2N_HSEE_CARVES_APART) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
          DISJ1_TAC THEN
          MP_TAC(SPECL [`bl:(int64#num)list`; `regions:(int64#num)list`;
                        `word(pc + 1016080):int64`; `205832`]
                       S2N_HSEE_CARVES_APART) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
          MATCH_MP_TAC S2N_IMB_RIO_SUB THEN EXISTS_TAC imb_b1 THEN
          CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM(fun th ->
              if aconv (concl th) imb_live_rio_tm then
                ACCEPT_TAC(MP (SPEC imb_b1 th)
                  (ASSUME (imb_mem imb_b1 imb_live_t)))
              else NO_TAC)];
          MATCH_MP_TAC S2N_IMB_RIO_SUB THEN EXISTS_TAC imb_b2 THEN
          CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM(fun th ->
              if aconv (concl th) imb_live_rio_tm then
                ACCEPT_TAC(MP (SPEC imb_b2 th)
                  (ASSUME (imb_mem imb_b2 imb_live_t)))
              else NO_TAC)]];
        ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN REWRITE_TAC[MEM_FILTER] THEN
        X_GEN_TAC `b:int64#num` THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th ->
          if aconv (concl th) imb_live_rio_tm then
            ACCEPT_TAC(MP (SPEC `b:int64#num` th)
              (ASSUME (imb_mem `b:int64#num` imb_live_t)))
          else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let imb_ka_s' = `read (memory :> bytes(ka:int64,kl:num)) (s':armstate)`;;

let imb_ka_s = `read (memory :> bytes(ka:int64,kl:num)) (s:armstate)`;;

let imb_ties_tac : tactic = fun (asl,w) ->
  let env = snd(find (fun (_,th) -> negw_has_head "s2n_srv_env_hyp" th) asl) in
  let th1 = SPEC_ALL (MATCH_MP S2N_IMB_ENV_TIES env) in
  let th2 = INST [imb_ka_s',`m1:num`; imb_ka_s,`m2:num`] th1 in
  let prem = imb_fact asl `(ao:num->L) (read (memory :> bytes(ka:int64,kl:num))
    (s':armstate)) =
                           ao (read (memory :> bytes(ka,kl)) (s:armstate))` in
  MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th2 prem)) (asl,w);;

let imb_hb_nz_tm = vsubst [imb_hb2,`HB:(int64#num)list`] `ALL (\hb:int64#num.
  ~(FST hb = word 0)) HB`;;

let imb_hb_nz_tac : tactic =
  SUBGOAL_THEN imb_hb_nz_tm ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST] THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let imb_fin_tac : tactic = fun (asl,w) ->
  let (h0,_) = strip_comb w in
  let name = (try fst(dest_const h0) with _ -> "") in
  let name = if name = "=" then "pending_in_eq" else name in
  let xf = assoc name imb_tbl in
  let mono lem =
    (MATCH_MP_TAC lem THEN EXISTS_TAC `h:H` THEN CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC; S2N_XFER_TAC xf]) in
  (match name with
     "s2n_ims_bufs" -> mono S2N_IMB_BUFS_MONO
   | "s2n_int_ch" -> mono S2N_IMB_CH_MONO
   | "s2n_int_heap" -> mono S2N_IMB_HEAP_MONO
   | _ -> S2N_XFER_TAC xf) (asl,w);;

(* the split parts of the buffers and the misc part, as rest has them *)
let imb_split_tac : tactic = fun (asl,w) ->
  let f hd_ = snd(find (fun (_,th) -> negw_has_head hd_ th) asl) in
  let mb = REWRITE_RULE[S2N_IMS_MISC_SPLIT] (f "s2n_int_misc")
  and bf = REWRITE_RULE[S2N_IMS_BUFS_SPLIT] (f "s2n_int_bufs") in
  MAP_EVERY ASSUME_TAC (CONJUNCTS mb @ CONJUNCTS bf) (asl,w);;

let S2N_IMS_BLIND = prove(S2N_IMS_BLIND_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN imb_bag_tac THEN
  imb_unfold_tac THEN imb_env_tac THEN imb_abbrev_tac THEN
  imb_zf1_tac THEN imb_known_tac THEN imb_out_tac THEN imb_outconn_tac THEN
  imb_zfk_tac `(io:int64,iol:num)` `(io:int64,iol:num)` THEN
  imb_zfk_tac `(ka:int64,kl:num)` `(ka:int64,kl:num)` THEN
  imb_zff_tac 1769 19 THEN imb_zff_tac 1789 3 THEN imb_zff_tac 1896 4 THEN
  imb_zff_tac 1908 1 THEN imb_zff_tac 2104 8 THEN imb_zfloc_tac THEN
  imb_zfout_tac THEN
  imb_params_tac THEN imb_pb_tac THEN imb_zf2_tac THEN imb_env5_tac THEN
  imb_pkg_tac THEN imb_zrio_tac THEN imb_ties_tac THEN imb_split_tac THEN
  imb_hb_nz_tac THEN
  REWRITE_TAC[s2n_ims_rest; s2n_drv_mem] THEN REPEAT CONJ_TAC THEN
  imb_fin_tac);;
