(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BLINDNESS OF THE REST OF THE INVARIANT TO THE MESSAGE SEND THAT       *)
(* ALLOCATES THE OUTPUT BUFFER (S2N_IMS_BLIND_K4 of s2n_imw_ms_spec.ml): the *)
(* proof. It is the proof of S2N_IMS_BLIND (s2n_imw_ms_blind_proof.ml) for   *)
(* the zone of s2n_imw_ms_blind_k4_lib.ml: the blob of out is NULL before    *)
(* the call, so the crypto parameter blocks are the only holes of the zone,  *)
(* and the facts about the blob are those of the empty region; the heap part *)
(* is transferred by S2N_IMK_HEAP (the new block is apart from the live      *)
(* blocks of the old heap and does not wrap around the address space), the   *)
(* other parts by the table imk_tbl.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_blind_k4_lib.ml";;

let imk_unfold_tac : tactic =
  negw_fl_unfold "s2n_drv_inv" [s2n_drv_inv] THEN
  negw_fl_unfold "s2n_drv_core" [s2n_drv_core] THEN
  negw_fl_unfold "s2n_drv_mem" [s2n_drv_mem] THEN
  negw_fl_unfold "s2n_drv_int_core" [s2n_drv_int_core];;

let imk_env_tac : tactic =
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

let imk_k0 = `[word 0:int64,4096; word pc,846976; word(pc + 1016080),205832]`;;

let imk_hb = `[]:(int64#num)list`;;

let imk_z = vsubst [imk_cp,`CP:(num#num)list`; imk_k0,`K:(int64#num)list`;
                    imk_hb,`HB:(int64#num)list`];;

let imk_cpb = `ALL (\p. FST p + SND p <= s2n_connection_size) ([(0,1752);
  (1788,1); (1792,104); (1900,8); (1909,195); (2112,2168)]:(num#num)list)`;;

let imk_known_tac : tactic =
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

let imk_zf1_tac : tactic =
  SUBGOAL_THEN imk_cpb ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN (imk_z `s2n_ikh_zf (conn:int64) CP K
      (FILTER (\b. ~(MEM b HB)) ((live:H->(int64#num)list) (h:H)))
      [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
       tlsb:int64,36; blocked:int64,4; eloc:int64,4]`) ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; imk_cp; imk_k0; `live:H->(int64#num)list`;
                  `h:H`; imk_hb;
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

let imk_out_tac : tactic =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_heap" th then
      MP_TAC(MATCH_MP S2N_IMB_OUT_FACTS th) else NO_TAC) THEN
  REWRITE_TAC[ASSUME `read (memory :> bytes64 (word_add (conn:int64) (word
    1752))) (s:armstate) = word 0`] THEN
  STRIP_TAC;;

(* ---- stage 3: the regions of the window one by one ---- *)
let imk_zone_of w = imk_z (subst [w,`WW:int64#num`]
  `ALL (nonoverlapping (WW:int64#num))
     (s2n_ikh_zone (conn:int64) CP K
       (FILTER (\b. ~(MEM b HB)) ((live:H->(int64#num)list) (h:H))))`);;

let imk_zfk_tac (k0:term) (w:term) : tactic =
  SUBGOAL_THEN (imk_zone_of w) ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; imk_cp; imk_k0; `live:H->(int64#num)list`;
                  `h:H`; imk_hb; k0; w] S2N_IKH_ZF_KNOWN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if aconv (concl th) (imk_z (subst [k0,`KK:int64#num`] `ALL (\x.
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
        FIRST_ASSUM(fun th -> if aconv (concl th) imk_cpb then ACCEPT_TAC th
          else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let imk_zff_tac (wk:int) (wn:int) : tactic =
  let wkt = mk_small_numeral wk and wnt = mk_small_numeral wn in
  SUBGOAL_THEN (imk_zone_of
    (mk_pair(mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
    mk_comb(`word:num->int64`, wkt)), wnt))) ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; imk_cp; imk_k0; `live:H->(int64#num)list`;
                  `h:H`; imk_hb; wkt; wnt] S2N_IKH_ZF_FIELD) THEN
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

(* ---- stage 4: the local ---- *)
let imk_loc = `(word_add (stackpointer:int64) (word 120),4)`;;

let imk_zfloc_tac : tactic =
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
  SUBGOAL_THEN (imk_zone_of imk_loc) ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; imk_cp; imk_k0; `live:H->(int64#num)list`;
                  `h:H`; imk_hb; imk_loc] S2N_IKH_ZF_OLD1) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                      `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                      `regions:(int64#num)list`; imk_loc] S2N_ZONE_APART_X)
                        THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN ACCEPT_TAC];
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(fun th -> if aconv (concl th) imk_cpb then ACCEPT_TAC th
          else NO_TAC);
        REWRITE_TAC[ALL; MEM; s2n_negw_known] THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let imk_nz168 = `~(read (memory :> bytes64 (word_add (conn:int64) (word 168)))
  (s:armstate) = word 0)`;;

let imk_nz176 = `~(read (memory :> bytes64 (word_add (conn:int64) (word 176)))
  (s:armstate) = word 0)`;;

let imk_ini_rd = `read (memory :> bytes64 (word_add (conn:int64) (word 168)))
  (s:armstate)`;;

let imk_sec_rd = `read (memory :> bytes64 (word_add (conn:int64) (word 176)))
  (s:armstate)`;;

let imk_b1 = `(read (memory :> bytes64 (word_add (conn:int64) (word 168)))
  (s:armstate),952)`;;

let imk_b2 = `(read (memory :> bytes64 (word_add (conn:int64) (word 176)))
  (s:armstate),952)`;;

let imk_p1 = `(read (memory :> bytes64 (word_add (conn:int64) (word 168)))
  (s:armstate),936)`;;

let imk_p2 = `(read (memory :> bytes64 (word_add (conn:int64) (word 176)))
  (s:armstate),936)`;;

let imk_hb2 = `[(read (memory :> bytes64 (word_add (conn:int64) (word 168)))
     (s:armstate),952);
   (read (memory :> bytes64 (word_add (conn:int64) (word 176)))
     (s:armstate),952)]`;;

let imk_cblk = `(conn:int64,s2n_connection_size)`;;

let imk_fact (asl:(string*thm)list) (t:term) : thm =
  snd(find (fun (_,th) -> aconv (concl th) t) asl);;

(* the facts about the owned blocks: the blob of out is the empty region at
   NULL (data NULL, size 0), the crypto parameter blocks are the two holes *)
let imk_all_tl (th:thm) : thm =
  CONJUNCT2 (CONV_RULE (REWR_CONV (CONJUNCT2 ALL)) th);;

let imk_params_tac : tactic =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_aead" th then
      let nz = MATCH_MP S2N_IMB_AEAD_PARAMS th in
      MAP_EVERY ASSUME_TAC [CONJUNCT2 nz; CONJUNCT1 nz]
    else NO_TAC) THEN
  (fun (asl,w) ->
    let od = imk_fact asl `read (memory :> bytes64 (word_add (conn:int64) (word
      1752))) (s:armstate) = word 0`
    and os = imk_fact asl `val (read (memory :> bytes32 (word_add (conn:int64)
      (word 1760))) (s:armstate)) = 0` in
    let hp = snd(find (fun (_,th) -> negw_has_head "s2n_int_heap" th) asl) in
    let nz = CONJ hp (CONJ (imk_fact asl imk_nz168) (imk_fact asl imk_nz176))
      in
    let of_ = MATCH_MP S2N_IMB_OWNED_FACTS nz
    and pi = MATCH_MP S2N_IMB_PKG_INPUTS nz in
    let pis = map (REWRITE_RULE[od; os]) (CONJUNCTS pi) in
    let own2 = imk_all_tl (el 0 pis)
    and apart2 = MATCH_MP S2N_IMK_APART_TL (el 1 pis) in
    MAP_EVERY ASSUME_TAC
      (map (REWRITE_RULE[od; os]) (CONJUNCTS of_) @ [own2; apart2]) (asl,w));;

let imk_nov = `nonoverlapping:int64#num->int64#num->bool`;;

let imk_mk_nov a b = mk_comb(mk_comb(imk_nov,a),b);;

(* the four facts about the crypto parameter blocks *)
let imk_pb_tac : tactic = fun (asl,w) ->
  let f a b = imk_fact asl (imk_mk_nov a b) in
  let th = MP (SPECL [`conn:int64`; imk_ini_rd; imk_sec_rd]
    S2N_IMK_PARAM_BLOCKS)
    (end_itlist CONJ [f imk_cblk imk_b1; f imk_cblk imk_b2]) in
  MAP_EVERY ASSUME_TAC (CONJUNCTS th) (asl,w);;

let imk_live = `(live:H->(int64#num)list) (h:H)`;;

let imk_w2_terms =
  [`(word_sub (stackpointer:int64) (word(sk + n)),sk + n)`;
   `(tlsb:int64,36)`; `(word_add (stackpointer:int64) (word 120),4)`;
   `(eloc:int64,4)`; `(io:int64,iol:num)`;
   `(word_add (conn:int64) (word 1752),36)`;
   `(word_add (conn:int64) (word 1789),3)`;
   `(word_add (conn:int64) (word 1896),4)`;
   `(word_add (conn:int64) (word 1908),1)`;
   `(word_add (conn:int64) (word 2104),8)`;
   `(ka:int64,kl:num)`];;

let imk_tail1 = `(word_add (read (memory :> bytes64 (word_add (conn:int64)
  (word 168))) (s:armstate)) (word 936),16)`;;

let imk_tail2 = `(word_add (read (memory :> bytes64 (word_add (conn:int64)
  (word 176))) (s:armstate)) (word 936),16)`;;

let imk_w2 = mk_list(imk_w2_terms @ [imk_tail1; imk_tail2], `:int64#num`);;

let imk_l1 = `FILTER (\b. ~(MEM b ([]:(int64#num)list)))
  ((live:H->(int64#num)list) (h:H))`;;

let imk_l2 = vsubst [imk_hb2,`HB:(int64#num)list`] `FILTER (\b. ~(MEM b HB))
  ((live:H->(int64#num)list) (h:H))`;;

let imk_zone k l = list_mk_icomb "s2n_ikh_zone" [`conn:int64`; imk_cp; k; l];;

let imk_zmid = imk_zone imk_k0 imk_l1;;

let imk_z2 = imk_zone imb_kk imk_l2;;

let imk_all_nov w z =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    mk_comb(imk_nov, w)), z);;

let imk_mem x l = mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`, x),
  l);;

let imk_live_t = `(live:H->(int64#num)list) (h:H)`;;

let imk_tail_in (p:term) (b:term) : thm =
  (* contained (word_add p (word 936),16) (p,952) *)
  MP (SPECL [p; `936`; `16`; `952`] S2N_NEGW_CONTAINED_OFF)
     (EQT_ELIM(NUM_REDUCE_CONV `936 + 16 <= 952 /\ 952 < 2 EXP 64`));;

(* the theorem  s2n_ikh_zf conn CP K'' L2 W2  from the facts of the stages *)
let imk_zf2_thm (asl:(string*thm)list) : thm list =
  let f t = imk_fact asl t in
  let mem1 = f (imk_mem imk_b1 imk_live_t) and mem2 = f (imk_mem imk_b2
    imk_live_t) in
  let ne3 = f (mk_neg(mk_eq(imk_b1,imk_cblk))) and ne4 = f
    (mk_neg(mk_eq(imk_b2,imk_cblk)))
  and c1 = f
    (mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,imk_p1),imk_b1))
  and c2 = f
    (mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,imk_p2),imk_b2)) in
  let core = CONJUNCTS (REWRITE_RULE[s2n_ikh_zf; ALL]
      (snd(find (fun (_,th) -> negw_has_head "s2n_ikh_zf" th) asl))) in
  let olds = core @ map snd asl in
  let old_fact w = REWRITE_RULE[S2N_IMK_FILTER_NIL]
    (find (fun th -> aconv (concl th) (imk_all_nov w imk_zmid)) olds) in
  let mono w =
    let inst = REWRITE_RULE[APPEND] (SPECL
      [`conn:int64`; imk_cp; imk_k0; `live:H->(int64#num)list`; `h:H`;
       imk_b1; imk_b2; imk_p1; imk_p2; w] S2N_IMK_ZONE_MONO) in
    MP inst (end_itlist CONJ [old_fact w; mem1; mem2; ne3; ne4; c1; c2]) in
  let facts12 = map mono imk_w2_terms in
  (* the tails: inside the blocks, which are holes of the zone *)
  let nov_k0_b (b:term) (memb:thm) : thm =
    let all5 = f `ALL (\b. ALL (\x. nonoverlapping x b) (s2n_negw_known pc ka
      kl io iol)) ((live:H->(int64#num)list) (h:H))` in
    let sp = CONV_RULE(DEPTH_CONV BETA_CONV)
               (MP (SPEC b (ONCE_REWRITE_RULE[GSYM ALL_MEM] all5)) memb) in
    let cs = CONJUNCTS (REWRITE_RULE[s2n_negw_known; ALL] sp) in
    let ant = mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
      mk_abs(`x:int64#num`, imk_mk_nov `x:int64#num` b)), imk_k0) in
    let conv = REWRITE_CONV[ALL] ant in
    EQ_MP (SYM conv) (end_itlist CONJ [el 0 cs; el 1 cs; el 2 cs]) in
  let pw = f `PAIRWISE nonoverlapping ((live:H->(int64#num)list) (h:H))` in
  let memc = f (imk_mem imk_cblk imk_live_t) in
  let cpb = f imk_cpb in
  let memhb (b:term) : thm =
    EQT_ELIM(REWRITE_CONV[MEM] (imk_mem b imk_hb2)) in
  let nov_b1_b2 = f (imk_mk_nov imk_b1 imk_b2) in
  let sym th = ONCE_REWRITE_RULE[S2N_NEGW_NONOV_SYM] th in
  let nov_sub (w:term) (b:term) (r:term) (th:thm) (cth:thm) : thm =
    MP (SPECL [w; b; r] S2N_IMB_NOV_SUB2) (CONJ th cth) in
  let tail (rd:term) (b:term) (memb:thm) (neb:thm) (t:term) (p_own:term)
           (nov_own:thm) (nov_oth:thm) (p_oth:term) : thm =
    let cont = MP (SPECL [rd; `936`; `16`; `952`] S2N_NEGW_CONTAINED_OFF)
                  (EQT_ELIM(NUM_REDUCE_CONV `936 + 16 <= 952 /\ 952 < 2 EXP
                    64`)) in
    let hole = MP (SPECL [`conn:int64`; imk_cp; imk_k0;
      `live:H->(int64#num)list`;
                          `h:H`; imk_hb2; b; t] S2N_IKH_ZF_HOLE)
      (end_itlist CONJ [pw; memb; memhb b; cont; neb; memc; nov_k0_b b memb;
        cpb]) in
    let add = MP (SPECL [`conn:int64`; imk_cp; imk_k0; imk_p1; imk_p2; imk_l2;
      t]
                        S2N_IMB_ZONE_ADD2)
      (end_itlist CONJ [hole; nov_own; nov_oth]) in
    REWRITE_RULE[APPEND] add in
  (* tail1 against p1 and p2; tail2 against p1 and p2 *)
  let t1_p1 = SPEC imk_ini_rd S2N_IMB_TAIL_PREFIX in
  let t2_p2 = SPEC imk_sec_rd S2N_IMB_TAIL_PREFIX in
  let cont1 = MP (SPECL [imk_ini_rd; `936`; `16`; `952`]
    S2N_NEGW_CONTAINED_OFF)
                 (EQT_ELIM(NUM_REDUCE_CONV `936 + 16 <= 952 /\ 952 < 2 EXP
                   64`)) in
  let cont2 = MP (SPECL [imk_sec_rd; `936`; `16`; `952`]
    S2N_NEGW_CONTAINED_OFF)
                 (EQT_ELIM(NUM_REDUCE_CONV `936 + 16 <= 952 /\ 952 < 2 EXP
                   64`)) in
  (* tail1 against p2: b1 against b2, p2 inside b2, tail1 inside b1 *)
  let b1_p2 = nov_sub imk_b1 imk_b2 imk_p2 nov_b1_b2 c2 in
  let p2_t1 = nov_sub imk_p2 imk_b1 imk_tail1 (sym b1_p2) cont1 in
  let t1_p2 = sym p2_t1 in
  let b2_p1 = nov_sub imk_b2 imk_b1 imk_p1 (sym nov_b1_b2) c1 in
  let p1_t2 = nov_sub imk_p1 imk_b2 imk_tail2 (sym b2_p1) cont2 in
  let t2_p1 = sym p1_t2 in
  let tail1_th = tail imk_ini_rd imk_b1 mem1 ne3 imk_tail1 imk_p1 t1_p1 t1_p2
    imk_p2 in
  let tail2_th = tail imk_sec_rd imk_b2 mem2 ne4 imk_tail2 imk_p2 t2_p1 t2_p2
    imk_p1 in
  facts12 @ [tail1_th; tail2_th];;

let imk_zf2_term = list_mk_icomb "s2n_ikh_zf" [`conn:int64`; imk_cp; imb_kk;
  imk_l2; imk_w2];;

let imk_zf2_tac : tactic = fun (asl,w) ->
  let thms = imk_zf2_thm asl in
  let conv = REWRITE_CONV[s2n_ikh_zf; ALL] imk_zf2_term in
  let th = EQ_MP (SYM conv) (end_itlist CONJ thms) in
  ASSUME_TAC th (asl,w);;

let imk_carves = `s2n_hsee_carves (bl:(int64#num)list)
  (regions:(int64#num)list)`;;

let imk_carves_live = `s2n_hsee_carves_live (live:H->(int64#num)list)
  (bl:(int64#num)list) (h:H)`;;

(* the byte-wise agreement of the statement for the window without the     *)
(* connection pieces that are kept                                          *)
let imk_bag_tac : tactic = fun (asl,w) ->
  let t1 = `word_add (read (memory :> bytes64 (word_add (conn:int64) (word
    168))) (s:armstate)) (word 936)`
  and t2 = `word_add (read (memory :> bytes64 (word_add (conn:int64) (word
    176))) (s:armstate)) (word 936)` in
  let inst = SPECL [`stackpointer:int64`; `sk:num`; `n:num`; `tlsb:int64`;
    `eloc:int64`; `io:int64`; `iol:num`; `conn:int64`; `ka:int64`; `kl:num`;
    t1; t2; imk_carves; imk_carves_live;
    `s:armstate`; `s':armstate`] S2N_IMK_BAG in
  let (ant,_) = dest_imp (concl inst) in
  let facts = map (fun t -> imk_fact asl t) (conjuncts ant) in
  ASSUME_TAC (MP inst (end_itlist CONJ facts)) (asl,w);;

let imk_page = `(word 0:int64,4096)`;;

let imk_page1 = `(word 0:int64,1)`;;

let imk_ivlist = `(live:H->(int64#num)list) (h:H)`;;

(* the facts of the environment about the regions of the allocator *)
let imk_env5_tac : tactic = fun (asl,w) ->
  let env = snd(find (fun (_,th) -> negw_has_head "s2n_srv_env_hyp" th) asl) in
  let hr = imk_fact asl `(heap_repr:H->armstate->bool) (h:H) (s:armstate)` in
  let th = SPEC_ALL (MATCH_MP S2N_IMB_ENV_FACTS5 (CONJ env hr)) in
  let cs = CONJUNCTS th in
  let c1 = MP (SPECL [imk_page; imk_page1; `regions:(int64#num)list`]
    S2N_IMB_ALL_NOV_SUB)
               (CONJ (el 0 cs) S2N_IMB_PAGE1) in
  MAP_EVERY ASSUME_TAC (c1 :: cs) (asl,w);;

let imk_kmem (t:term) : thm =
  EQT_ELIM(REWRITE_CONV[MEM] (imk_mem t imb_kk));;

(* the package of the facts about the blocks, for the zone with the prefixes *)
let imk_pkg_tac : tactic = fun (asl,w) ->
  let hp = snd(find (fun (_,th) -> negw_has_head "s2n_int_heap" th) asl) in
  let args = snd(strip_comb (concl hp)) in
  let (pc,cfg,conn,live,h,ms,s) = (match args with
      [a;b;c;d;e;g;i] -> (a,b,c,d,e,g,i) | _ -> failwith "imk_pkg_tac: heap")
        in
  let owned = snd(find (fun (_,th) -> ikh_head_is "ALL" (concl th) &&
      ikh_has_const "s2n_owned" (concl th) && ikh_has_const "MEM" (concl th) &&
      not (ikh_has_const "SND" (concl th)) &&
      (try rand(concl th) = imk_hb2 with _ -> false)) asl) in
  let apart = snd(find (fun (_,th) -> negw_has_head "s2n_imb_apart" th) asl) in
  let th = SPECL [pc; `ka:int64`; `kl:num`; cfg; ms; conn; imk_cp; imb_kk;
    live;
                  h; imk_hb2; imb_sel; s] S2N_IMB_PKG_OF in
  let pk = MP th (end_itlist CONJ [hp; imk_kmem `(word 0:int64,4096)`;
                   imk_kmem `(word pc:int64,846976)`;
                   imk_kmem `(word(pc + 1016080):int64,205832)`; owned; apart])
                     in
  ASSUME_TAC pk (asl,w);;

let imk_live_rio_tm = `!b:int64#num. MEM b ((live:H->(int64#num)list) (h:H))
    ==> ALL (nonoverlapping b) (s2n_hsee_carves (bl:(int64#num)list)
      (regions:(int64#num)list)) \/
        EX (contained b) (s2n_hsee_carves_live live bl h)`;;

let imk_zrio_tm =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    `\z:int64#num. ALL (nonoverlapping z) (s2n_hsee_carves (bl:(int64#num)list)
      (regions:(int64#num)list)) \/ EX (contained z) (s2n_hsee_carves_live
      (live:H->(int64#num)list) bl (h:H))`), imk_z2);;

let imk_zrio_tac : tactic =
  SUBGOAL_THEN imk_live_rio_tm ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC S2N_IMB_LIVE_RIO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN imk_zrio_tm ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; imk_cp; imb_kk; imk_l2; imk_carves;
                  imk_carves_live] S2N_IMB_ZONE_RIO) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if aconv (concl th) imk_cpb then ACCEPT_TAC th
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
          MATCH_MP_TAC S2N_IMB_RIO_SUB THEN EXISTS_TAC imk_b1 THEN
          CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM(fun th ->
              if aconv (concl th) imk_live_rio_tm then
                ACCEPT_TAC(MP (SPEC imk_b1 th)
                  (ASSUME (imk_mem imk_b1 imk_live_t)))
              else NO_TAC)];
          MATCH_MP_TAC S2N_IMB_RIO_SUB THEN EXISTS_TAC imk_b2 THEN
          CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM(fun th ->
              if aconv (concl th) imk_live_rio_tm then
                ACCEPT_TAC(MP (SPEC imk_b2 th)
                  (ASSUME (imk_mem imk_b2 imk_live_t)))
              else NO_TAC)]];
        ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN REWRITE_TAC[MEM_FILTER] THEN
        X_GEN_TAC `b:int64#num` THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th ->
          if aconv (concl th) imk_live_rio_tm then
            ACCEPT_TAC(MP (SPEC `b:int64#num` th)
              (ASSUME (imk_mem `b:int64#num` imk_live_t)))
          else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let imk_ka_s' = `read (memory :> bytes(ka:int64,kl:num)) (s':armstate)`;;

let imk_ka_s = `read (memory :> bytes(ka:int64,kl:num)) (s:armstate)`;;

let imk_ties_tac : tactic = fun (asl,w) ->
  let env = snd(find (fun (_,th) -> negw_has_head "s2n_srv_env_hyp" th) asl) in
  let th1 = SPEC_ALL (MATCH_MP S2N_IMB_ENV_TIES env) in
  let th2 = INST [imk_ka_s',`m1:num`; imk_ka_s,`m2:num`] th1 in
  let prem = imk_fact asl `(ao:num->L) (read (memory :> bytes(ka:int64,kl:num))
    (s':armstate)) =
                           ao (read (memory :> bytes(ka,kl)) (s:armstate))` in
  MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th2 prem)) (asl,w);;

let imk_hb_nz_tm = vsubst [imk_hb2,`HB:(int64#num)list`] `ALL (\hb:int64#num.
  ~(FST hb = word 0)) HB`;;

let imk_hb_nz_tac : tactic =
  SUBGOAL_THEN imk_hb_nz_tm ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST] THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let imk_fin_tac : tactic = fun (asl,w) ->
  let (h0,_) = strip_comb w in
  let name = (try fst(dest_const h0) with _ -> "") in
  let name = if name = "=" then "pending_in_eq" else name in
  let xf = assoc name imk_tbl in
  let mono lem =
    (MATCH_MP_TAC lem THEN EXISTS_TAC `h:H` THEN CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC; S2N_XFER_TAC xf]) in
  (match name with
     "s2n_ims_bufs" -> mono S2N_IMB_BUFS_MONO
   | "s2n_int_ch" -> mono S2N_IMB_CH_MONO
   | "s2n_int_heap" -> S2N_XFER_TAC xf
   | _ -> S2N_XFER_TAC xf) (asl,w);;

(* the split parts of the buffers and the misc part, as rest has them *)
let imk_split_tac : tactic = fun (asl,w) ->
  let f hd_ = snd(find (fun (_,th) -> negw_has_head hd_ th) asl) in
  let mb = REWRITE_RULE[S2N_IMS_MISC_SPLIT] (f "s2n_int_misc")
  and bf = REWRITE_RULE[S2N_IMS_BUFS_SPLIT] (f "s2n_int_bufs") in
  MAP_EVERY ASSUME_TAC (CONJUNCTS mb @ CONJUNCTS bf) (asl,w);;

(* the flags byte of out is 3 before the call (the part s2n_int_out) and after
   it (the statement): the same *)
let imk_flags_tac : tactic = fun (asl,w) ->
  let io_th = snd(find (fun (_,th) -> negw_has_head "s2n_int_out" th) asl) in
  let th = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[s2n_int_out; LET_DEF; LET_END_DEF; S2N_WORD_ADD_NEST] io_th)
      in
  let fl = el 0 (CONJUNCTS th) in
  let a' = imk_fact asl `read (memory :> bytes8 (word_add (conn:int64)
    (word 1788))) (s':armstate) = word 3` in
  MAP_EVERY ASSUME_TAC [fl; TRANS a' (SYM fl)] (asl,w);;

(* the new block does not wrap around the address space *)
let imk_nowrap_tac : tactic =
  MP_TAC(INST [`h':H`,`h2:H`; `s':armstate`,`s2:armstate`;
               `ob:int64`,`ob2:int64`; `nb:num`,`nb2:num`]
             (SPEC_ALL S2N_IMK_NEW_NOWRAP)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC];;

let S2N_IMS_BLIND_K4 = prove(S2N_IMS_BLIND_K4_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  imk_unfold_tac THEN imk_flags_tac THEN imk_bag_tac THEN
  imk_env_tac THEN imk_nowrap_tac THEN
  imk_zf1_tac THEN imk_known_tac THEN imk_out_tac THEN
  imk_zfk_tac `(io:int64,iol:num)` `(io:int64,iol:num)` THEN
  imk_zfk_tac `(ka:int64,kl:num)` `(ka:int64,kl:num)` THEN
  imk_zff_tac 1752 36 THEN imk_zff_tac 1789 3 THEN imk_zff_tac 1896 4 THEN
  imk_zff_tac 1908 1 THEN imk_zff_tac 2104 8 THEN imk_zfloc_tac THEN
  imk_params_tac THEN imk_pb_tac THEN imk_zf2_tac THEN imk_env5_tac THEN
  imk_pkg_tac THEN imk_zrio_tac THEN imk_ties_tac THEN imk_split_tac THEN
  imk_hb_nz_tac THEN
  REWRITE_TAC[s2n_ims_rest; s2n_drv_mem] THEN REPEAT CONJ_TAC THEN
  imk_fin_tac);;
