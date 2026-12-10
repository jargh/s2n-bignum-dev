(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* S2N_L972K_BLIND0: THE PARTS OF THE INVARIANT THAT THE TAIL L972 OF THE    *)
(* WRITE PASS KEEPS (s2n_l972k_kept1 of s2n_l972k_spec.ml) HOLD AT EVERY     *)
(* STATE THAT AGREES WITH THE ENTRY STATE OUTSIDE THE 25 REGIONS THAT THE    *)
(* TAIL WRITES (s2n_l972_W of s2n_l972_kept_spec.ml) AND HAS THE FLAGS BYTE  *)
(* OF out OF s2n_l972k_oflags.                                               *)
(*                                                                           *)
(* The argument is that of S2N_HFR_KBLIND (s2n_hsl_finish_read_kept_proof.   *)
(* ml) for the zone of s2n_l972_zone.ml: the written regions are apart from  *)
(* the zone (S2N_L972K_ZF), each part reads inside the zone (the             *)
(* classification lemmas of s2n_l972_gen.ml, built for the zone below), so   *)
(* the two states agree on its read set, and the agreement lemma of the part *)
(* gives its transfer. The facts about the entry state that the lemmas need  *)
(* are the connection, the hashes and the secure parameters as live blocks,  *)
(* the stuffers of s2n_int_bufs with their cursors, the facts about the      *)
(* blobs of handshake.io and of out, the apartness of the holes and the      *)
(* package of facts about the blocks (s2n_hfrk_pkg), and the agreement of    *)
(* the two states in the form s2n_negw_agree. The eighteen conjuncts of      *)
(* s2n_l972k_kept1 are the fifteen parts of the table (l972k_build_table),   *)
(* the two ties of the region of the callbacks and the equation of the       *)
(* pending input.                                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_kept_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_zone.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_gen.ml";;

(* ------------------------------------------------------------------------- *)
(* The transfer lemmas of the zone of the tail.                              *)
(* ------------------------------------------------------------------------- *)

let (l972k_tbl,l972k_tie,l972k_pend,l972k_unc) =
  l972k_build_table l972k_cp hfrk_k l972k_sel;;

let () = if l972k_unc <> [] || l972k_tie = None
         then failwith "the zone of the tail L972: uncovered parts";;

let l972k_tie_thm = match l972k_tie with
    Some t -> t | None -> failwith "l972k_tie";;

(* ------------------------------------------------------------------------- *)
(* The facts about the entry state.                                          *)
(* ------------------------------------------------------------------------- *)

(* the stuffers of s2n_int_bufs as assumptions *)
let l972k_stuffers_tac : tactic =
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_bufs" th then
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_bufs; ALL; S2N_WORD_ADD_NEST; LET_DEF;
                       LET_END_DEF] th)))
    else NO_TAC);;

(* the cursor facts of the stuffer at off: hwm <= size and size < 2^64 *)
let l972k_stuffer_facts (off:int) : tactic =
  let rd32 ofs = "val(read (memory :> bytes32 (word_add conn (word " ^
               string_of_int ofs ^ "))) (s:armstate))" in
  SUBGOAL_THEN (parse_term (rd32 (off + 32) ^ " <= " ^ rd32 (off + 8)))
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_stuffer" th &&
        can (find_term (fun t -> t = mk_small_numeral off)) (concl th)
      then MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_stuffer; LET_DEF; LET_END_DEF;
                       S2N_WORD_ADD_NEST] th))
      else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (parse_term (rd32 (off + 8) ^ " < 2 EXP 64")) ASSUME_TAC THENL
   [MP_TAC(SPECL [parse_term ("word_add (conn:int64) (word " ^
                              string_of_int (off + 8) ^ ")");
                  `s:armstate`] S2N_RD32_LT) THEN ARITH_TAC;
    ALL_TAC];;

let l972k_msgs = `tls_ev_msgs (APPEND (tls_g_tr (g:tls_ghost)) (tls_g_fl g))`;;

(* the bit alloced of out, from the shape of the heap part *)
let l972k_bit0_tac : tactic =
  SUBGOAL_THEN `bit 0 (read (memory :> bytes8
                  (word_add conn (word 1788))) (s:armstate))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun hp -> if negw_has_head "s2n_int_heap" hp then
       MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_heap; s2n_int_shape; LET_DEF; LET_END_DEF]
            hp)) else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* the facts of the blob of handshake.io from s2n_int_hio *)
let l972k_iofacts_tac : tactic =
  SUBGOAL_THEN `(read (memory :> bytes64 (word_add conn (word 1872)))
                      (s:armstate) = word 0
                    ==> val(read (memory :> bytes32
                              (word_add conn (word 1904))) s) = 0) /\
                   (~(read (memory :> bytes64 (word_add conn (word 1872)))
                        (s:armstate) = word 0)
                    ==> MEM (read (memory :> bytes64
                               (word_add conn (word 1872))) s,
                             val(read (memory :> bytes32
                                  (word_add conn (word 1880))) s))
                            ((live:H->(int64#num)list) h) /\
                        ~(read (memory :> bytes64 (word_add conn (word 1872)))
                            s = conn) /\
                        17413 <= val(read (memory :> bytes32
                                  (word_add conn (word 1880))) s))`
       ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_hio" th then
         MP_TAC(REWRITE_RULE[s2n_int_hio; LET_DEF; LET_END_DEF] th)
         else NO_TAC) THEN
      STRIP_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      ALL_TAC];;

(* the facts of the blob of out *)
let l972k_outfacts_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
        `live:H->(int64#num)list`; `h:H`; l972k_msgs; `s:armstate`]
        S2N_L972K_OUT_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

(* the apartness of the owned blocks from the holes, and the package *)
let l972k_pkg_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
        `live:H->(int64#num)list`; `h:H`; l972k_msgs; `s:armstate`]
        S2N_L972K_APART_OF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `cfg:tls_cfg`; l972k_msgs;
        `conn:int64`; l972k_cp; hfrk_k; `live:H->(int64#num)list`; `h:H`;
        `s2n_l972k_hb (conn:int64) (s:armstate)`; l972k_sel; `s:armstate`]
        S2N_HFRK_PKG_OF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[MEM]; REWRITE_TAC[MEM];
         REWRITE_TAC[MEM];
         MATCH_MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_L972K_HB_OWNED)
         THEN FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC];
       DISCH_TAC];;

let l972k_obd_t = `read (memory :> bytes64 (word_add conn (word 1752)))
                    (s:armstate)`
and l972k_obs_t = `val(read (memory :> bytes32 (word_add conn (word 1760)))
                      (s:armstate))`
and l972k_ohwm_t = `val(read (memory :> bytes32 (word_add conn (word 1784)))
                      (s:armstate))`;;

(* the blob of out: NULL data has high water mark 0 *)
let l972k_ohwm_tac : tactic =
  SUBGOAL_THEN `read (memory :> bytes64 (word_add conn (word 1752)))
                  (s:armstate) = word 0
                ==> val(read (memory :> bytes32
                          (word_add conn (word 1784))) s) = 0` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        aconv (lhand(concl th)) `read (memory :> bytes64
          (word_add conn (word 1752))) (s:armstate) = word 0`
      then MP_TAC(MP th (ASSUME `read (memory :> bytes64
          (word_add conn (word 1752))) (s:armstate) = word 0`))
      else NO_TAC) THEN
    FIRST_ASSUM(fun th -> if is_binary "<=" (concl th) &&
        aconv (lhand(concl th)) l972k_ohwm_t then MP_TAC th else NO_TAC) THEN
    ARITH_TAC;
    ALL_TAC];;

(* the facts that the holes contain the blobs *)
let l972k_hbmem_tac : tactic =
  FIRST_X_ASSUM(fun th -> if is_conj(concl th) &&
        can (find_term (fun t -> t = `17413`)) (concl th)
      then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if is_conj(concl th) &&
        can (find_term (fun t -> t = `496`)) (concl th) &&
        not (can (find_term (fun t -> t = `17413`)) (concl th))
      then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_L972K_HB_MEM) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let l972k_zf_inst_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
        `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `conn:int64`; hfrk_hs_t; hfrk_sec_t; hfrk_iod_t; hfrk_ios_t;
        hfrk_hwm_t; l972k_obd_t; l972k_obs_t; l972k_ohwm_t;
        `s2n_l972k_hb (conn:int64) (s:armstate)`] S2N_L972K_ZF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN
       FIRST [FIRST_ASSUM ACCEPT_TAC;
              DISCH_TAC THEN
              hfrk_discharge_tac `~(read (memory :> bytes64
                 (word_add conn (word 1872))) (s:armstate) = word 0)` THEN
              ASM_REWRITE_TAC[] THEN NO_TAC;
              DISCH_TAC THEN
              hfrk_discharge_tac `~(read (memory :> bytes64
                 (word_add conn (word 1752))) (s:armstate) = word 0)` THEN
              ASM_REWRITE_TAC[] THEN NO_TAC];
       DISCH_TAC];;

(* the part of s2n_int_bufs without the stuffers out and handshake.io *)
let S2N_L972K_BUFS_KEEP = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s ==> s2n_l972_int_bufs_keep conn live h s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_bufs; s2n_l972_int_bufs_keep; ALL]
  THEN CONV_TAC TAUT);;

(* the agreement, the part of the stuffers, and the pointers *)
let l972k_misc_tac : tactic =
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "s2n_l972_W"
                                 with Failure _ -> false)) (concl th)
      then ASSUME_TAC(REWRITE_RULE[GSYM s2n_negw_agree] th) else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_int_bufs" th then
        ASSUME_TAC(MATCH_MP (SPECL [`conn:int64`;
          `live:H->(int64#num)list`; `h:H`; `s:armstate`]
          S2N_L972K_BUFS_KEEP) th)
      else NO_TAC) THEN
  SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
        `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `conn:int64`] S2N_HFRK_NONNULL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  ASSUME_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_L972K_HB_NONNULL);;

(* the invariant of the drivers is split into its parts *)
let l972k_unfold_tac : tactic =
  negw_fl_unfold "s2n_drv_inv" [s2n_drv_inv] THEN
  negw_fl_unfold "s2n_drv_core" [s2n_drv_core] THEN
  negw_fl_unfold "s2n_drv_mem" [s2n_drv_mem] THEN
  negw_fl_unfold "s2n_drv_int_core" [s2n_drv_int_core];;

(* the facts that the transfer lemmas need: the blocks, the stuffers, the   *)
(* blobs, the package, the zone and the agreement                           *)
let l972k_prep_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN l972k_unfold_tac THEN
  hfrk_blocks_tac THEN l972k_stuffers_tac THEN
  l972k_stuffer_facts 1872 THEN l972k_stuffer_facts 1752 THEN
  l972k_bit0_tac THEN l972k_iofacts_tac THEN l972k_outfacts_tac THEN
  l972k_pkg_tac THEN l972k_ohwm_tac THEN l972k_hbmem_tac THEN
  l972k_zf_inst_tac THEN l972k_misc_tac;;

(* ------------------------------------------------------------------------- *)
(* The proof: every conjunct of s2n_l972k_kept1 by its transfer lemma.       *)
(* ------------------------------------------------------------------------- *)

let l972k_transfer_tac : tactic =
  REWRITE_TAC[s2n_l972k_kept1] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_IKH_XFER_TAC l972k_tbl;
         S2N_XFER_TAC l972k_pend;
         S2N_XFER_TAC l972k_tie_thm];;

let S2N_L972K_BLIND0_PROVED = prove(S2N_L972K_BLIND0_STMT,
  l972k_prep_tac THEN l972k_transfer_tac);;
