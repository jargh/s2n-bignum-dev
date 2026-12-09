(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE HEAD INVARIANT AFTER THE ALERT AND THE WIPE IN THE PIECE T21 OF       *)
(* s2n_handshake_read_io, PROVED (S2N_RIO_ALERT_HEAD of s2n_rio_t21_spec.ml).*)
(*                                                                           *)
(* The head invariant at the ghost state g1 of the record read, at the state *)
(* s' after the alert fragment and the wipe, from the state s of the label   *)
(* (the invariant inside the call, s2n_rio_rdok) and the values that the     *)
(* callees leave in the regions that they write (s2n_rio_ah_after). By the   *)
(* split of the head invariant (S2N_MP_HEAD_SPLIT): the abstract conjuncts   *)
(* are those of g1 (the premises, the record is no handshake record:         *)
(* TLS_IN_HS_APPEND); the memory part K is that of the label                 *)
(* (S2N_RT21H_K_OF_REC, from the invariant inside the call) and holds at s'  *)
(* by the blindness lemma S2N_RT21_KBLIND (s2n_rio_t21_kblind_spec.ml,       *)
(* assumed: the regions are those of the frame; its antecedent is K and the  *)
(* stuffer part at the label, and bit 0 of the four flags bytes at s', which *)
(* the values that the callees leave keep); the stuffer part is re-proved    *)
(* from the new values: the fields of the stuffers that are not written have *)
(* those of s (the frame keeps the bytes outside its regions:                *)
(* S2N_RT21P_FRAME_BYTES, the apartness by S2N_RT21P_NOV3_TAC), and the      *)
(* written ones have the values of s2n_rio_ah_after (the cursors of the      *)
(* three stuffers are 0, `in` is empty, the flags bytes keep their bit 0).   *)
(* The bytes of handshake.io that the state of the stuffer reads are apart   *)
(* from the blobs that the wipe overwrites (S2N_RT21H_HIO: the header data   *)
(* is inline in the connection, handshake.io is an owned block, apart from   *)
(* the block of buffer_in that `in` views).                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_kblind_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_geom_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;

(* ------------------------------------------------------------------------- *)
(* Small lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

(* K at the state of the label from the invariant inside the call *)
let S2N_RT21H_K_OF_REC = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) hb d (s:armstate).
     s2n_rio_recm pc imp hs12 sm12 pkv ka kl cfg conn recvf sendf rctx sctx
       io iol inpf outpf live h g hb d s /\
     s2n_rio_recc pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g s
     ==> s2n_mp_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
           conn recvf sendf rctx sctx io iol inpf outpf live h g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rio_recm; s2n_rio_recc; s2n_drv_mem_mid; s2n_drv_int_core;
              S2N_MP_INT_HEAP_SPLIT; s2n_mp_K] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the bits of the flags bytes that the callees clear (the tainted bit) *)
let S2N_RT21H_BIT0 = prove
 (`!x:byte. (bit 0 (word_and x (word 251)) <=> bit 0 x)`,
  GEN_TAC THEN BITBLAST_TAC);;
let S2N_RT21H_BIT1 = prove
 (`!x:byte. (bit 1 (word_and x (word 251)) <=> bit 1 x)`,
  GEN_TAC THEN BITBLAST_TAC);;
let S2N_RT21H_BIT2 = prove
 (`!x:byte. ~bit 2 (word_and x (word 251))`,
  GEN_TAC THEN BITBLAST_TAC);;

let S2N_RT21H_BL0 = prove
 (`!(x:int64) (s:armstate). read (memory :> bytelist (x,0)) s = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bytelist_clauses; READ_COMPONENT_COMPOSE]);;

(* the bytes that a frame keeps are the list of bytes that it keeps *)
let S2N_RT21H_BL_KEEP = prove
 (`!(x:int64) k (s:armstate) (s':armstate).
     read (memory :> bytes(x,k)) s' = read (memory :> bytes(x,k)) s
     ==> read (memory :> bytelist(x,k)) s' = read (memory :> bytelist(x,k)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`x:int64`;
                 `read (memory :> bytelist(x:int64,k)) (s:armstate)`;
                 `k:num`; `s:armstate`] READ_BYTELIST_EQ_BYTES) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`x:int64`;
                 `read (memory :> bytelist(x:int64,k)) (s:armstate)`;
                 `k:num`; `s':armstate`] READ_BYTELIST_EQ_BYTES) THEN
  ASM_REWRITE_TAC[]);;

let S2N_RT21H_READ_BYTES32 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;
let S2N_RT21H_READ_BYTES8 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_RT21H_NE2122 = prove
 (`(word 21:byte = word 22) <=> F`, CONV_TAC WORD_REDUCE_CONV);;


let S2N_RT21H_TWO64POS = ARITH_RULE `0 < 2 EXP 64`;;
(* the bytes of handshake.io that the head reads are apart from what the    *)
(* alert call and the wipe write                                            *)
let S2N_RT21H_HIO = prove
 (`!(hd:int64) (hs:int32) (wc:int32) (fh:byte) (ibd:int64) (ibsz:int32)
    (ihwm:int32) (bd:int64) (bsz:int32) (fl:byte) (conn:int64)
    (live:H->(int64#num)list) (h:H) (regions:(int64#num)list).
     (hd = word 0 ==> hs = word 0) /\
     val wc <= val hs /\
     bit 0 fh /\
     (bit 0 fh ==> hd = word 0 \/ MEM (hd,val hs) (live h)) /\
     ALL (\b. ~(FST b = word 0) /\ EX (contained b) regions) (live h) /\
     nonoverlapping (conn,4280) (s2n_fp_blk hd (val hs)) /\
     (ibd = word 0 ==> ibsz = word 0) /\
     (ibd = word 0 \/ ibd = word_add bd (word 5) /\ val ibsz + 5 <= val bsz) /\
     (bd = word 0 ==> bsz = word 0) /\
     bit 0 fl /\
     (bit 0 fl ==> bd = word 0 \/ MEM (bd,val bsz) (live h)) /\
     nonoverlapping (if bit 0 fl then s2n_fp_blk bd (val bsz) else (word 0,0))
                    (s2n_fp_blk hd (val hs)) /\
     val ihwm <= val ibsz
     ==> ~(val wc = 0)
         ==> EX (contained (hd,val wc)) regions /\
             nonoverlapping (conn,4280) (hd,val wc) /\
             (~(val ihwm = 0) ==> nonoverlapping (ibd,val ihwm) (hd,val wc))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "P1") (CONJUNCTS_THEN2
    (LABEL_TAC "P2") (CONJUNCTS_THEN2 (LABEL_TAC "P3b") (CONJUNCTS_THEN2
    (LABEL_TAC "P3") (CONJUNCTS_THEN2 (LABEL_TAC "P4") (CONJUNCTS_THEN2
    (LABEL_TAC "P5") (CONJUNCTS_THEN2 (LABEL_TAC "P6a") (CONJUNCTS_THEN2
    (LABEL_TAC "P6b") (CONJUNCTS_THEN2 (LABEL_TAC "P6c") (CONJUNCTS_THEN2
    (LABEL_TAC "P6d") (CONJUNCTS_THEN2 (LABEL_TAC "P6e") (CONJUNCTS_THEN2
    (LABEL_TAC "P7") (LABEL_TAC "P8"))))))))))))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(hd:int64 = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `hs:int32 = word 0` ASSUME_TAC THENL
     [USE_THEN "P1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(val (wc:int32) = 0)` THEN USE_THEN "P2" MP_TAC THEN
    REWRITE_TAC[ASSUME `hs:int32 = word 0`; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (hd:int64,val (hs:int32)) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [USE_THEN "P3" (fun th -> USE_THEN "P3b" (fun p -> MP_TAC(MP th p))) THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun th -> MP_TAC th THEN ASM_REWRITE_TAC[])
                                ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (hd:int64,val (wc:int32)) (hd,val (hs:int32))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`hd:int64`; `0`; `val (wc:int32)`; `val (hs:int32)`]
                  S2N_RT21P_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `hs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    USE_THEN "P2" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_fp_blk (hd:int64) (val (hs:int32)) = (hd,val hs)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[s2n_fp_blk]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_RT21P_EX_CONTAINED_SUB THEN
    EXISTS_TAC `(hd:int64,val (hs:int32))` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`live:H->(int64#num)list`; `h:H`;
                   `regions:(int64#num)list`; `hd:int64`; `val (hs:int32)`]
                  S2N_RT21P_LIVE_MEM) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "P4" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    MP_TAC(ISPECL [`(conn:int64,4280)`; `(hd:int64,val (wc:int32))`;
                   `(hd:int64,val (hs:int32))`] S2N_RT21P_SUB_NONOV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "P5" (fun th ->
          ACCEPT_TAC(REWRITE_RULE[ASSUME
            `s2n_fp_blk (hd:int64) (val (hs:int32)) = (hd,val hs)`] th))];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    DISCH_TAC THEN
    SUBGOAL_THEN `~(val (ibsz:int32) = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(val (ihwm:int32) = 0)` THEN USE_THEN "P8" MP_TAC THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ibd:int64 = word 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `ibsz:int32 = word 0` ASSUME_TAC THENL
       [USE_THEN "P6a" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC `~(val (ibsz:int32) = 0)` THEN
      REWRITE_TAC[ASSUME `ibsz:int32 = word 0`; VAL_WORD_0];
      ALL_TAC] THEN
    USE_THEN "P6b" (fun th ->
      MP_TAC(REWRITE_RULE[ASSUME `~(ibd:int64 = word 0)`] th)) THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    SUBGOAL_THEN `~(bd:int64 = word 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `bsz:int32 = word 0` ASSUME_TAC THENL
       [USE_THEN "P6c" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC `val (ibsz:int32) + 5 <= val (bsz:int32)` THEN
      REWRITE_TAC[ASSUME `bsz:int32 = word 0`; VAL_WORD_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `nonoverlapping (bd:int64,val (bsz:int32)) (hd:int64,val (hs:int32))`
    ASSUME_TAC THENL
     [USE_THEN "P7" (fun th ->
        MP_TAC(REWRITE_RULE[ASSUME `bit 0 (fl:byte)`; s2n_fp_blk;
                            ASSUME `~(bd:int64 = word 0)`;
                            ASSUME `~(hd:int64 = word 0)`] th)) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `contained (ibd:int64,val (ihwm:int32)) (bd:int64,val (bsz:int32))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_RT21P_CONTAINED_OFF THEN
      MP_TAC(ISPEC `bsz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      USE_THEN "P8" MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(hd:int64,val (hs:int32))`; `(ibd:int64,val (ihwm:int32))`;
                   `(bd:int64,val (bsz:int32))`] S2N_RT21P_SUB_NONOV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
        ONCE_REWRITE_TAC[S2N_RT21P_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(ibd:int64,val (ihwm:int32))`; `(hd:int64,val (wc:int32))`;
                   `(hd:int64,val (hs:int32))`] S2N_RT21P_SUB_NONOV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]]);;


(* the blobs of handshake.io and of the header data, from the owned list *)
let S2N_RT21H_PW610 = prove
 (`!(x0:int64#num) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11.
     PAIRWISE nonoverlapping [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11]
     ==> nonoverlapping x6 x10`,
  REWRITE_TAC[PAIRWISE; ALL] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Helpers for the tactic: facts of the goal by shape, the fields of the     *)
(* connection that the frame keeps, those that the callees write.            *)
(* ------------------------------------------------------------------------- *)

let s2n_rt21h_hv = s2n_rt21p_hv;;
let s2n_rt21h_acc = s2n_rt21p_acc;;
let s2n_rt21h_pt (s:string) : term = parse_term s;;

(* a fact of the assumptions with exactly this statement *)
let s2n_rt21h_asm (c:term) (asl:(string*thm) list) : thm =
  snd(find (fun (_,th) -> concl th = c) asl);;

(* an assumption that is an application of a constant of this name *)
let s2n_rt21h_asm_head (n:string) (asl:(string*thm) list) : thm =
  snd(find (fun (_,th) -> has_const_named n (concl th) &&
                          not (is_conj (concl th))) asl);;

(* the reads of the connection at the state s' (bits, offset) in a term *)
let s2n_rt21h_conn_read (t:term) : (int * int) option =
  match t with
    Comb(Comb(Const("read",_),
              Comb(Comb(Const(":>",_),_),Comb(Const(b,_),a))),st)
      when st = `s':armstate` &&
           (b = "bytes8" || b = "bytes32" || b = "bytes64") ->
        (match a with
           Comb(Comb(Const("word_add",_),c),Comb(Const("word",_),n))
             when c = `conn:int64` && is_numeral n ->
               Some ((match b with "bytes8" -> 8 | "bytes32" -> 32
                                 | _ -> 64), dest_small_numeral n)
         | _ -> None)
  | _ -> None;;

let s2n_rt21h_scan_reads (tm:term) : (int * int) list =
  setify (mapfilter (fun t ->
    match s2n_rt21h_conn_read t with
      Some r -> r | None -> failwith "scan")
    (find_terms (fun t -> s2n_rt21h_conn_read t <> None) tm));;

(* the pieces of the connection that the alert call and the wipe write:     *)
(* the cursors and flags of the stuffers header_in, buffer_in and in,       *)
(* in_status, alert_in, the flags read_closed and error_alert_received      *)
let s2n_rt21h_written =
  [1656,13; 1696,8; 1708,1; 1712,40; 1792,4; 1808,2; 1840,13; 1860,8;
   2120,8; 1624,5];;

let s2n_rt21h_overlaps ((bits:int),(off:int)) : bool =
  exists (fun (k,n) -> off < k + n && k < off + bits / 8)
         s2n_rt21h_written;;

let s2n_rt21h_ahw =
  `s2n_rio_ah_w (conn:int64) (stackpointer:int64) sk (tlsb:int64)
                (s:armstate)`;;

let s2n_rt21h_unch_tm (bits:int) (off:int) : term =
  s2n_rt21h_pt (Printf.sprintf
    "read (memory :> bytes%d (word_add conn (word %d))) s' = \
     read (memory :> bytes%d (word_add conn (word %d))) s"
    bits off bits off);;

let s2n_rt21h_rdlem (bits:int) : thm =
  match bits with
    8 -> S2N_RT21H_READ_BYTES8 | 32 -> S2N_RT21H_READ_BYTES32
  | 64 -> S2N_RT21P_READ_BYTES64 | _ -> failwith "s2n_rt21h_rdlem";;

(* the frame of the statement, as an assumption *)
let s2n_rt21h_is_frame (c:term) : bool =
  try fst(dest_const(fst(strip_comb(rator(rator c))))) = ",,"
  with Failure _ -> false;;

let s2n_rt21h_frame_tac : tactic =
  FIRST_ASSUM(fun th ->
    if s2n_rt21h_is_frame (concl th) then ACCEPT_TAC th else NO_TAC);;

(* a field of the connection that the frame does not touch has at s' the    *)
(* value that it has at s                                                   *)
let s2n_rt21h_unch_tac (bits:int) (off:int) : tactic =
  s2n_rt21h_hv (s2n_rt21h_unch_tm bits off)
   (MP_TAC(ISPECL [s2n_rt21h_ahw;
                   s2n_rt21h_pt (Printf.sprintf
                     "word_add (conn:int64) (word %d)" off);
                   mk_small_numeral (bits / 8); `s:armstate`;
                   `s':armstate`] S2N_RT21P_FRAME_BYTES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[s2n_rio_ah_w; ALL] THEN REPEAT CONJ_TAC THEN
        S2N_RT21P_NOV3_TAC;
        s2n_rt21h_frame_tac];
      ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[s2n_rt21h_rdlem bits] THEN
    ASM_REWRITE_TAC[]);;

let s2n_rt21h_norm_goal_tac : tactic =
  REWRITE_TAC[S2N_RT21P_WORD_ADD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV);;

(* the values that the callees leave in the written fields, as theorems     *)
(* (the facts of s2n_rio_ah_after, normalised)                              *)
let s2n_rt21h_aftl (asl:(string*thm) list) : thm list =
  let aft = s2n_rt21h_asm_head "s2n_rio_ah_after" asl in
  map s2n_rt21p_norm2 (CONJUNCTS (REWRITE_RULE[s2n_rio_ah_after] aft));;

let s2n_rt21h_aftl_eqs (asl:(string*thm) list) : thm list =
  filter (fun th -> not (has_const_named "bytelist" (concl th)))
         (s2n_rt21h_aftl asl);;

(* the goal is about fields of the connection at s': those that the frame   *)
(* keeps are those at s, those that the callees write have the values of    *)
(* s2n_rio_ah_after                                                         *)
let s2n_rt21h_close_area_tac : tactic =
  fun (asl,w) ->
    let rds = filter (fun bo -> not (s2n_rt21h_overlaps bo))
                     (s2n_rt21h_scan_reads w) in
    (EVERY (map (fun (bb,oo) -> s2n_rt21h_unch_tac bb oo) rds) THEN
     W(fun (asl2,_) ->
       let uths = map (fun (bb,oo) ->
         s2n_rt21h_asm (s2n_rt21h_unch_tm bb oo) asl2) rds in
       REWRITE_TAC(s2n_rt21h_aftl_eqs asl2 @ uths @
         [VAL_WORD_0; ARITH_EQ; COND_CLAUSES; SUB_REFL; LE_REFL;
          S2N_RT21H_BIT0; BIT_WORD_0; DISJ_ACI])))
    (asl,w);;

(* the fact of buffer_in (its two cursors agree), unfolded at s *)
let s2n_rt21h_buf_in_c =
  `read (memory :> bytes32 (word_add conn (word 1696))) (s:armstate) =
   read (memory :> bytes32 (word_add conn (word 1700))) s`;;

let s2n_rt21h_bufin_tac : tactic =
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_drv_buf_in" (concl th) && not (is_conj (concl th))
    then ASSUME_TAC(s2n_rt21p_norm2(REWRITE_RULE[s2n_drv_buf_in] th))
    else NO_TAC);;

let s2n_rt21h_hdcont_tac : tactic =
  W(fun (asl,_) ->
    let hd_eq = s2n_rt21h_asm s2n_rt21p_hd_eq_tm asl in
    let th = SPECL [`word_add (conn:int64) (word 1624)`; `0`;
                    s2n_rt21h_pt ("val " ^ s2n_rt21p_hhwm); `5`]
                   S2N_RT21P_CONTAINED_OFF in
    let th' = REWRITE_RULE[WORD_ADD_0]
      (MP th (TAC_PROOF((asl, lhand(concl th)),
         CONJ_TAC THENL
          [FIRST_ASSUM(fun h ->
             if concl h = s2n_rt21h_pt ("val " ^ s2n_rt21p_hhwm ^ " <= 5")
             then MP_TAC h THEN ARITH_TAC else NO_TAC);
           CONV_TAC NUM_REDUCE_CONV]))) in
    let goal = s2n_rt21h_pt ("contained (" ^ s2n_rt21p_hdt ^ ",val " ^
                 s2n_rt21p_hhwm ^ ") (word_add conn (word 1624),5)") in
    let th2 = TAC_PROOF((asl, goal),
                        REWRITE_TAC[hd_eq] THEN ACCEPT_TAC th') in
    s2n_rt21p_cont := !s2n_rt21p_cont @
      [(rand(rator(concl th2)), rand(concl th2), th2)];
    ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The conjuncts of the head invariant (S2N_MP_HEAD_SPLIT), in order.        *)
(* ------------------------------------------------------------------------- *)

(* the ghost state has no failures *)
let s2n_rt21h_fl_tac : tactic = REWRITE_TAC[s2n_rio_g1; tls_g_fl];;

(* the wire is the ghost record of the sent bytes *)
let s2n_rt21h_wire_tac : tactic =
  s2n_rt21h_hv `tls_g_fl g = []`
    (FIRST_ASSUM(fun th ->
       if concl th = `tls_srv_reads P cfg g`
       then ACCEPT_TAC(MATCH_MP S2N_RRS_FL_NIL th) else NO_TAC)) THEN
  REWRITE_TAC[s2n_rio_g1; tls_g_wire; tls_g_S; tls_g_tr; tls_g_ss;
              tls_g_ro; tls_g_fl] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `tls_g_S g = tls_g_wire P g`
    then MP_TAC(REWRITE_RULE[tls_g_wire] th) THEN ASM_REWRITE_TAC[APPEND_NIL]
    else NO_TAC);;

(* the memory part K: it holds at the state of the label (from the          *)
(* invariant inside the call), has the bits of the flags bytes and is blind *)
(* to the regions that the callees write (S2N_RT21_KBLIND)                  *)
let s2n_rt21h_kbinst =
  let g1t = `s2n_rio_g1 g (ty:byte) (d:byte list) (p:bool) (k:num)` in
  let args = map (fun v ->
      let (n,_) = dest_var v in
      if n = "h" then `h':H` else if n = "g" then g1t else v)
    (fst(strip_forall S2N_RT21_KBLIND_STMT)) in
  SPECL args S2N_RT21_KBLIND;;

let s2n_rt21h_k_step_tac : tactic =
  MP_TAC s2n_rt21h_kbinst THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN s2n_rt21h_acc; ALL_TAC] THEN
  REWRITE_TAC[s2n_hsl_blind] THEN
  DISCH_THEN(MP_TAC o SPEC `s':armstate`) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [s2n_rt21h_ahw; `a:int64`; `1`; `s:armstate`;
                   `s':armstate`] S2N_RT21P_FRAME_BYTES) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [s2n_rt21h_acc; s2n_rt21h_frame_tac];
                    ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[S2N_RT21H_READ_BYTES8] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  BETA_TAC THEN
  DISCH_THEN(fun th -> MP_TAC th) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_rt21_bits conn s s'`
    then DISCH_THEN(fun imp -> ACCEPT_TAC(MP imp th)) else NO_TAC);;

let s2n_rt21h_k_tac : tactic =
  W(fun (asl,_) ->
    let rdok_th = s2n_rt21h_asm_head "s2n_rio_rdok" asl in
    let rdk = CONJUNCTS (REWRITE_RULE[s2n_rio_rdok] rdok_th) in
    let recm_th = find (fun th -> not (is_imp (concl th)) &&
                          has_const_named "s2n_rio_recm" (concl th)) rdk in
    let rdk_imp = find (fun th -> is_imp (concl th)) rdk in
    let acc_asm =
      s2n_rt21h_asm `s2n_rio_acc g (ty:byte) (d:byte list)` asl in
    let recc_th = CONJUNCT2 (MP rdk_imp acc_asm) in
    let kg1s = MATCH_MP S2N_RT21H_K_OF_REC (CONJ recm_th recc_th) in
    (* the shape and the blobs of the stuffers at s, from the heap part *)
    let ihl = CONJUNCTS (REWRITE_RULE[S2N_MP_INT_HEAP_SPLIT]
                (s2n_rt21h_asm_head "s2n_int_heap" asl)) in
    let shape = find (fun th -> has_const_named "s2n_int_shape" (concl th))
                     ihl
    and blobs = find (fun th -> has_const_named "s2n_int_blobs" (concl th))
                     ihl in
    MAP_EVERY ASSUME_TAC (s2n_rt21h_aftl asl) THEN
    ASSUME_TAC kg1s THEN ASSUME_TAC shape THEN ASSUME_TAC blobs THEN
    s2n_rt21h_hv `s2n_rt21_bits conn s s'`
     (REWRITE_TAC[s2n_rt21_bits; s2n_mp_bits] THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[S2N_RT21H_BIT0];
        ASM_REWRITE_TAC[S2N_RT21H_BIT0];
        ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
        REWRITE_TAC[];
        ASM_REWRITE_TAC[S2N_RT21H_BIT0]]) THEN
    s2n_rt21h_k_step_tac);;

(* the data pending in `in` (the bytes after the read cursor) *)
let s2n_rt21h_pending_tac : tactic =
  s2n_rt21h_bufin_tac THEN
  REWRITE_TAC[s2n_srv_pending_in; LET_DEF; LET_END_DEF; s2n_rio_g1;
              tls_g_rest] THEN
  s2n_rt21h_unch_tac 64 1672 THEN
  W(fun (asl,_) ->
    REWRITE_TAC(s2n_rt21h_aftl_eqs asl @
      [s2n_rt21h_asm (s2n_rt21h_unch_tm 64 1672) asl;
       s2n_rt21h_asm s2n_rt21h_buf_in_c asl;
       VAL_WORD_0; ARITH_EQ; COND_CLAUSES; SUB_REFL; bytelist_clauses])) THEN
  REWRITE_TAC[S2N_RT21H_BL0; APPEND];;

let s2n_rt21h_inrel_tac : tactic =
  s2n_rt21h_bufin_tac THEN
  REWRITE_TAC[s2n_srv_in_rel; LET_DEF; LET_END_DEF] THEN
  s2n_rt21h_unch_tac 64 1672 THEN
  W(fun (asl,_) ->
    REWRITE_TAC(s2n_rt21h_aftl_eqs asl @
      [s2n_rt21h_asm (s2n_rt21h_unch_tm 64 1672) asl;
       s2n_rt21h_asm s2n_rt21h_buf_in_c asl;
       VAL_WORD_0; ARITH_EQ; COND_CLAUSES; SUB_REFL]));;

let s2n_rt21h_pos_tac : tactic =
  REWRITE_TAC[s2n_srv_pos_ok; LET_DEF; LET_END_DEF] THEN
  s2n_rt21h_unch_tac 32 2032 THEN s2n_rt21h_unch_tac 32 2060 THEN
  W(fun (asl,_) ->
    let u2032 = s2n_rt21h_asm (s2n_rt21h_unch_tm 32 2032) asl
    and u2060 = s2n_rt21h_asm (s2n_rt21h_unch_tm 32 2060) asl in
    let pos_s = snd(find (fun (_,th) ->
      (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_pos_ok"
       with Failure _ -> false)) asl) in
    REWRITE_TAC[u2032; u2060] THEN
    MP_TAC(REWRITE_RULE[s2n_srv_pos_ok; LET_DEF; LET_END_DEF] pos_s) THEN
    REWRITE_TAC[]);;

let s2n_rt21h_status_tac : tactic =
  REWRITE_TAC[s2n_srv_in_status] THEN
  W(fun (asl,_) ->
    ACCEPT_TAC(find (fun th -> concl th =
      `read (memory :> bytes32 (word_add conn (word 1792))) (s':armstate) =
       word 0`) (s2n_rt21h_aftl asl)));;

(* the three conjuncts about the buffers: the fields at s' from the frame   *)
(* and the values of the callees, then the facts of the invariant           *)
let s2n_rt21h_bufs_tac : tactic =
  s2n_rt21h_bufin_tac THEN
  REWRITE_TAC[s2n_int_bufs; s2n_int_stuffer; LET_DEF; LET_END_DEF; ALL] THEN
  s2n_rt21h_norm_goal_tac THEN s2n_rt21h_close_area_tac THEN
  W(fun (asl,_) ->
    REWRITE_TAC[s2n_rt21h_asm s2n_rt21h_buf_in_c asl; COND_CLAUSES;
                VAL_WORD_0; LE_0; LE_REFL]) THEN
  REPEAT CONJ_TAC THEN s2n_rt21h_acc;;

let s2n_rt21h_shape_tac : tactic =
  s2n_rt21h_bufin_tac THEN
  REWRITE_TAC[s2n_int_shape; ALL; LET_DEF; LET_END_DEF] THEN
  s2n_rt21h_norm_goal_tac THEN s2n_rt21h_close_area_tac THEN
  W(fun (asl,_) ->
    REWRITE_TAC[s2n_rt21h_asm s2n_rt21h_buf_in_c asl; COND_CLAUSES;
                VAL_WORD_0; LE_0; LE_REFL]) THEN
  REPEAT CONJ_TAC THEN s2n_rt21h_acc;;

let s2n_rt21h_blobs_tac : tactic =
  s2n_rt21h_bufin_tac THEN
  REWRITE_TAC[s2n_int_blobs; ALL; LET_DEF; LET_END_DEF] THEN
  s2n_rt21h_norm_goal_tac THEN s2n_rt21h_close_area_tac THEN
  W(fun (asl,_) ->
    REWRITE_TAC[s2n_rt21h_asm s2n_rt21h_buf_in_c asl; COND_CLAUSES;
                VAL_WORD_0; LE_0; LE_REFL]) THEN
  REWRITE_TAC[S2N_RT21H_BIT1; S2N_RT21H_BIT2; S2N_RT21H_BIT0; ADD_0;
              S2N_RT21H_TWO64POS] THEN
  REPEAT CONJ_TAC THEN TRY s2n_rt21h_acc;;

(* the handshake.io stuffer: the bytes that the head reads are apart from   *)
(* what the alert call and the wipe write                                   *)
let s2n_rt21h_hdio =
  "(read (memory :> bytes64 (word_add conn (word 1872))) s)";;
let s2n_rt21h_hsio =
  "(read (memory :> bytes32 (word_add conn (word 1880))) s)";;
let s2n_rt21h_wcio =
  "(read (memory :> bytes32 (word_add conn (word 1900))) s)";;
let s2n_rt21h_hwio =
  "(read (memory :> bytes32 (word_add conn (word 1904))) s)";;
let s2n_rt21h_fhio =
  "(read (memory :> bytes8 (word_add conn (word 1908))) s)";;

let s2n_rt21h_nov_tm (a:term) (b:term) : term =
  mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,a),b);;

(* all the regions that the callees write are apart from the unread data of *)
(* handshake.io: the region (hd,val wc) of the bytes that the head reads    *)
let s2n_rt21h_rfam_tac (hiores_tm:term) (rfam_tm:term) : tactic =
  let pt = s2n_rt21h_pt in
  let ihwm = s2n_rt21p_ihwm and ibd_t = s2n_rt21p_ibd in
  let r = pt ("(" ^ s2n_rt21h_hdio ^ ",val " ^ s2n_rt21h_wcio ^ ")") in
  let wcz = pt ("val " ^ s2n_rt21h_wcio ^ " = 0") in
  let ibr = pt ("(" ^ ibd_t ^ ",val " ^ ihwm ^ "):int64#num") in
  let ihz = pt ("~(val " ^ ihwm ^ " = 0)") in
  s2n_rt21h_hv rfam_tm
   (ASM_CASES_TAC wcz THENL
     [REWRITE_TAC[s2n_rio_ah_w; ALL] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ1_TAC THEN
      s2n_rt21h_acc;
      FIRST_ASSUM(fun th ->
        if concl th = hiores_tm
        then MP_TAC(MATCH_MP th (ASSUME (mk_neg wcz))) else NO_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
      MAP_EVERY (fun xt ->
        SUBGOAL_THEN
          (s2n_rt21h_nov_tm (pt ("(" ^ xt ^ "):int64#num")) r) ASSUME_TAC
        THENL
         [MP_TAC(ISPECL [`regions:(int64#num)list`;
                         pt ("(" ^ xt ^ "):int64#num"); r]
                        S2N_RT21P_EX_NONOV) THEN
          ANTS_TAC THENL [CONJ_TAC THEN s2n_rt21h_acc; ALL_TAC] THEN
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
          ALL_TAC])
        ["word_sub (stackpointer:int64) (word (sk + 130832)),\
          sk + 130832"; "tlsb:int64,36"] THEN
      SUBGOAL_THEN (s2n_rt21h_nov_tm ibr r) ASSUME_TAC THENL
       [ASM_CASES_TAC (pt ("val " ^ ihwm ^ " = 0")) THENL
         [MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ1_TAC THEN
          s2n_rt21h_acc;
          FIRST_ASSUM(fun th ->
            if (try is_imp (concl th) && lhand (concl th) = ihz
                with Failure _ -> false)
            then MP_TAC(MATCH_MP th (ASSUME ihz)) THEN
                 DISCH_THEN ACCEPT_TAC
            else NO_TAC)];
        ALL_TAC] THEN
      REWRITE_TAC[s2n_rio_ah_w; ALL] THEN REPEAT CONJ_TAC THEN
      S2N_RT21P_NOV3_TAC]);;

(* the facts of handshake.io at s: apart from the callees' writes, with the *)
(* values of the head of the unread data                                    *)
let s2n_rt21h_hio_tail_tac : tactic =
  W(fun (asl,_) ->
    let pt = s2n_rt21h_pt in
    let hsin = snd(find (fun (_,th) ->
      (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_hs_in"
       with Failure _ -> false) && rand(rator(concl th)) = `hb:byte list`)
      asl) in
    let hsin_l = CONJUNCTS (s2n_rt21p_norm2
      (REWRITE_RULE[s2n_srv_hs_in; LET_DEF; LET_END_DEF] hsin)) in
    let rc0 = find (fun th -> concl th =
      pt ("val (read (memory :> bytes32 (word_add conn (word 1896))) \
           (s:armstate)) = 0")) hsin_l in
    let wchw = find (fun th -> concl th =
      pt ("val " ^ s2n_rt21h_wcio ^ " = val " ^ s2n_rt21h_hwio)) hsin_l in
    let hsin3 = find (fun th -> has_const_named "bytelist" (concl th))
                     hsin_l in
    let hsin3' = REWRITE_RULE[rc0; WORD_ADD_0; SUB_0] hsin3 in
    let pwo = snd(find (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("PAIRWISE",_),_),
             Comb(Comb(Const("s2n_owned",_),_),_)) -> true
      | _ -> false) asl) in
    let pw610 = s2n_rt21p_norm_rule
      (MATCH_MP S2N_RT21H_PW610
         (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] pwo)) in
    let hio_inst = ISPECL
      [pt s2n_rt21h_hdio; pt s2n_rt21h_hsio; pt s2n_rt21h_wcio;
       pt s2n_rt21h_fhio; pt s2n_rt21p_ibd; pt s2n_rt21p_ibsz;
       pt s2n_rt21p_ihwm; pt s2n_rt21p_bdt; pt s2n_rt21p_bsz;
       pt s2n_rt21p_fl; `conn:int64`; `live:H->(int64#num)list`; `h':H`;
       `regions:(int64#num)list`] S2N_RT21H_HIO in
    let hiores_tm = snd(dest_imp(concl hio_inst)) in
    let rfam_tm = pt ("ALL (nonoverlapping (" ^ s2n_rt21h_hdio ^ ",val " ^
      s2n_rt21h_wcio ^ ")) (s2n_rio_ah_w conn stackpointer sk tlsb s)") in
    s2n_rt21h_hv (pt ("bit 0 " ^ s2n_rt21h_fhio))
     (FIRST_ASSUM(fun th ->
        if has_const_named "s2n_int_hio" (concl th) &&
           not (is_conj (concl th))
        then MP_TAC(s2n_rt21p_norm2
               (REWRITE_RULE[s2n_int_hio; LET_DEF; LET_END_DEF] th))
        else NO_TAC) THEN
      DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT1 th))) THEN
    s2n_rt21h_hv (pt ("val " ^ s2n_rt21h_wcio ^ " <= val " ^
                      s2n_rt21h_hsio))
     (MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC (pt ("val " ^ s2n_rt21h_hwio)) THEN
      CONJ_TAC THEN s2n_rt21h_acc) THEN
    ASSUME_TAC pw610 THEN
    s2n_rt21h_hv hiores_tm
     (MP_TAC hio_inst THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN s2n_rt21h_acc; ALL_TAC] THEN
      DISCH_THEN ACCEPT_TAC) THEN
    s2n_rt21h_rfam_tac hiores_tm rfam_tm THEN
    REWRITE_TAC[rc0; WORD_ADD_0; SUB_0] THEN
    CONJ_TAC THENL [ACCEPT_TAC wchw; ALL_TAC] THEN
    MP_TAC(ISPECL [pt s2n_rt21h_hdio; pt ("val " ^ s2n_rt21h_wcio);
                   `s:armstate`; `s':armstate`] S2N_RT21H_BL_KEEP) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [s2n_rt21h_ahw; pt s2n_rt21h_hdio;
                     pt ("val " ^ s2n_rt21h_wcio); `s:armstate`;
                     `s':armstate`] S2N_RT21P_FRAME_BYTES) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM(fun th ->
            if concl th = rfam_tm then ACCEPT_TAC th else NO_TAC);
          s2n_rt21h_frame_tac];
        ALL_TAC] THEN
      DISCH_THEN ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN ACCEPT_TAC hsin3']);;

(* the state of the stuffer handshake.io, as a conjunct of the head *)
let s2n_rt21h_io_tac : tactic =
  REWRITE_TAC[s2n_srv_io_state; s2n_rio_g1; tls_g_fl; tls_g_hb; tls_g_ri;
              tls_g_tr] THEN
  REWRITE_TAC[NOT_CONS_NIL; GSYM NOT_CONS_NIL] THEN
  W(fun (asl,_) ->
    let ty21 = s2n_rt21h_asm `ty = word 21:byte` asl in
    let hbeq = s2n_rt21h_asm `hb = tls_g_hb g` asl in
    REWRITE_TAC[TLS_IN_HS_APPEND; ty21; S2N_RT21H_NE2122; COND_CLAUSES;
                APPEND_NIL] THEN
    REWRITE_TAC[GSYM(REWRITE_RULE[tls_g_hb] hbeq)]) THEN
  REWRITE_TAC[s2n_srv_hs_in; LET_DEF; LET_END_DEF] THEN
  s2n_rt21h_norm_goal_tac THEN
  EVERY (map (fun (bb,oo) -> s2n_rt21h_unch_tac bb oo)
             [32,1896; 32,1900; 32,1904; 64,1872]) THEN
  W(fun (asl,_) ->
    REWRITE_TAC(map (fun (bb,oo) ->
                       s2n_rt21h_asm (s2n_rt21h_unch_tm bb oo) asl)
                    [32,1896; 32,1900; 32,1904; 64,1872])) THEN
  s2n_rt21h_hio_tail_tac;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RT21H_TAC : tactic =
  S2N_RT21P_WIPE_SETUP_TAC THEN
  s2n_rt21h_hdcont_tac THEN
  REWRITE_TAC[S2N_MP_HEAD_SPLIT] THEN REPEAT CONJ_TAC THENL
   [s2n_rt21h_fl_tac; s2n_rt21h_wire_tac; s2n_rt21h_acc; s2n_rt21h_acc;
    s2n_rt21h_k_tac; s2n_rt21h_pending_tac; s2n_rt21h_inrel_tac;
    s2n_rt21h_pos_tac; s2n_rt21h_status_tac; s2n_rt21h_bufs_tac;
    s2n_rt21h_shape_tac; s2n_rt21h_blobs_tac; s2n_rt21h_io_tac];;

let S2N_RIO_ALERT_HEAD_PROVED =
  prove(S2N_RIO_ALERT_HEAD_STMT, S2N_RT21H_TAC);;
