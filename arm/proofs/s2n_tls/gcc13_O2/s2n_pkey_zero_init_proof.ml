(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_pkey_zero_init_spec.ml: the four stores of    *)
(* zeros (8, 16, 16 and 8 bytes), the 48 bytes from them, and the frame (by  *)
(* the frame tactics of s2n_ecc_evp_params_free_proof.ml, which show the     *)
(* stores inside the 48 bytes).                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_zero_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_PKEY_ZERO_INIT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_pkey_zero_init"];;

(* The bytes of 8 and 16-byte words as numbers, and the 48 bytes from the    *)
(* pieces that the code stores (as in s2n_psk_parameters_init_proof.ml)      *)

let S2N_PZI_BYTES_VAL = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,8)) s = val(read (memory :> bytes64 a) s) /\
     read (memory :> bytes(a,16)) s = val(read (memory :> bytes128 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; bytes128; asword; through; read;
              READ_COMPONENT_COMPOSE; VAL_WORD] THEN
  REWRITE_TAC[DIMINDEX_64; DIMINDEX_128] THEN
  REPEAT CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH lhand READ_BYTES_BOUND (lhand w))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let S2N_PZI_SPLIT48 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,48)) s =
     read (memory :> bytes(a,8)) s +
     2 EXP 64 *
     (read (memory :> bytes(word_add a (word 8),16)) s +
      2 EXP 128 *
      (read (memory :> bytes(word_add a (word 24),16)) s +
       2 EXP 128 * read (memory :> bytes(word_add a (word 40),8)) s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  SPEC_TAC(`read memory (s:armstate)`,`m:int64->byte`) THEN GEN_TAC THEN
  let comb a k n =
    ISPECL [a; mk_small_numeral k; mk_small_numeral n; `m:int64->byte`]
           READ_BYTES_COMBINE in
  MP_TAC(comb `a:int64` 8 40) THEN
  MP_TAC(comb `word_add (a:int64) (word 8)` 16 24) THEN
  MP_TAC(comb `word_add (a:int64) (word 24)` 16 8) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

(* The frame at the end: R s0 s with R the frame of the steps (an            *)
(* assumption) and R subsumed by the frame of the statement                  *)

let S2N_PZI_SUBSUMED_TAC =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> ALLOC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_PZI_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_PZI_SUBSUMED_TAC;;

let S2N_PKEY_ZERO_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PKEY_ZERO_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_PKEY_ZERO_INIT_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`pkey:int64`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC ex (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[S2N_PZI_SPLIT48; S2N_PZI_BYTES_VAL] THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
    S2N_PZI_FRAME_TAC]);;
