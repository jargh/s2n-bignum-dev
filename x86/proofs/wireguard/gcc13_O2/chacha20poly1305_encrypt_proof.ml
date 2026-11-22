(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of chacha20poly1305_encrypt_spec.ml, as for AArch64: *)
(* the 64-bit stores of the constants, the key and the nonce give the        *)
(* ChaCha20 state of RFC 8439 for the key and the WireGuard nonce with       *)
(* counter 0 (CP_STATE), and __chacha20poly1305_encrypt is simulated with    *)
(* its theorem.                                                              *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/chacha20poly1305_encrypt_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/chacha20poly1305_common.ml";;

let WIREGUARD_CHACHA20POLY1305_ENCRYPT_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "chacha20poly1305_encrypt"];;

let CW_EXEC = WIREGUARD_CHACHA20POLY1305_ENCRYPT_GCC13_O2_EXEC;;

let CW_INNER_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,CW_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_CHACHA20POLY1305_ENCRYPT_INNER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* The proof. With stackpointer 928 below the entry stack pointer, the frame *)
(* is at stackpointer + 800: the nonce words at + 800, the copy of the key   *)
(* at + 816 and the ChaCha20 state at + 848. The 64-bit words of the key are *)
(* given at the start.                                                       *)
(* ------------------------------------------------------------------------- *)

let CW_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`dst:int64`; `src:int64`; `len:int64`; `ad:int64`; `adlen:int64`;
    `nonce:int64`; `key:int64`; `kb:byte list`; `pl:byte list`;
    `adb:byte list`; `pob:int64`; `phb:int64`; `mset:int64`; `ea1:int64`;
    `el1:num`; `ev1:num`; `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`;
    `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 928 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  ABBREV_TAC
   `zpa = wg_zero_page_va (word(pc + data_empty_zero_page)) pob phb` THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("r14_init",`R14`)] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = `read (memory :> bytes(key,32)) s0`
    then MAP_EVERY (fun i ->
           ASSUME_TAC(REWRITE_RULE[WORD_ADD_0]
             (CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV(LAND_CONV
                (RAND_CONV NUM_REDUCE_CONV)))))
               (MATCH_MP WG_READ_BYTES64_BYTELIST
                 (CONJ th (EQT_ELIM(NUM_REDUCE_CONV
                   (mk_binop `(<=):num->num->bool`
                     (mk_binop `(+):num->num->num` (mk_small_numeral i) `8`)
                     `32`))))))))
          [0; 8; 16; 24]
    else failwith "CW_SETUP_TAC");;

let WIREGUARD_CHACHA20POLY1305_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (WIREGUARD_CHACHA20POLY1305_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  CW_SETUP_TAC THEN WG_STEPS_TAC CW_EXEC (1--26) THEN
  MP_TAC(ISPECL [`word_add stackpointer (word 848):int64`; `s26:x86state`;
                 `kb:byte list`; `nonce:int64`] CP_STATE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th))] THEN
  ASSUME_TAC(SPEC `val(nonce:int64)` CP_LENGTH_NONCE) THEN
  SUBGOAL_THEN
   `dst:int64 = src \/
    nonoverlapping (dst,val(len:int64) + 16) (src:int64,val len)`
  ASSUME_TAC THENL
   [REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CW_INNER_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`; `read R8 s`;
    `read R9 s`; `kb:byte list`; `wg_aead_nonce (val(nonce:int64))`;
    `pl:byte list`; `adb:byte list`; `pob:int64`; `phb:int64`; `mset:int64`;
    `ea1:int64`; `el1:num`; `ev1:num`; `mcpy:int64`; `ea2:int64`;
    `el2:num`; `ev2:num`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 27 THEN
  WG_STEPS_TAC CW_EXEC (28--39) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[wg_aead]);;
