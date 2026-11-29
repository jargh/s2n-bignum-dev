(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_record_parse_aead_spec.ml. The code is        *)
(* simulated from the start to the XOR loop of the nonce with S2N_RUN_TAC    *)
(* (a copy that can also stop at given offsets), the calls of the callees in *)
(* the image through their theorems, some of them specialized to the         *)
(* constant arguments of the calls. The bytes of the sequence number and of  *)
(* the implicit IV are taken apart at s0 (BYTELIST_DIGITIZE_TAC), those that *)
(* s2n_stuffer_write_bytes writes into the nonce buffer are split into byte  *)
(* facts, and the twelve iterations of the loop are unrolled, with the fact  *)
(* for each load of the IV stated in the form of the address the code        *)
(* computes. The bytes of the buffer are then the nonce of RFC 8446, 5.3     *)
(* (S2N_RECORD_PARSE_AEAD_NONCE of the spec file). The paths split on the    *)
(* length, the outcome of s2n_tls13_aead_aad_init, the outcome of the        *)
(* decrypt contract (called through the function pointer, with the contract  *)
(* labelled dec), the wrap-around of the sequence number and the protocol    *)
(* version. At the end of a path the sizes are abbreviated for the frame.    *)
(*                                                                           *)
(* The contract of the decrypt function is then derived from the theorems of *)
(* the AES-GCM and ChaCha20-Poly1305 decrypt functions                       *)
(* (S2N_RECORD_PARSE_AEAD_DECRYPT_AES_GCM and                                *)
(* S2N_RECORD_PARSE_AEAD_DECRYPT_CHACHA20_POLY1305 at the end), for a stack  *)
(* of AWS-LC's EVP_AEAD_CTX_open of at most 4032 bytes.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_aead_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes_gcm_decrypt_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_chacha20_poly1305_decrypt_spec.ml";;

let S2N_RECORD_PARSE_AEAD_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_record_parse_aead"; "plt_tls_get_addr"];;

let S2N_RPA_EX = S2N_RECORD_PARSE_AEAD_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the flags of the TLS 1.3 nonce (bit 2), zero extensions, the     *)
(* bytes of 32-bit words and of blobs, addresses in a region that is         *)
(* disjoint from (word 0,1), the signed comparison of the length with 16,    *)
(* the unsigned one of the version with 32, and the arithmetic of the wipe.  *)
(* ------------------------------------------------------------------------- *)

let S2N_RPA_BIT2 = prove
 (`!x:int32. bit 2 x ==> ~(val(word_and x (word 4)) = 0)`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0] THEN
  DISCH_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `bit 2:int32->bool`) THEN
  ASM_REWRITE_TAC[BIT_WORD_AND; BIT_WORD_0] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[DIMINDEX_32; ARITH]);;

let S2N_RPA_BIT2W = prove
 (`!x:int32. bit 2 x ==> ~(word_and x (word 4) = word 0) /\
                         ~(val(word_and x (word 4)) = 0)`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0] THEN
  DISCH_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `bit 2:int32->bool`) THEN
  ASM_REWRITE_TAC[BIT_WORD_AND; BIT_WORD_0] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[DIMINDEX_32; ARITH]);;

let S2N_RPA_BIT2_OR = prove
 (`!x y:int32. bit 2 y ==> ~(word_or x (word_and y (word 4)) = word 0) /\
                           ~(val(word_or x (word_and y (word 4))) = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_EQ_0] THEN
  DISCH_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `bit 2:int32->bool`) THEN
  ASM_REWRITE_TAC[BIT_WORD_OR; BIT_WORD_AND; BIT_WORD_0] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[DIMINDEX_32; ARITH]);;

let S2N_RPA_ZXZX = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]);;

let S2N_RPA_ZX16 = prove
 (`!x:int16. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN] THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:int16) MOD 2 EXP 64 = val x` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_RPA_VAL_ZX16 = prove
 (`!x:int16. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN ARITH_TAC);;

let S2N_RPA_VAL_ZX8 = prove
 (`!x:byte. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC);;

let S2N_RPA_BYTES32 = prove
 (`!(a:int64) s. read (memory :> bytes(a,4)) s =
                 val(read (memory :> bytes32 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes32; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32;
              ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT]);;

let S2N_RPA_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_RPA_NOWRAP = prove
 (`!(a:int64) n.
     nonoverlapping (a,n) (word 0,1) /\ 0 < n /\ n <= 2 EXP 64
     ==> val a + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`2 EXP 64 - val(a:int64)`; `0`]) THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`; WORD_ADD_0] THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64;
              VAL_WORD_0] THEN
  SUBGOAL_THEN `(2 EXP 64 - val(a:int64)) MOD 2 EXP 64 = 2 EXP 64 - val a`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(a:int64) + (2 EXP 64 - val a) = 2 EXP 64`
  SUBST1_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]);;

let S2N_RPA_VAL_OFFSET = prove
 (`!(a:int64) n i k.
     val a + n <= 2 EXP 64 /\ i + k <= n /\ 0 < k
     ==> val(word_add a (word i)) + k <= 2 EXP 64 /\
         val(word_add a (word i)) = val a + i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add (a:int64) (word i)) = val a + i`
   (fun th -> REWRITE_TAC[th] THEN ASM_ARITH_TAC) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RPA_BYTES24_FIELDS = prove
 (`!(a:int64) s V.
     read (memory :> bytes(a,24)) s = V
     ==> read (memory :> bytes64 a) s = word(V MOD 2 EXP 64) /\
         read (memory :> bytes32(word_add a (word 8))) s =
         word((V DIV 2 EXP 64) MOD 2 EXP 32)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes64; bytes32; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  CONJ_TAC THEN AP_TERM_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`] THEN
    REWRITE_TAC[READ_BYTES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`;
                ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`] THEN
    REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let S2N_RPA_BYTES_BYTELIST = prove
 (`!(a:int64) n l s.
     read (memory :> bytes(a,n)) s = num_of_bytelist l /\ LENGTH l = n
     ==> read (memory :> bytelist(a,n)) s = l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  MESON_TAC[]);;

let S2N_RPA_INT3 = prove
 (`!k:int. -- &2 < k /\ k < &2 ==> k = -- &1 \/ k = &0 \/ k = &1`,
  INT_ARITH_TAC);;

let S2N_RPA_LT = prove
 (`!m n:int32.
     ~(ival(word_sub m n) < &0 <=> ~(ival m - ival n = ival(word_sub m n)))
     <=> ival m < ival n`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`m:int32`; `n:int32`] ICONG_WORD_SUB) THEN
  MP_TAC(ISPEC `m:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `n:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `word_sub m n:int32` IVAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN
  SPEC_TAC(`ival(word_sub m n:int32)`,`d:int`) THEN
  SPEC_TAC(`ival(m:int32)`,`x:int`) THEN SPEC_TAC(`ival(n:int32)`,`y:int`) THEN
  REWRITE_TAC[int_congruent] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:int`) THEN
  SUBGOAL_THEN `-- &2 < k /\ k:int < &2` MP_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_RPA_INT3) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC);;

let S2N_RPA_IVAL_ZX16 = prove
 (`!x:int16. ival(word_zx x:int32) = &(val x)`,
  GEN_TAC THEN REWRITE_TAC[ival; S2N_RPA_VAL_ZX16; DIMINDEX_32] THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_RPA_LT16 = prove
 (`!len:int16.
     ~(ival(word_sub (word_zx len:int32) (word 16)) < &0 <=>
       ~(ival(word_zx len:int32) - &16 =
         ival(word_sub (word_zx len:int32) (word 16))))
     <=> val len < 16`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`word_zx(len:int16):int32`; `word 16:int32`] S2N_RPA_LT) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[S2N_RPA_IVAL_ZX16; INT_OF_NUM_LT]);;

let S2N_RPA_PAYLOAD = prove
 (`!len:int16.
     16 <= val len
     ==> word_and (word_sub (word_zx len:int32) (word 16)) (word 65535) =
         word(val len - 16) /\
         val(word(val len - 16):int32) = val len - 16`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word(val(len:int16) - 16):int32) = val len - 16`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `word_sub (word_zx len:int32) (word 16) = word(val(len:int16) - 16)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VAL_WORD_SUB_CASES; S2N_RPA_VAL_ZX16] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[ARITH_RULE `65535 = 2 EXP 16 - 1`; VAL_WORD_AND_MASK_WORD] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* The arithmetic of the wipe: with 16 <= len <= iwc, the stuffer holds iwc *)
(* bytes and the plaintext len - 16, so iwc - (len - 16) bytes are wiped    *)

let S2N_RPA_WIPE_ARITH = prove
 (`!len:int16 iwc:int32.
     16 <= val len /\ val len <= val iwc
     ==> word_and (word_sub (word_zx len:int32) (word 16)) (word 65535) =
         word(val len - 16) /\
         val(word(val len - 16):int32) = val len - 16 /\
         ~(val iwc < val len - 16) /\
         val(word_sub iwc (word(val len - 16)):int32) =
         val iwc - (val len - 16) /\
         MIN (val iwc - (val len - 16)) (val iwc) = val iwc - (val len - 16) /\
         val iwc - (val iwc - (val len - 16)) = val len - 16 /\
         ~(val iwc - (val len - 16) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `len:int16` S2N_RPA_PAYLOAD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(len:int16) - 16 <= val(iwc:int32)` (fun th ->
    REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `MIN a b = if a <= b then a else b`] THEN
  SUBGOAL_THEN `val(iwc:int32) - (val(len:int16) - 16) <= val iwc`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_RPA_LEN_NZ = prove
 (`!len:int16. ~(val len < 16) ==> ~(word_zx len:int32 = word 0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; S2N_RPA_VAL_ZX16] THEN ARITH_TAC);;

let S2N_RPA_HI32 =
  let a = `a:int32` in
  GEN a (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [a; `word 32:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* Arithmetic on numerals and words that leaves the terms 2 EXP n alone      *)
(* (they must keep the form of the facts that discharge the preconditions),  *)
(* and the callee theorems specialized to the constant arguments of the      *)
(* calls.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RPA_REDUCE_CONV =
  let has_exp t = can (find_term (fun x -> match x with
      Const("EXP",_) -> true | _ -> false)) t in
  let conv t = if has_exp t then failwith "S2N_RPA_REDUCE_CONV"
               else (WORD_RED_CONV ORELSEC NUM_RED_CONV) t in
  REWRITE_CONV[MAX; MIN] THENC DEPTH_CONV conv THENC REWRITE_CONV[];;

let S2N_RPA_RAW_READ =
  let th = SPECL [`word_add conn (word 1712):int64`;
                  `word_zx(len:int16):int32`;
                  `idata:int64`; `word 0:int32`; `iwc:int32`; `ifl:byte`]
             S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`conn:int64`; `len:int16`; `idata:int64`; `iwc:int32`; `ifl:byte`]
   (REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; ADD_CLAUSES; LE_0;
                 S2N_RPA_VAL_ZX16] th);;

(* s2n_stuffer_write_bytes of n bytes into a 16-byte blob at the write      *)
(* cursor wc, with the high water mark wc                                    *)

let S2N_RPA_WRITE_BYTES n wc =
  let w32 i = mk_comb(`word:num->int32`,mk_small_numeral i) in
  let th = SPECL [`stuffer:int64`; `data:int64`; w32 n; `bdata:int64`;
                  `word 16:int32`; w32 wc; w32 wc]
            S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`stuffer:int64`; `data:int64`; `bdata:int64`]
   (CONV_RULE S2N_RPA_REDUCE_CONV th);;

let S2N_RPA_WRITE_BYTES_4 = S2N_RPA_WRITE_BYTES 4 0;;

let S2N_RPA_WRITE_BYTES_8 = S2N_RPA_WRITE_BYTES 8 4;;

(* The conditions of s2n_tls13_aead_aad_init for a 5-byte blob, with the     *)
(* disjunctions associated to the left, as the case splits state them       *)

let S2N_RPA_AAD_INIT =
  let th = SPECL [`header:int64`; `ad:int64`; `t:byte`; `v:int16`;
                  `len:int16`; `adata:int64`; `word 5:int32`]
             S2N_TLS13_AEAD_AAD_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`header:int64`; `ad:int64`; `t:byte`; `v:int16`; `len:int16`;
        `adata:int64`]
   (REWRITE_RULE[DISJ_ASSOC] (CONV_RULE S2N_RPA_REDUCE_CONV th));;

let S2N_RPA_INCREMENT =
  let th = SPECL [`blob:int64`; `data:int64`; `word 8:int32`;
                  `l:byte list`]
             S2N_INCREMENT_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`blob:int64`; `data:int64`; `l:byte list`]
   (REWRITE_RULE[ARITH_RULE `!x. 2 EXP 64 <= x + 1 <=> ~(x + 1 < 2 EXP 64)`]
     (REWRITE_RULE[ARITH_RULE `256 EXP 8 = 2 EXP 64`]
       (CONV_RULE S2N_RPA_REDUCE_CONV th)));;

let S2N_RPA_SKIP_READ =
  let th = SPECL [`stuffer:int64`; `word 0:int32`; `word 0:int32`;
                  `wc:int32`]
             S2N_STUFFER_SKIP_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`stuffer:int64`; `wc:int32`]
   (REWRITE_RULE[WORD_ADD_0; VAL_WORD_0; ADD_CLAUSES; LE_0; LT]
     (CONV_RULE S2N_RPA_REDUCE_CONV th));;

let S2N_RPA_WIPE_N =
  let th = SPECL [`stuffer:int64`; `n:int32`; `bdata:int64`; `size:int32`;
                  `word 0:int32`; `wc:int32`]
             S2N_STUFFER_WIPE_N_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`stuffer:int64`; `n:int32`; `bdata:int64`; `size:int32`; `wc:int32`]
   (REWRITE_RULE[VAL_WORD_0; ARITH_RULE `!x. MIN 0 x = 0`] th);;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers: the current state, the value of a component in it,   *)
(* stack addresses, non-NULL addresses and bounds in regions disjoint from  *)
(* (word 0,1), the facts read Wn s = word_zx v (as in                       *)
(* s2n_calculate_transcript_digest_proof.ml), S2N_SUBROUTINE_SIM_TAC with    *)
(* the arguments named by the callee's variables (as there), and S2N_RUN_TAC *)
(* of common.ml with extra stops.                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_rpa_state_num w =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "s2n_rpa_state_num";;

let s2n_rpa_value (asl,w) c =
  let l = mk_comb(c,rand w) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let s2n_rpa_pc (asl,w) = s2n_rpa_value (asl,w) `read PC`;;

let s2n_rpa_sp n =
  mk_binop `word_add:int64->int64->int64` `stackpointer:int64`
   (mk_comb(`word:num->int64`, mk_small_numeral n));;

(* Non-NULL addresses at the offsets offs in the region (a,n), from its     *)
(* disjointness from (word 0,1)                                             *)

let S2N_RPA_NONZERO_TAC a n offs =
  W(fun (asl,w) ->
    let tm = list_mk_icomb "nonoverlapping"
               [mk_pair(a,mk_small_numeral n); `(word 0:int64,1)`] in
    let th = snd(find (fun (_,th) -> concl th = tm) asl) in
    MAP_EVERY (fun i ->
      ASSUME_TAC(MATCH_MP S2N_RPA_NONZERO
        (CONJ th (EQT_ELIM(NUM_LT_CONV
          (mk_binop `(<):num->num->bool` (mk_small_numeral i)
                    (mk_small_numeral n)))))))
     offs);;

(* val(sp + i) + k <= 2 EXP 64 for an offset i into the stack region         *)

let S2N_RPA_STACK_BOUND_TAC i k =
  let tm = mk_binop `(<=):num->num->bool`
    (mk_binop `(+):num->num->num`
      (mk_comb(`val:int64->num`,s2n_rpa_sp i)) (mk_small_numeral k))
    `2 EXP 64` in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [MP_TAC(SPECL [`stackpointer:int64`; `4400`; mk_small_numeral i;
                  mk_small_numeral k] S2N_RPA_VAL_OFFSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ARITH_TAC; SIMP_TAC[]];
    ALL_TAC];;

let S2N_RPA_WFACT_TAC n =
  W(fun (asl,w) ->
    let s = rand w in
    let xc = mk_const("X"^string_of_int n,[])
    and wc = mk_const("W"^string_of_int n,[]) in
    let xr = list_mk_icomb "read" [xc; s] in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = xr)
                      asl) in
    let wr = list_mk_icomb "read" [wc; s] in
    let wth = (REWRITE_CONV[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                            READ_ZEROTOP_32] THENC REWRITE_CONV[th]) wr in
    ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[WORD_ZX_ZX_32_64;
                                                S2N_RPA_ZX16] THENC
                                   TRY_CONV WORD_REDUCE_CONV)) wth));;

let S2N_RPA_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_RPA_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_RPA_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_RPA_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_RPA_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (_,w) ->
      if is_imp w && is_imp(lhand w) then ANTS_TAC THENL [side_tac; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
           (ASM_REWRITE_TAC[WORD_SUB_0; WORD_ADD_0] THEN NO_TAC) ORELSE
           (W(fun (_,w) ->
              print_string "S2N_RPA_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_RPA_SIM_TAC: a precondition left")));;

let s2n_rpa_sim th =
  S2N_RPA_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_RPA_EX, th);;

let s2n_rpa_env =
  ["pc",`pc:num`; "returnaddress",`read X30 s`; "stackpointer",`read SP s`;
   "tga",`tga:int64`; "tlsb",`tlsb:int64`; "ea",`ea:int64`; "el",`el:num`;
   "ev",`ev:num`; "mmf",`mmf:int64`; "msf",`msf:int64`];;

(* S2N_RUN_TAC of common.ml, also stopping at the offsets in stops          *)

let S2N_RPA_RUN_UNTIL_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RPA_RUN_UNTIL_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_RPA_RUN_UNTIL_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RPA_RUN_UNTIL_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) stops ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_RPA_RUN_UNTIL_TAC: TLS variable")
              | None -> failwith "S2N_RPA_RUN_UNTIL_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* Blobs and stuffers in the frame: the data pointer and the size of the 24 *)
(* bytes at a as facts about the number v of their bytes (the blob is copied *)
(* into the stuffer by s2n_stuffer_init as that number), and the bytes8      *)
(* facts of an explicit byte list from a fact about the number of its bytes. *)
(* ------------------------------------------------------------------------- *)

let S2N_RPA_BLOB_NUM_TAC a v =
  W(fun (asl,w) ->
    let s = rand w in
    let tm = vsubst [a,`a:int64`; s,`s:armstate`]
               `read (memory :> bytes(a:int64,24)) (s:armstate)` in
    let vv = mk_var(v,`:num`) in
    ABBREV_TAC (mk_eq(vv,tm)) THEN
    W(fun (asl,w) ->
      let ab = snd(find (fun (_,th) -> concl th = mk_eq(tm,vv)) asl) in
      let f1,f2 = CONJ_PAIR(CONV_RULE(ONCE_DEPTH_CONV
                    NORMALIZE_RELATIVE_ADDRESS_CONV)
                    (MATCH_MP S2N_RPA_BYTES24_FIELDS ab)) in
      let find_eq l = snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhand(concl th) = l) asl) in
      let e1 = find_eq (lhand(concl f1)) and e2 = find_eq (lhand(concl f2)) in
      ASSUME_TAC(TRANS (SYM f1) e1) THEN ASSUME_TAC(TRANS (SYM f2) e2)));;

let S2N_RPA_BLOB_FIELDS_TAC a v =
  W(fun (asl,w) ->
    let s = rand w in
    let tm = vsubst [a,`a:int64`; s,`s:armstate`]
               `read (memory :> bytes(a:int64,24)) (s:armstate)` in
    let vv = mk_var(v,`:num`) in
    let ab = snd(find (fun (_,th) -> concl th = mk_eq(tm,vv)) asl) in
    let pure = filter (fun th -> vfree_in vv (concl th) &&
                         not(can (find_term (fun t -> type_of t = `:armstate`))
                                 (concl th)))
                      (map snd asl) in
    STRIP_ASSUME_TAC(REWRITE_RULE pure
      (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (MATCH_MP S2N_RPA_BYTES24_FIELDS ab))));;

let S2N_RPA_BYTE8_TAC th =
  let n = snd(dest_pair(rand(rand(lhand(lhand(concl th)))))) in
  let nn = dest_small_numeral n in
  let l = mk_list(replicate `word 0:byte` nn,`:byte`) in
  let th' =
    if rand(concl th) = `0` then
      TRANS th (CONV_RULE(LAND_CONV(REWRITE_CONV[num_of_bytelist;
        VAL_WORD_0] THENC NUM_REDUCE_CONV))
        (REFL(mk_comb(`num_of_bytelist`,l))))
    else th in
  let l' = rand(rand(concl th')) in
  let lth = LENGTH_CONV(mk_comb(`LENGTH:byte list->num`,l')) in
  let bth = MATCH_MP S2N_RPA_BYTES_BYTELIST (CONJ th' lth) in
  let eth = CONV_RULE(LAND_CONV BYTELIST_EXPAND_CONV) bth in
  STRIP_ASSUME_TAC(REWRITE_RULE[CONS_11] eth);;

let s2n_rpa_ivlist =
  mk_list(map (fun i -> mk_var("iv_"^string_of_int i,`:byte`)) (0--11),
          `:byte`);;

let s2n_rpa_qlist =
  mk_list(map (fun i -> mk_var("q_"^string_of_int i,`:byte`)) (0--7),
          `:byte`);;

(* ------------------------------------------------------------------------- *)
(* The calls of the callees in the image.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RPA_CS = S2N_CALCULATE_STACKTRACE_TAC S2N_RPA_EX;;

let S2N_RPA_BLOB_INIT_CALL k =
  S2N_RPA_WFACT_TAC 2 THEN
  W(fun g -> s2n_rpa_sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["b",`read X0 s`; "data",`read X1 s`; "size",s2n_rpa_value g `read W2`] @
    s2n_rpa_env) k);;

let S2N_RPA_RAW_READ_CALL k =
  S2N_RPA_WFACT_TAC 1 THEN
  s2n_rpa_sim S2N_RPA_RAW_READ
   (["conn",`conn:int64`; "len",`len:int16`; "idata",`idata:int64`;
     "iwc",`iwc:int32`; "ifl",`ifl:byte`] @ s2n_rpa_env) k;;

let S2N_RPA_STUFFER_INIT_CALL k =
  W(fun g ->
    let b = s2n_rpa_value g `read X1` in
    S2N_RPA_BLOB_NUM_TAC b "ivblob") THEN
  s2n_rpa_sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["stuffer",`read X0 s`; "b",`read X1 s`; "blob",`ivblob:num`] @
    s2n_rpa_env) k;;

(* The two writes of the nonce: 4 zero bytes, then the sequence number, each *)
(* followed by its bytes8 facts                                             *)

let S2N_RPA_WRITE_BYTES_CALL k =
  W(fun g ->
    let x2 = s2n_rpa_value g `read X2` in
    let s = rand(snd g) in
    S2N_RPA_BLOB_FIELDS_TAC (s2n_rpa_sp 4360) "ivblob" THEN
    S2N_RPA_WFACT_TAC 2 THEN
    if x2 = `word 4:int64` then
      SUBGOAL_THEN (vsubst[s,`s:armstate`]
         `read (memory :> bytes(word_add (stackpointer:int64) (word 4336),4))
            (s:armstate) = 0`)
       ASSUME_TAC THENL
       [ASM_REWRITE_TAC[S2N_RPA_BYTES32; VAL_WORD_0]; ALL_TAC] THEN
      s2n_rpa_sim S2N_RPA_WRITE_BYTES_4
       (["stuffer",`read X0 s`; "data",`read X1 s`;
         "bdata",s2n_rpa_sp 4248;
         "fl",`read (memory :> bytes8 (word_add stackpointer (word 4396))) s`;
         "x",`0`] @ s2n_rpa_env) k THEN
      W(fun g' -> let s' = rand(snd g') in
        FIRST_ASSUM(S2N_RPA_BYTE8_TAC o check (fun th ->
          concl th = vsubst[s',`s:armstate`]
           `read (memory :> bytes(word_add (stackpointer:int64) (word 4248),4))
              (s:armstate) = 0`)))
    else
      s2n_rpa_sim S2N_RPA_WRITE_BYTES_8
       (["stuffer",`read X0 s`; "data",`read X1 s`;
         "bdata",s2n_rpa_sp 4248;
         "fl",`read (memory :> bytes8 (word_add stackpointer (word 4396))) s`;
         "x",mk_comb(`num_of_bytelist`,s2n_rpa_qlist)] @
        s2n_rpa_env) k THEN
      W(fun g' -> let s' = rand(snd g') in
        FIRST_ASSUM(S2N_RPA_BYTE8_TAC o check (fun th ->
          concl th = vsubst[s',`s:armstate`]
           (mk_eq(`read (memory :> bytes(word_add (stackpointer:int64)
                                           (word 4252),8)) (s:armstate)`,
                  mk_comb(`num_of_bytelist`,s2n_rpa_qlist)))))));;

let S2N_RPA_AAD_INIT_CALL k =
  s2n_rpa_sim S2N_RPA_AAD_INIT
   (["header",`read X0 s`; "ad",`read X1 s`; "t",`t:byte`; "v",`v:int16`;
     "len",`len:int16`; "adata",s2n_rpa_sp 4232;
     "e0",`read (memory :> bytes32(word_add tlsb (word 32))) s`] @
    s2n_rpa_env) k;;

let S2N_RPA_INC_CALL k =
  ASM_CASES_TAC (mk_binop `(<):num->num->bool`
    (mk_binop `(+):num->num->num` (mk_comb(`tls_num`,s2n_rpa_qlist)) `1`)
    `2 EXP 64`) THEN
  s2n_rpa_sim S2N_RPA_INCREMENT
   (["blob",`read X0 s`; "data",`seqp:int64`; "l",s2n_rpa_qlist] @
    s2n_rpa_env) k;;

let S2N_RPA_REREAD_CALL k =
  s2n_rpa_sim S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["stuffer",`read X0 s`] @ s2n_rpa_env) k;;

let S2N_RPA_SKIP_READ_CALL k =
  S2N_RPA_WFACT_TAC 1 THEN
  s2n_rpa_sim S2N_RPA_SKIP_READ
   (["stuffer",`read X0 s`; "wc",`iwc:int32`] @ s2n_rpa_env) k;;

let S2N_RPA_SUB_OVERFLOW_CALL k =
  W(fun (asl,w) -> let s = rand w in
    SUBGOAL_THEN (vsubst[s,`s:armstate`]
      `read W0 (s:armstate) = (iwc:int32) /\
       read W1 s = word(val(len:int16) - 16):int32`)
     STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_SUB_0; S2N_RPA_ZXZX];
      ALL_TAC]) THEN
  s2n_rpa_sim S2N_SUB_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["a",`iwc:int32`; "b",`word(val(len:int16) - 16):int32`;
     "out",`read X2 s`] @ s2n_rpa_env) k;;

let S2N_RPA_WIPE_N_CALL k =
  W(fun (asl,w) -> let s = rand w in
    SUBGOAL_THEN (vsubst[s,`s:armstate`]
      `read W1 (s:armstate) =
       word_sub (iwc:int32) (word(val(len:int16) - 16))`)
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_SUB_0; S2N_RPA_ZXZX];
      ALL_TAC]) THEN
  s2n_rpa_sim S2N_RPA_WIPE_N
   (["stuffer",`read X0 s`;
     "n",`word_sub (iwc:int32) (word(val(len:int16) - 16))`;
     "bdata",`idata:int64`; "size",`isize:int32`; "wc",`iwc:int32`] @
    s2n_rpa_env) k;;

let s2n_rpa_subs extra =
  [layout "s2n_calculate_stacktrace",
   (fun k -> S2N_RPA_CS [`pc:num`; `read X30 s`] k);
   layout "s2n_blob_init", S2N_RPA_BLOB_INIT_CALL] @ extra;;

let S2N_RPA_RUN_TAC extra stops =
  S2N_RPA_RUN_UNTIL_TAC (S2N_RPA_EX, s2n_rpa_subs extra) stops;;

(* The lemmas that resolve the branches on the flags and the sizes           *)

let s2n_rpa_lemmas () =
  [VAL_EQ_0; WORD_SUB_0; INT_SUB_RZERO; S2N_RPA_ZXZX;
   MATCH_MP S2N_RPA_BIT2_OR (ASSUME `bit 2 (flg:int32)`);
   MATCH_MP S2N_RPA_BIT2W (ASSUME `bit 2 (flg:int32)`)];;

(* Resolve the PC of the current state with the lemmas and the assumptions  *)
(* and simulate on, at most 20 times, until the return, the call of a       *)
(* function pointer or one of the offsets in stops                           *)

let S2N_RPA_DRIVE_TAC lemmas extra stops =
  let run = S2N_RPA_RUN_TAC extra stops in
  let pc_off t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let rec drive n (asl,w as g) =
    if n = 0 then ALL_TAC g else
    let pcv = s2n_rpa_pc g in
    if pcv = `returnaddress:int64` || is_var pcv ||
       (match pc_off pcv with Some m -> mem m stops | None -> false)
    then ALL_TAC g
    else (S2N_PC_TAC lemmas THEN run THEN drive (n - 1)) g in
  run THEN drive 20;;

(* ------------------------------------------------------------------------- *)
(* The nonce. At s0 the bytes of the sequence number and of the implicit IV  *)
(* become byte variables q_i and iv_i (the 8 bytes as a number are kept for  *)
(* the write of the sequence number). The XOR loop is unrolled: iteration i  *)
(* (from 1) from the state before its first instruction, with the fact for   *)
(* its load of the IV in the form of the address the code computes. After    *)
(* the loop the 12 bytes of the buffer are the nonce of RFC 8446, 5.3, and   *)
(* the byte facts are replaced by bytelist facts.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RPA_DIGITS_TAC =
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [READ_BYTELIST_EQ_BYTES] o
    check (fun th -> concl th =
      `read (memory :> bytelist(seqp,8)) s0 = seq`)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  BYTELIST_DIGITIZE_TAC "q_" `read (memory :> bytelist(seqp,8)) s0` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `seq:byte list`)) THEN
  BYTELIST_DIGITIZE_TAC "iv_" `read (memory :> bytelist(ivp,12)) s0` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ivb:byte list`));;

let S2N_RPA_LOOP_ITER_TAC i =
  W(fun (asl,w) ->
    let k = s2n_rpa_state_num w in
    let s = mk_var("s"^string_of_int(k+1),`:armstate`) in
    let ivi = mk_var("iv_"^string_of_int(i-1),`:byte`) in
    let addr = mk_binop `word_add:int64->int64->int64`
                 `word_sub (ivp:int64) (word 1)`
                 (mk_comb(`word:num->int64`,mk_small_numeral i)) in
    let addr' = if i = 1 then `ivp:int64` else
                mk_binop `word_add:int64->int64->int64` `ivp:int64`
                 (mk_comb(`word:num->int64`,mk_small_numeral(i-1))) in
    let fact = mk_eq(vsubst[addr,`a:int64`; s,`s:armstate`]
                 `read (memory :> bytes8 (a:int64)) (s:armstate)`, ivi) in
    ARM_STEPS_TAC S2N_RPA_EX [k+1] THEN
    SUBGOAL_THEN fact ASSUME_TAC THENL
     [SUBGOAL_THEN (mk_eq(addr,addr')) SUBST1_TAC THENL
       [CONV_TAC WORD_RULE; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ARM_STEPS_TAC S2N_RPA_EX ((k+2)--(k+11)));;

let S2N_RPA_LOOP_TAC = MAP_EVERY S2N_RPA_LOOP_ITER_TAC (1--12);;

let s2n_rpa_byte8_facts (asl,w) =
  let s = rand w in
  filter (fun th -> is_eq(concl th) &&
           (match lhand(concl th) with
              Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
                Comb(Const("bytes8",_),_))),s') -> s' = s
            | _ -> false)) (map snd asl);;

let S2N_RPA_NONCE_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let lhs = vsubst[s,`s:armstate`]
      `read (memory :> bytelist(word_add (stackpointer:int64) (word 4248),12))
            (s:armstate)` in
    let rhs = list_mk_comb(`tls_record_nonce`,
                [s2n_rpa_ivlist; mk_comb(`tls_num`,s2n_rpa_qlist)]) in
    let lth = CONJ
      (LENGTH_CONV(mk_comb(`LENGTH:byte list->num`,s2n_rpa_ivlist)))
      (LENGTH_CONV(mk_comb(`LENGTH:byte list->num`,s2n_rpa_qlist))) in
    let nth = MATCH_MP S2N_RECORD_PARSE_AEAD_NONCE lth in
    let facts = s2n_rpa_byte8_facts (asl,w) in
    SUBGOAL_THEN (mk_eq(lhs,rhs)) ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [nth] THEN
      CONV_TAC(RAND_CONV(REWRITE_CONV
        [ARITH_RULE `4 = SUC(SUC(SUC(SUC 0)))`; REPLICATE; APPEND; MAP2])) THEN
      CONV_TAC(LAND_CONV BYTELIST_EXPAND_CONV) THEN
      REWRITE_TAC facts THEN REWRITE_TAC[CONS_11] THEN
      REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST;
      ALL_TAC]);;

let S2N_RPA_CLEAN_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let lhs = vsubst[s,`s:armstate`]
      `read (memory :> bytelist(seqp:int64,8)) (s:armstate)` in
    let facts = s2n_rpa_byte8_facts (asl,w) in
    SUBGOAL_THEN (mk_eq(lhs,s2n_rpa_qlist)) ASSUME_TAC THENL
     [CONV_TAC(LAND_CONV BYTELIST_EXPAND_CONV) THEN REWRITE_TAC facts;
      ALL_TAC] THEN
    let is_base b a = a = b ||
      (match a with Comb(Comb(Const("word_add",_),b'),_) -> b' = b
       | _ -> false) in
    let is_buf a =
      match a with
        Comb(Comb(Const("word_add",_),Var("stackpointer",_)),
             Comb(Const("word",_),n)) ->
          let k = dest_small_numeral n in 4248 <= k && k < 4260
      | _ -> false in
    let drop th =
      match concl th with
        Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
            Comb(Const("bytes8",_),a))),_)),_) ->
          is_base `seqp:int64` a || is_base `ivp:int64` a || is_buf a ||
          is_base `word_sub (ivp:int64) (word 1)` a
      | _ -> false in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check drop)));;

(* ------------------------------------------------------------------------- *)
(* The call of the decrypt function through its contract (labelled dec),    *)
(* after the facts about the blob en are normalized.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_RPA_EN_NORM_TAC =
  let targets = [s2n_rpa_sp 4296; s2n_rpa_sp 4288] in
  let is_target th =
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
        Comb(Comb(Const(":>",_),_),Comb(_,a))),_)),_) -> mem a targets
    | _ -> false in
  RULE_ASSUM_TAC(fun th ->
    if is_target th
    then CONV_RULE(RAND_CONV(REWRITE_CONV[WORD_SUB_0; WORD_ADD_0;
                                          S2N_RPA_ZXZX; S2N_RPA_ZX16] THENC
                             TRY_CONV WORD_REDUCE_CONV)) th
    else th);;

let S2N_RPA_SIDE_TAC =
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
         NONOVERLAPPING_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         W(fun (_,w) ->
           print_string "S2N_RPA_SIDE_TAC: unproved condition:\n";
           print_term w; print_newline();
           FAIL_TAC "S2N_RPA_SIDE_TAC")];;

let S2N_RPA_DECRYPT_TAC =
  W(fun (asl,w) ->
    let k = s2n_rpa_state_num w + 1 in
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let nonce = list_mk_comb(`tls_record_nonce`,
                  [s2n_rpa_ivlist; mk_comb(`tls_num`,s2n_rpa_qlist)]) in
    let ilist =
      [`key:int64`; s2n_rpa_sp 4312; s2n_rpa_sp 4264; s2n_rpa_sp 4288;
       `actx:int64`; s2n_rpa_sp 4248; s2n_rpa_sp 4232; `word 5:int32`;
       `idata:int64`; `word_zx(len:int16):int32`; `a:num`; `k:byte list`;
       nonce; `CONS (t:byte) (APPEND (tls_u16 v) (tls_u16 len))`;
       `ct:byte list`; `m:num`; mk_comb(`read X30`,s);
       mk_comb(`read SP`,s)] in
    REMOVE_THEN "dec" (fun th ->
      MP_TAC(REWRITE_RULE[S2N_RPA_VAL_ZX16]
              (CONV_RULE S2N_RPA_REDUCE_CONV (SPECL ilist th))) THEN
      ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                      MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                      MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                      MODIFIABLE_UPPER_SIMD_REGS; fst S2N_RPA_EX] THEN
      REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
      ANTS_TAC THENL [S2N_RPA_SIDE_TAC; ALL_TAC] THEN
      CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
      ASM_REWRITE_TAC[] THEN
      ARM_BIGSTEP_TAC S2N_RPA_EX ("s"^string_of_int k)));;

(* ------------------------------------------------------------------------- *)
(* The end of a path, with the result predicate expanded at the state, the  *)
(* values of 16-bit and 32-bit variables abbreviated for the frame           *)
(* (CONTAINED_TAC ignores the facts about val), and the region of AWS-LC     *)
(* after the decryption (m') as the witness.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_RPA_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[s2n_record_parse_aead_result_gcc13_O2;
              GSYM READ_COMPONENT_COMPOSE] THEN
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32` || ty = `:int16`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs) THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

let S2N_RPA_END_TAC =
  S2N_RPA_FINAL_TAC THEN TRY(EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RPA_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`cs:int64`; `conn:int64`; `h:int64`; `ivp:int64`; `mac:int64`;
    `seqp:int64`; `key:int64`; `ra:int64`; `c:int64`; `flg:int32`;
    `decf:int64`; `t:byte`; `v:int16`; `len:int16`; `idata:int64`;
    `isize:int32`; `iwc:int32`; `ifl:byte`; `apv:byte`; `isv:int32`;
    `ivb:byte list`; `seq:byte list`; `actx:int64`; `a:num`;
    `k:byte list`; `ct:byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 4400 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `opf:int64`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let dec,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    LABEL_TAC "dec"
     (REWRITE_RULE[s2n_record_parse_aead_decrypt_contract_gcc13_O2] dec) THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4400):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_RPA_NONZERO_TAC `stackpointer:int64` 4400
   [4264; 4232; 4288; 4312; 4248; 4360; 4336; 4228] THEN
  S2N_RPA_NONZERO_TAC `conn:int64` 4280 [1712] THEN
  SUBGOAL_THEN `~(val(iwc:int32) < val(len:int16))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `val(stackpointer:int64) + 4400 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RPA_NOWRAP THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_RPA_STACK_BOUND_TAC 4248 16;;

let S2N_RPA_INIT_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
  ENSURES_PRESERVED_TAC "x26_init" `X26` THEN
  ENSURES_PRESERVED_TAC "x27_init" `X27` THEN
  ENSURES_PRESERVED_TAC "x28_init" `X28` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

(* From the start to the test of the length against the tag (the nonce on    *)
(* the way)                                                                  *)

let S2N_RPA_TO_LENGTH_TAC =
  S2N_RPA_INIT_TAC THEN S2N_RPA_DIGITS_TAC THEN
  ARM_STEPS_TAC S2N_RPA_EX (1--27) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RPA_ZXZX;
    MATCH_MP S2N_RPA_BIT2 (ASSUME `bit 2 (flg:int32)`)]) THEN
  S2N_RPA_BLOB_INIT_CALL 28 THEN
  ARM_STEPS_TAC S2N_RPA_EX (29--35) THEN
  S2N_RPA_RAW_READ_CALL 36 THEN
  S2N_RPA_DRIVE_TAC (s2n_rpa_lemmas())
   [layout "s2n_stuffer_init", S2N_RPA_STUFFER_INIT_CALL;
    layout "s2n_stuffer_write_bytes", S2N_RPA_WRITE_BYTES_CALL]
   [layout "s2n_record_parse_aead_loop1"] THEN
  S2N_RPA_LOOP_TAC THEN S2N_RPA_NONCE_TAC THEN S2N_RPA_CLEAN_TAC THEN
  S2N_RPA_RUN_TAC [] [];;

(* After the decryption: success (the plaintext pt) or one of the errors    *)

let S2N_RPA_AFTER_DECRYPT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    if exists (fun (_,th) ->
         concl th = mk_eq(mk_comb(`read X0`,s),`word 0:int64`)) asl then
      ABBREV_TAC(mk_eq(`pt:byte list`,
        vsubst[s,`s:armstate`]
          `read (memory :> bytelist(idata,val(len:int16) - 16))
                (s:armstate)`)) THEN
      S2N_RPA_RUN_TAC
       [layout "s2n_increment_sequence_number", S2N_RPA_INC_CALL;
        layout "s2n_stuffer_reread", S2N_RPA_REREAD_CALL] [] THEN
      W(fun g ->
        if s2n_rpa_pc g = `returnaddress:int64` then S2N_RPA_END_TAC
        else
          ASM_CASES_TAC `val(apv:byte) <= 32` THEN
          S2N_PC_TAC [S2N_RPA_ZXZX; S2N_RPA_HI32; S2N_RPA_VAL_ZX8;
                      GSYM NOT_LE] THEN
          S2N_RPA_RUN_TAC
           [layout "s2n_stuffer_skip_read", S2N_RPA_SKIP_READ_CALL;
            layout "s2n_sub_overflow", S2N_RPA_SUB_OVERFLOW_CALL;
            layout "s2n_stuffer_wipe_n", S2N_RPA_WIPE_N_CALL] [] THEN
          S2N_RPA_END_TAC)
    else S2N_RPA_RUN_TAC [] [] THEN S2N_RPA_END_TAC);;

let S2N_RECORD_PARSE_AEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECORD_PARSE_AEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_RPA_INTRO_TAC THEN S2N_RPA_TO_LENGTH_TAC THEN
  ASM_CASES_TAC `val(len:int16) < 16` THENL
   [(* A record shorter than the tag *)
    S2N_PC_TAC [S2N_RPA_ZXZX; S2N_RPA_LT16] THEN
    S2N_RPA_RUN_TAC [] [] THEN S2N_RPA_FINAL_TAC;
    ALL_TAC] THEN
  S2N_PC_TAC [S2N_RPA_ZXZX; S2N_RPA_LT16] THEN
  SUBGOAL_THEN `16 <= val(len:int16) /\ val len <= val(isize:int32)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`len:int16`; `iwc:int32`] S2N_RPA_WIPE_ARITH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_RPA_DRIVE_TAC (s2n_rpa_lemmas()) []
   [layout "s2n_tls13_aead_aad_init"] THEN
  ASM_CASES_TAC `~(t:byte = word 23) \/ ~(v:int16 = word 771)` THENL
   [(* The wrong content type or version *)
    S2N_RPA_AAD_INIT_CALL 250 THEN
    S2N_RPA_DRIVE_TAC (s2n_rpa_lemmas()) [] [] THEN S2N_RPA_FINAL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `16640 < val(len:int16)` THENL
   [(* A record longer than 2^14 + 256 *)
    S2N_RPA_AAD_INIT_CALL 250 THEN
    S2N_RPA_DRIVE_TAC (s2n_rpa_lemmas()) [] [] THEN S2N_RPA_FINAL_TAC;
    ALL_TAC] THEN
  (* The decryption *)
  S2N_RPA_AAD_INIT_CALL 250 THEN
  S2N_RPA_DRIVE_TAC
   (MATCH_MP S2N_RPA_LEN_NZ (ASSUME `~(val(len:int16) < 16)`)::
    s2n_rpa_lemmas()) [] [] THEN
  S2N_RPA_EN_NORM_TAC THEN S2N_RPA_DECRYPT_TAC THEN
  S2N_RPA_AFTER_DECRYPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The contract of the decrypt function, from the theorems of the AES-GCM    *)
(* and ChaCha20-Poly1305 decrypt functions, for an EVP_AEAD_CTX_open that    *)
(* uses at most 4032 bytes of stack: the theorem of the function for the     *)
(* output in place (odata = idata, osize = isize) and the IV size 12, with   *)
(* its stack region inside that of the contract (S2N_RPA_DEC_CONTAINED), and *)
(* its precondition, postcondition and frame weakened to those of the        *)
(* contract.                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_RPA_ENSURES_WEAKEN = prove
 (`!P Q C P' Q' C'.
     ensures arm P Q C
     ==> (!s. P' s ==> P s) /\ (!s. Q s ==> Q' s) /\ C subsumed C'
         ==> ensures arm P' Q' C'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC `C:armstate->armstate->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
  EXISTS_TAC `P:armstate->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:armstate->bool` THEN ASM_REWRITE_TAC[]);;

let S2N_RPA_DEC_CONTAINED = prove
 (`!(sp:int64) sk.
     sk + 64 <= 4096
     ==> contained (word_sub sp (word(sk + 64)),sk + 64)
                   (word_sub sp (word 4096),4096)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word(sk + 64))) (word_sub sp (word 4096)):int64 =
    word(4096 - (sk + 64))`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE `word_sub (word_sub x a) (word_sub x b):int64 =
                           word_sub b a`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(4096 - (sk + 64)) MOD 2 EXP 64 = 4096 - (sk + 64)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

(* Disjointness for the stack of the function from that of the contract     *)

let S2N_RPA_DEC_NOV_TAC =
  let stk = `(word_sub stackpointer (word 4096):int64,4096)` in
  let small t =
    match t with
      Comb(Comb(Const(",",_),Comb(Comb(Const("word_sub",_),_),
                                  Comb(Const("word",_),n))),_) ->
        not(is_numeral n)
    | _ -> false in
  let sub_tac =
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC stk THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RPA_DEC_CONTAINED THEN ASM_REWRITE_TAC[];
      NONOVERLAPPING_TAC] in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("nonoverlapping",_),x),y) when small x -> sub_tac
    | Comb(Comb(Const("nonoverlapping",_),x),y) when small y ->
        ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN sub_tac
    | _ -> NONOVERLAPPING_TAC ORELSE (ASM_REWRITE_TAC[] THEN NO_TAC));;

(* The frame of the function inside that of the contract (as in              *)
(* s2n_hash_reset_proof.ml, with the containment of the stacks above)        *)

let S2N_RPA_DEC_LEAF_TAC =
  let contained_tac =
    FIRST [MATCH_ACCEPT_TAC CONTAINED_REFL;
           MATCH_MP_TAC S2N_RPA_DEC_CONTAINED THEN ASM_REWRITE_TAC[]] in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN contained_tac in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_RPA_DEC_SUBSUMED_TAC =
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
      | _ -> S2N_RPA_DEC_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_RPA_DECRYPT_CONTRACT_TAC th =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_record_parse_aead_decrypt_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC
   [`key:int64`; `iv:int64`; `aad:int64`; `inb:int64`; `actx:int64`;
    `ivdata:int64`; `aaddata:int64`; `aadsize:int32`; `idata:int64`;
    `isize:int32`; `a:num`; `k:byte list`; `ivb:byte list`;
    `adb:byte list`; `ct:byte list`; `m:num`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(isize:int32) < 16)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`key:int64`; `iv:int64`; `aad:int64`; `inb:int64`; `inb:int64`;
    `actx:int64`; `ivdata:int64`; `word 12:int32`; `aaddata:int64`;
    `aadsize:int32`; `idata:int64`; `isize:int32`; `idata:int64`;
    `isize:int32`; `a:num`; `k:byte list`; `ivb:byte list`;
    `adb:byte list`; `ct:byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `opf:int64`;
    `sk:num`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] th) THEN
  ASM_REWRITE_TAC[ALL; ARITH_RULE `~(n < n - 16)`] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ARITH_RULE `n - 16 <= n`] THEN REPEAT CONJ_TAC THEN
    S2N_RPA_DEC_NOV_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP S2N_RPA_ENSURES_WEAKEN) THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN S2N_RPA_DEC_SUBSUMED_TAC];;

let S2N_RECORD_PARSE_AEAD_DECRYPT_AES_GCM = prove
 (`!pc tga opf sk tlsb ea el ev ka kl
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option).
     evp_aead_ctx_open_contract opf ea el ev sk ka kl aeadv blkv cipv ko
                                OPEN /\
     sk + 64 <= 4096
     ==> s2n_record_parse_aead_decrypt_contract_gcc13_O2
          (word(pc + s2n_aead_cipher_aes_gcm_decrypt)) 4096 pc tga opf tlsb
          ea el ev ka kl aeadv blkv cipv ko OPEN`,
  S2N_RPA_DECRYPT_CONTRACT_TAC
   S2N_AEAD_CIPHER_AES_GCM_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_RECORD_PARSE_AEAD_DECRYPT_CHACHA20_POLY1305 = prove
 (`!pc tga opf sk tlsb ea el ev ka kl
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option).
     evp_aead_ctx_open_contract opf ea el ev sk ka kl aeadv blkv cipv ko
                                OPEN /\
     sk + 64 <= 4096
     ==> s2n_record_parse_aead_decrypt_contract_gcc13_O2
          (word(pc + s2n_aead_chacha20_poly1305_decrypt)) 4096 pc tga opf
          tlsb ea el ev ka kl aeadv blkv cipv ko OPEN`,
  S2N_RPA_DECRYPT_CONTRACT_TAC
   S2N_AEAD_CHACHA20_POLY1305_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;
