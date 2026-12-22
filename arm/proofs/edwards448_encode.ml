(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Encoding of point on edwards448 in its compressed form.                   *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;

(**** print_literal_from_elf "arm/curve448/edwards448_encode.o";;
 ****)

let edwards448_encode_mc =
  define_assert_from_elf "edwards448_encode_mc" "arm/curve448/edwards448_encode.o"
[
  0xf9400029;       (* arm_LDR X9 X1 (Immediate_Offset (word 0)) *)
  0xa9438c22;       (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&56))) *)
  0xa9449424;       (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&72))) *)
  0xa9459c26;       (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&88))) *)
  0xf9403428;       (* arm_LDR X8 X1 (Immediate_Offset (word 104)) *)
  0xd3790129;       (* arm_UBFM X9 X9 57 0 *)
  0x39000002;       (* arm_STRB W2 X0 (Immediate_Offset (word 0)) *)
  0xd348fc42;       (* arm_LSR X2 X2 8 *)
  0x39000402;       (* arm_STRB W2 X0 (Immediate_Offset (word 1)) *)
  0xd348fc42;       (* arm_LSR X2 X2 8 *)
  0x39000802;       (* arm_STRB W2 X0 (Immediate_Offset (word 2)) *)
  0xd348fc42;       (* arm_LSR X2 X2 8 *)
  0x39000c02;       (* arm_STRB W2 X0 (Immediate_Offset (word 3)) *)
  0xd348fc42;       (* arm_LSR X2 X2 8 *)
  0x39001002;       (* arm_STRB W2 X0 (Immediate_Offset (word 4)) *)
  0xd348fc42;       (* arm_LSR X2 X2 8 *)
  0x39001402;       (* arm_STRB W2 X0 (Immediate_Offset (word 5)) *)
  0xd348fc42;       (* arm_LSR X2 X2 8 *)
  0x39001802;       (* arm_STRB W2 X0 (Immediate_Offset (word 6)) *)
  0xd348fc42;       (* arm_LSR X2 X2 8 *)
  0x39001c02;       (* arm_STRB W2 X0 (Immediate_Offset (word 7)) *)
  0x39002003;       (* arm_STRB W3 X0 (Immediate_Offset (word 8)) *)
  0xd348fc63;       (* arm_LSR X3 X3 8 *)
  0x39002403;       (* arm_STRB W3 X0 (Immediate_Offset (word 9)) *)
  0xd348fc63;       (* arm_LSR X3 X3 8 *)
  0x39002803;       (* arm_STRB W3 X0 (Immediate_Offset (word 10)) *)
  0xd348fc63;       (* arm_LSR X3 X3 8 *)
  0x39002c03;       (* arm_STRB W3 X0 (Immediate_Offset (word 11)) *)
  0xd348fc63;       (* arm_LSR X3 X3 8 *)
  0x39003003;       (* arm_STRB W3 X0 (Immediate_Offset (word 12)) *)
  0xd348fc63;       (* arm_LSR X3 X3 8 *)
  0x39003403;       (* arm_STRB W3 X0 (Immediate_Offset (word 13)) *)
  0xd348fc63;       (* arm_LSR X3 X3 8 *)
  0x39003803;       (* arm_STRB W3 X0 (Immediate_Offset (word 14)) *)
  0xd348fc63;       (* arm_LSR X3 X3 8 *)
  0x39003c03;       (* arm_STRB W3 X0 (Immediate_Offset (word 15)) *)
  0x39004004;       (* arm_STRB W4 X0 (Immediate_Offset (word 16)) *)
  0xd348fc84;       (* arm_LSR X4 X4 8 *)
  0x39004404;       (* arm_STRB W4 X0 (Immediate_Offset (word 17)) *)
  0xd348fc84;       (* arm_LSR X4 X4 8 *)
  0x39004804;       (* arm_STRB W4 X0 (Immediate_Offset (word 18)) *)
  0xd348fc84;       (* arm_LSR X4 X4 8 *)
  0x39004c04;       (* arm_STRB W4 X0 (Immediate_Offset (word 19)) *)
  0xd348fc84;       (* arm_LSR X4 X4 8 *)
  0x39005004;       (* arm_STRB W4 X0 (Immediate_Offset (word 20)) *)
  0xd348fc84;       (* arm_LSR X4 X4 8 *)
  0x39005404;       (* arm_STRB W4 X0 (Immediate_Offset (word 21)) *)
  0xd348fc84;       (* arm_LSR X4 X4 8 *)
  0x39005804;       (* arm_STRB W4 X0 (Immediate_Offset (word 22)) *)
  0xd348fc84;       (* arm_LSR X4 X4 8 *)
  0x39005c04;       (* arm_STRB W4 X0 (Immediate_Offset (word 23)) *)
  0x39006005;       (* arm_STRB W5 X0 (Immediate_Offset (word 24)) *)
  0xd348fca5;       (* arm_LSR X5 X5 8 *)
  0x39006405;       (* arm_STRB W5 X0 (Immediate_Offset (word 25)) *)
  0xd348fca5;       (* arm_LSR X5 X5 8 *)
  0x39006805;       (* arm_STRB W5 X0 (Immediate_Offset (word 26)) *)
  0xd348fca5;       (* arm_LSR X5 X5 8 *)
  0x39006c05;       (* arm_STRB W5 X0 (Immediate_Offset (word 27)) *)
  0xd348fca5;       (* arm_LSR X5 X5 8 *)
  0x39007005;       (* arm_STRB W5 X0 (Immediate_Offset (word 28)) *)
  0xd348fca5;       (* arm_LSR X5 X5 8 *)
  0x39007405;       (* arm_STRB W5 X0 (Immediate_Offset (word 29)) *)
  0xd348fca5;       (* arm_LSR X5 X5 8 *)
  0x39007805;       (* arm_STRB W5 X0 (Immediate_Offset (word 30)) *)
  0xd348fca5;       (* arm_LSR X5 X5 8 *)
  0x39007c05;       (* arm_STRB W5 X0 (Immediate_Offset (word 31)) *)
  0x39008006;       (* arm_STRB W6 X0 (Immediate_Offset (word 32)) *)
  0xd348fcc6;       (* arm_LSR X6 X6 8 *)
  0x39008406;       (* arm_STRB W6 X0 (Immediate_Offset (word 33)) *)
  0xd348fcc6;       (* arm_LSR X6 X6 8 *)
  0x39008806;       (* arm_STRB W6 X0 (Immediate_Offset (word 34)) *)
  0xd348fcc6;       (* arm_LSR X6 X6 8 *)
  0x39008c06;       (* arm_STRB W6 X0 (Immediate_Offset (word 35)) *)
  0xd348fcc6;       (* arm_LSR X6 X6 8 *)
  0x39009006;       (* arm_STRB W6 X0 (Immediate_Offset (word 36)) *)
  0xd348fcc6;       (* arm_LSR X6 X6 8 *)
  0x39009406;       (* arm_STRB W6 X0 (Immediate_Offset (word 37)) *)
  0xd348fcc6;       (* arm_LSR X6 X6 8 *)
  0x39009806;       (* arm_STRB W6 X0 (Immediate_Offset (word 38)) *)
  0xd348fcc6;       (* arm_LSR X6 X6 8 *)
  0x39009c06;       (* arm_STRB W6 X0 (Immediate_Offset (word 39)) *)
  0x3900a007;       (* arm_STRB W7 X0 (Immediate_Offset (word 40)) *)
  0xd348fce7;       (* arm_LSR X7 X7 8 *)
  0x3900a407;       (* arm_STRB W7 X0 (Immediate_Offset (word 41)) *)
  0xd348fce7;       (* arm_LSR X7 X7 8 *)
  0x3900a807;       (* arm_STRB W7 X0 (Immediate_Offset (word 42)) *)
  0xd348fce7;       (* arm_LSR X7 X7 8 *)
  0x3900ac07;       (* arm_STRB W7 X0 (Immediate_Offset (word 43)) *)
  0xd348fce7;       (* arm_LSR X7 X7 8 *)
  0x3900b007;       (* arm_STRB W7 X0 (Immediate_Offset (word 44)) *)
  0xd348fce7;       (* arm_LSR X7 X7 8 *)
  0x3900b407;       (* arm_STRB W7 X0 (Immediate_Offset (word 45)) *)
  0xd348fce7;       (* arm_LSR X7 X7 8 *)
  0x3900b807;       (* arm_STRB W7 X0 (Immediate_Offset (word 46)) *)
  0xd348fce7;       (* arm_LSR X7 X7 8 *)
  0x3900bc07;       (* arm_STRB W7 X0 (Immediate_Offset (word 47)) *)
  0x3900c008;       (* arm_STRB W8 X0 (Immediate_Offset (word 48)) *)
  0xd348fd08;       (* arm_LSR X8 X8 8 *)
  0x3900c408;       (* arm_STRB W8 X0 (Immediate_Offset (word 49)) *)
  0xd348fd08;       (* arm_LSR X8 X8 8 *)
  0x3900c808;       (* arm_STRB W8 X0 (Immediate_Offset (word 50)) *)
  0xd348fd08;       (* arm_LSR X8 X8 8 *)
  0x3900cc08;       (* arm_STRB W8 X0 (Immediate_Offset (word 51)) *)
  0xd348fd08;       (* arm_LSR X8 X8 8 *)
  0x3900d008;       (* arm_STRB W8 X0 (Immediate_Offset (word 52)) *)
  0xd348fd08;       (* arm_LSR X8 X8 8 *)
  0x3900d408;       (* arm_STRB W8 X0 (Immediate_Offset (word 53)) *)
  0xd348fd08;       (* arm_LSR X8 X8 8 *)
  0x3900d808;       (* arm_STRB W8 X0 (Immediate_Offset (word 54)) *)
  0xd348fd08;       (* arm_LSR X8 X8 8 *)
  0x3900dc08;       (* arm_STRB W8 X0 (Immediate_Offset (word 55)) *)
  0x3900e009;       (* arm_STRB W9 X0 (Immediate_Offset (word 56)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let EDWARDS448_ENCODE_EXEC = ARM_MK_EXEC_RULE edwards448_encode_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let ed448_encode = new_definition
  `ed448_encode (X,Y) =
        let x = num_of_int(X rem &p_448)
        and y = num_of_int(Y rem &p_448) in
        2 EXP 455 * x MOD 2 + y`;;

let EDWARDS448_ENCODE_CORRECT = time prove
 (`!z p x y pc.
      nonoverlapping (word pc,0x1c4) (z,57)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) edwards448_encode_mc /\
                read PC s = word pc /\
                C_ARGUMENTS [z; p] s /\
                bignum_pair_from_memory(p,7) s = (x,y))
           (\s. read PC s = word (pc + 0x1c0) /\
                (x < p_448 /\ y < p_448
                 ==> read (memory :> bytelist(z,57)) s =
                     bytelist_of_num 57 (ed448_encode (&x,&y))))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,57)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `p:int64`; `x:num`; `y:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES;
              PAIR_EQ; bignum_pair_from_memory] THEN
  STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes (p,8 * 7)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes (word_add p (word 56),8 * 7)) s0` THEN
  ARM_STEPS_TAC EDWARDS448_ENCODE_EXEC (1--112) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[LENGTH_BYTELIST_OF_NUM; NUM_OF_BYTELIST_OF_NUM] THEN
  MATCH_MP_TAC(MESON[MOD_LT] `x < e /\ x = y ==> x = y MOD e`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `256 EXP 57 = 2 EXP (8 * 57)`] THEN
    REWRITE_TAC[READ_BYTES_BOUND; READ_COMPONENT_COMPOSE];
    CONV_TAC(LAND_CONV BYTES_EXPAND_CONV) THEN ASM_REWRITE_TAC[]] THEN
  DISCARD_STATE_TAC "s112" THEN
  ASM_SIMP_TAC[ed448_encode; INT_OF_NUM_REM; MOD_LT; NUM_OF_INT_OF_NUM] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MAP_EVERY EXPAND_TAC ["x"; "y"] THEN
  REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(1,6)] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 * x = 2 * 2 EXP 63 * x`; MOD_MULT_ADD] THEN
  REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC WORD_BLAST);;

let EDWARDS448_ENCODE_SUBROUTINE_CORRECT = time prove
 (`!z p x y pc returnaddress.
      nonoverlapping (word pc,0x1c4) (z,57)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) edwards448_encode_mc /\
                read PC s = word pc /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; p] s /\
                bignum_pair_from_memory(p,7) s = (x,y))
           (\s. read PC s = returnaddress /\
                (x < p_448 /\ y < p_448
                 ==> read (memory :> bytelist(z,57)) s =
                     bytelist_of_num 57 (ed448_encode (&x,&y))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(z,57)])`,
  ARM_ADD_RETURN_NOSTACK_TAC EDWARDS448_ENCODE_EXEC
    EDWARDS448_ENCODE_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "edwards448_encode" subroutine_signatures)
    EDWARDS448_ENCODE_SUBROUTINE_CORRECT
    EDWARDS448_ENCODE_EXEC;;

let EDWARDS448_ENCODE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z p pc returnaddress.
           nonoverlapping (word pc,452) (z,57)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) edwards448_encode_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; p] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p z pc returnaddress /\
                         memaccess_inbounds e2 [p,112; z,57] [z,57]))
               (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars EDWARDS448_ENCODE_EXEC);;
