(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* zstd's HUF_isError and FSE_isError, compiled by gcc 12 at -O2 for AArch64 *)
(* (HUF_ISERROR_CORRECT and FSE_ISERROR_CORRECT): the tests of a result for  *)
(* an error code are exactly zstd_is_error, the definition that the          *)
(* statements of the other theorems use for the error codes.                 *)
(* ========================================================================= *)

needs "arm/proofs/utils/zstd_huf.ml";;

(*** FSE_isError at 0xc20 and HUF_isError at 0xc40, the same three     ***)
(*** instructions (cmn x0, #0x78; cset w0, hi; ret): the result 1 when ***)
(*** x0 + 120 carries out of 64 bits to a nonzero sum, else 0          ***)

let ISERR_EXEC = ARM_MK_EXEC_RANGES_RULE zstd_huf_gcc12_O2_mc
  [0xc20,0xc2c; 0xc40,0xc4c];;

let ISERR_COND = prove
 (`!x:int64.
     (2 EXP 64 <= val x + 120 /\ ~(val(word_add x (word 120)) = 0)) <=>
     zstd_is_error x`,
  GEN_TAC THEN
  REWRITE_TAC[zstd_is_error; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND_64) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_ADD_CASES; ARITH_RULE `120 < 18446744073709551616`] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let ISERR_TAC : tactic =
  REWRITE_TAC[GSYM puff_memsafe; C_ARGUMENTS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ISERR_EXEC (1--3) THEN
  PUFF_FINAL_TAC THEN ASM_REWRITE_TAC[ISERR_COND] THEN
  ASM_CASES_TAC `zstd_is_error x` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* For any x in X0, the result is 1 if zstd_is_error x and 0 otherwise, with *)
(* only X0 and the flags changed, and no loads or stores.                    *)
(* ------------------------------------------------------------------------- *)

let FSE_ISERROR_CORRECT = prove
 (`!pc returnaddress x e.
     ensures arm
      (\s. aligned_bytes_loaded s (word pc) zstd_huf_gcc12_O2_mc /\
           read PC s = word(pc + 0xc20) /\ read X30 s = returnaddress /\
           C_ARGUMENTS [x] s /\ read events s = e)
      (\s. read PC s = returnaddress /\
           read X0 s = (if zstd_is_error x then word 1 else word 0) /\
           (?e2. read events s = APPEND e2 e /\ memaccess_inbounds e2 [] []))
      (MAYCHANGE [PC; X0] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
       MAYCHANGE [events])`,
  ISERR_TAC);;

let HUF_ISERROR_CORRECT = prove
 (`!pc returnaddress x e.
     ensures arm
      (\s. aligned_bytes_loaded s (word pc) zstd_huf_gcc12_O2_mc /\
           read PC s = word(pc + 0xc40) /\ read X30 s = returnaddress /\
           C_ARGUMENTS [x] s /\ read events s = e)
      (\s. read PC s = returnaddress /\
           read X0 s = (if zstd_is_error x then word 1 else word 0) /\
           (?e2. read events s = APPEND e2 e /\ memaccess_inbounds e2 [] []))
      (MAYCHANGE [PC; X0] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
       MAYCHANGE [events])`,
  ISERR_TAC);;
