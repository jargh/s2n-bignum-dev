(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of blake2s_constprop_0_2_spec.ml, by cases on the    *)
(* key length kl (16 or 32), for each of which the code is straight-line:    *)
(* the zeroing of the state on the stack (REP STOSQ), the parameter words,   *)
(* the copy of the key into the buffer (the last 8 bytes, then a loop of     *)
(* (kl - 1) DIV 8 moves of 8 bytes from the start), memset of the rest of    *)
(* the buffer through the PLT, and blake2s_update and blake2s_final          *)
(* simulated with their theorems, as for AArch64.                            *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/blake2s_constprop_0_2_spec.ml";;

let WIREGUARD_BLAKE2S_CONSTPROP_0_2_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "blake2s_constprop_0_2"; layout_range "plt_memset"];;

let BC_EXEC = WIREGUARD_BLAKE2S_CONSTPROP_0_2_GCC13_O2_EXEC;;

let BC_UPDATE_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,BC_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let BC_FINAL_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,BC_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_FINAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a list of 16 elements as the explicit list of them, and h[0].     *)
(* ------------------------------------------------------------------------- *)

let WG_LENGTH_16_EXPLICIT = prove
 (`!l:A list.
     LENGTH l = 16
     ==> l = [EL 0 l; EL 1 l; EL 2 l; EL 3 l; EL 4 l; EL 5 l; EL 6 l; EL 7 l;
              EL 8 l; EL 9 l; EL 10 l; EL 11 l; EL 12 l; EL 13 l; EL 14 l;
              EL 15 l]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIST_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(TOP_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[]);;

(* The state (at stackpointer + 352), its buffer, the key as the explicit   *)
(* list of its kl bytes, the padded key and the data hashed.                 *)

let bc_st = `word_add stackpointer (word 352):int64`;;

let bc_buf = `word_add stackpointer (word 400):int64`;;

let bc_key_tm kl =
  mk_list(map (fun i -> mk_comb(mk_comb(`EL:num->byte list->byte`,
                                        mk_small_numeral i),`kb:byte list`))
              (0--(kl - 1)),`:byte`);;

let bc_pk kl =
  mk_binop `APPEND:byte list->byte list->byte list` (bc_key_tm kl)
   (mk_comb(mk_comb(`REPLICATE:num->byte->byte list`,mk_small_numeral(64 - kl)),
            `word 0:byte`));;

let bc_d kl =
  mk_binop `APPEND:byte list->byte list->byte list` (bc_pk kl) `m:byte list`;;

(* The 64-bit words of the key from its bytes (an explicit list of kl        *)
(* bytes), in the initial state s0.                                          *)

let BC_KEY_WORDS_TAC kl (asl,w as gl) =
  let th = snd(find (fun (_,th) ->
    is_eq(concl th) &&
    (match lhand(concl th) with
       Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
            Comb(Const("bytes",_),p))),s) ->
         fst(dest_pair p) = `key:int64` && s = `s0:x86state`
     | _ -> false)) asl) in
  MAP_EVERY (fun j ->
    MP_TAC(MATCH_MP WG_READ_BYTES64_BYTELIST
            (CONJ th (EQT_ELIM(NUM_REDUCE_CONV
              (mk_binop `(<=):num->num->bool`
                 (mk_binop `(+):num->num->num` (mk_small_numeral(8*j)) `8`)
                 (mk_small_numeral kl)))))) THEN
    CONV_TAC(LAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV SUB_LIST_CONV)))) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC) (0--(kl / 8 - 1)) gl;;

(* The 64 bytes of the buffer in state s from its 64-bit words: the key, as  *)
(* an explicit list, then zeros.                                             *)

let BC_PAD_TAC kl s =
  let chunk j =
    let els =
      if j < kl / 8 then
        map (fun i -> mk_comb(mk_comb(`EL:num->byte list->byte`,
                                      mk_small_numeral(8 * j + i)),
                              `kb:byte list`)) (0--7)
      else replicate `word 0:byte` 8 in
    mk_list(els,`:byte`) in
  let th = ISPECL ([bc_buf] @ map chunk (0--7) @ [s])
                  WG_READ_BYTES_64_OF_CHUNKS in
  let target = mk_eq(lhand(rand(concl th)),
                     mk_comb(`num_of_bytelist`,bc_pk kl)) in
  SUBGOAL_THEN target ASSUME_TAC THENL
   [MP_TAC th THEN CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
    REWRITE_TAC[] THEN CONV_TAC(LAND_CONV WG_ADDR_CONV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      CONV_TAC(RAND_CONV(REWRITE_CONV[num_of_bytelist] THENC
                         WORD_REDUCE_CONV THENC NUM_REDUCE_CONV)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(RAND_CONV(ONCE_DEPTH_CONV WG_REPLICATE_CONV)) THEN
      REWRITE_TAC[APPEND]];
    ALL_TAC];;

(* The state of the keyed hash, from the 32-bit words of h, the halves of t  *)
(* and the other facts, in state s.                                          *)

let BC_STATE_TAC kl s =
  WG_JOIN_TAC (vsubst [s,`s:x86state`]
    `read (memory :> bytes64 (word_add stackpointer (word 384))) s =
     word_join (word 0:int32) (word 0:int32)`) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV WORD_JOIN_CONV ORELSEC
                           ALL_CONV)) THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`LENGTH:byte list->num`,bc_pk kl),`64`))
  ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE] THEN
    CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_comb(`blake2s_state_at`,
      [bc_st; mk_comb(mk_comb(`blake2s_h0`,mk_small_numeral kl),`16`);
       bc_pk kl; `16`; s]))
  ASSUME_TAC THENL
   [REWRITE_TAC[blake2s_state_at; blake2s_chain; blake2s_nblocks;
                blake2s_buflen] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[blake2s_compress_blocks; SUB_LIST_CLAUSES] THEN
    ASM_SIMP_TAC[SUB_LIST_REFL; LE_REFL] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[blake2s_h0; blake2s_iv] THEN
    CONV_TAC(TOP_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;

(* From the call of blake2s_update, simulated at step n, to the end.         *)

let BC_HASH_TAC kl n =
  let sv k = mk_var("s" ^ string_of_int k,`:x86state`) in
  let h0 = mk_comb(mk_comb(`blake2s_h0`,mk_small_numeral kl),`16`) in
  SUBGOAL_THEN `64 + val(inlen:int64) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  BC_UPDATE_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; h0; bc_pk kl;
    `m:byte list`; `16`; `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] n THEN
  BLAKE2S_STATE_EXPAND_TAC (sv n) THEN
  WG_STEPS_TAC BC_EXEC ((n+1)--(n+3)) THEN
  BLAKE2S_STATE_COLLECT_TAC
   (list_mk_comb(`blake2s_state_at`,
      [bc_st; h0; bc_d kl; `16`; sv(n+3)])) THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool`
     (mk_comb(`LENGTH:byte list->num`,bc_d kl)) `2 EXP 64`)
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  BC_FINAL_TAC
   [`read RDI s`; `read RSI s`; h0; bc_d kl;
    `16`; `mset:int64`; `ea1:int64`; `el1:num`; `ev1:num`;
    `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
   (n+4) THEN
  WG_STEPS_TAC BC_EXEC ((n+5)--(n+10)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [bc_key_tm kl; `16`; `m:byte list`] BLAKE2S_STREAM) THEN
  REWRITE_TAC[blake2s_input] THEN CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE] THEN
    CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REFL_TAC];;

(* The case of key length kl: the key as the explicit list of its bytes, the *)
(* initialization, the copy of the key, with (kl - 1) DIV 8 iterations of    *)
(* the loop, the padding with memset and the hash.                           *)

let BC_CASE_TAC kl =
  let kw = mk_comb(`word:num->int64`,mk_small_numeral kl) in
  let n0 = 32 + 6 * ((kl - 1) / 8) in
  SUBGOAL_THEN (mk_eq(`keylen:int64`,kw)) SUBST_ALL_TAC THENL
   [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV VAL_WORD_NUMERAL_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV VAL_WORD_NUMERAL_CONV)) THEN
  FIRST_ASSUM(SUBST1_TAC o
    MATCH_MP (if kl = 16 then WG_LENGTH_16_EXPLICIT
              else WG_LENGTH_32_EXPLICIT) o
    check (fun th -> concl th = mk_eq(`LENGTH(kb:byte list)`,
                                      mk_small_numeral kl))) THEN
  ENSURES_INIT_TAC "s0" THEN
  BC_KEY_WORDS_TAC kl THEN
  WG_STEPS_TAC BC_EXEC (1--12) THEN MEMSET_STEP_TAC BC_EXEC 13 THEN
  MEMSET_ZERO_WORDS64_TAC bc_st 120 [32; 40] `s13:x86state` THEN
  WG_STEPS_TAC BC_EXEC (14--(n0+4)) THEN WG_PLT_TAC BC_EXEC (n0+4) THEN
  WG_CALL_TAC "memset" BC_EXEC
   [`read RDI s`; `read RSI s`; `read RDX s`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] (n0+6) THEN
  MEMSET_ZERO_BYTES_TAC THEN
  MEMSET_ZERO_WORDS64_TAC
   (mk_comb(mk_comb(`word_add:int64->int64->int64`,`stackpointer:int64`),
            mk_comb(`word:num->int64`,mk_small_numeral(400 + kl))))
   (64 - kl) (map (fun j -> 8 * j) (0--((64 - kl) / 8 - 1)))
   (mk_var("s" ^ string_of_int(n0+6),`:x86state`)) THEN
  WG_STEPS_TAC BC_EXEC ((n0+7)--(n0+11)) THEN
  BC_PAD_TAC kl (mk_var("s" ^ string_of_int(n0+11),`:x86state`)) THEN
  BC_STATE_TAC kl (mk_var("s" ^ string_of_int(n0+11),`:x86state`)) THEN
  BC_HASH_TAC kl (n0+12);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_BLAKE2S_CONSTPROP_0_2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_BLAKE2S_CONSTPROP_0_2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `inp:int64`; `key:int64`; `inlen:int64`; `keylen:int64`;
    `kb:byte list`; `m:byte list`; `mset:int64`; `ea1:int64`; `el1:num`;
    `ev1:num`; `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 504 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> ASSUME_TAC th THEN
               LABEL_TAC "memset" (REWRITE_RULE[memset_contract] th))
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`)] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
    concl th = `val(keylen:int64) = 16 \/ val keylen = 32`)) THENL
   [BC_CASE_TAC 16; BC_CASE_TAC 32]);;
