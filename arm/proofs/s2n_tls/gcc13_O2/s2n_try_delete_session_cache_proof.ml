(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_try_delete_session_cache_spec.ml: the path    *)
(* of a connection and a configuration that are not NULL, whose session      *)
(* cache flag is clear. The function saves its frame, calls                  *)
(* s2n_allowed_to_cache_connection (whose theorem gives the result 0 under   *)
(* the flag), takes the branch for a result that is not positive and         *)
(* restores its frame. The statement has a stack window of n bytes. It is    *)
(* first reduced to the window of 112 bytes that the code uses (the          *)
(* regions of the statement are apart from the window of n bytes, so they    *)
(* are apart from the window of 112 bytes, which it contains, and the frame  *)
(* of the window of 112 bytes is subsumed by that of n bytes), and the path  *)
(* is then simulated.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_try_delete_session_cache_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TRY_DELETE_SESSION_CACHE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_try_delete_session_cache"];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__client_cert_auth_type_overridden";
   "s2n_connection__client_cert_auth_type"; "s2n_connection__mode";
   "s2n_config__client_cert_auth_type_overridden";
   "s2n_config__client_cert_auth_type"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas about the stack window: a region apart from a region of n bytes    *)
(* has n < 2^64, a region of 112 bytes at the stack pointer less 112 lies    *)
(* in the window of n >= 112 bytes, a region apart from a region is apart    *)
(* from the regions it contains (for a list of regions), and the frame of    *)
(* the window of 112 bytes is subsumed by that of the window of n bytes.     *)
(* ------------------------------------------------------------------------- *)

let S2N_TDSC_SIZE = prove
 (`!(a:int64) n (b:int64) m. nonoverlapping (a,n) (b,m) /\ 0 < m
     ==> n < 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `nonoverlapping (a:int64,n) (b,m)`) (concl th))) THEN
  REWRITE_TAC[NONOVERLAPPING_QFREE] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

let S2N_TDSC_WINDOW = prove
 (`!(sp:int64) n. 112 <= n /\ n < 2 EXP 64
      ==> contained (word_sub sp (word 112),112) (word_sub sp (word n),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word 112)) (word_sub sp (word n)):int64 =
    word(n - 112)`
   SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB; ARITH_RULE `112 <= n ==> 112 <= n`] THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD] THEN
  SUBGOAL_THEN `(n - 112) MOD 2 EXP dimindex(:64) = n - 112` SUBST1_TAC THENL
   [REWRITE_TAC[DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_TDSC_CONTAINED_NONOV = prove
 (`!(a:int64) m b n c k.
     contained (a,m) (b,n) /\ nonoverlapping (b,n) (c,k)
     ==> nonoverlapping (a,m) (c,k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `n:num`; `c:int64`; `k:num`] THEN
  ASM_REWRITE_TAC[CONTAINED_REFL]);;

let S2N_TDSC_CONTAINED_NONOV2 = prove
 (`!(x:int64#num) z y. contained x z /\ nonoverlapping z y
                       ==> nonoverlapping x y`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[S2N_TDSC_CONTAINED_NONOV]);;

let S2N_TDSC_ALL_CONTAINED = prove
 (`!(x:int64#num) z (l:(int64#num)list).
     contained x z /\ ALL (nonoverlapping z) l
     ==> ALL (nonoverlapping x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_TDSC_CONTAINED_NONOV2 THEN
    EXISTS_TAC `z:int64#num` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_TDSC_FRAME = prove
 (`!(sp:int64) n.
     contained (word_sub sp (word 112),112) (word_sub sp (word n),n)
     ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          MAYCHANGE [memory :> bytes(word_sub sp (word 112),112)]) subsumed
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          MAYCHANGE [memory :> bytes(word_sub sp (word n),n)])`,
  REPEAT STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN
         CONJ_TAC THENL [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC]) THEN
  REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[contained]) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of the window of n bytes to the window of 112 bytes: the    *)
(* hypotheses are split, the facts of the window of n bytes give those of    *)
(* the window of 112 bytes, and the frame of the goal is replaced by the     *)
(* smaller one.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_TDSC_WINDOW_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [aligned; size; spal; contract; nle; cnn; fnn; nbit; all1; all2] ->
        let nov1 = CONJUNCT1 (REWRITE_RULE[ALL] all1) in
        let nlt = MATCH_MP S2N_TDSC_SIZE
          (CONJ nov1 (EQT_ELIM(NUM_REDUCE_CONV `0 < 846976`))) in
        let c112 = SPEC `stackpointer:int64`
          (MATCH_MP S2N_TDSC_WINDOW (CONJ nle nlt)) in
        let all1' = MATCH_MP S2N_TDSC_ALL_CONTAINED (CONJ c112 all1) in
        MAP_EVERY ASSUME_TAC
          ([aligned; size; spal; contract; cnn; fnn; nbit] @
           CONJUNCTS(REWRITE_RULE[ALL] all1') @
           CONJUNCTS(REWRITE_RULE[ALL] all2)) THEN
        MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
        EXISTS_TAC
         `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          MAYCHANGE [memory :> bytes(word_sub stackpointer (word 112),112)]`
        THEN
        CONJ_TAC THENL [ACCEPT_TAC(MATCH_MP S2N_TDSC_FRAME c112); ALL_TAC]
    | _ -> failwith "S2N_TDSC_WINDOW_TAC: unexpected hypotheses");;

(* ------------------------------------------------------------------------- *)
(* The proof: the window, the registers that the code saves (x29, x19), the  *)
(* ghosts of the fields that the callee reads, the steps up to the NULL test *)
(* of conn, the call (the facts about the configuration are normalised: the  *)
(* flag is at offset 0) and the steps to the return.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_TRY_DELETE_SESSION_CACHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TRY_DELETE_SESSION_CACHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_TRY_DELETE_SESSION_CACHE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let ac = sim
   S2N_ALLOWED_TO_CACHE_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_allowed_to_cache_connection",
    (fun k -> ac [`conn:int64`; `cfg:int64`; `cov:byte`; `ctype:int32`;
                  `mode:int32`; `fov:byte`; `ftype:int32`; `fflags:byte`;
                  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)]) in
  S2N_TDSC_WINDOW_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  GHOST_INTRO_TAC `cov:byte`
   `read (memory :> bytes8 (word_add conn
      (word s2n_connection__client_cert_auth_type_overridden)))` THEN
  GHOST_INTRO_TAC `ctype:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__client_cert_auth_type)))` THEN
  GHOST_INTRO_TAC `mode:int32`
   `read (memory :> bytes32 (word_add conn (word s2n_connection__mode)))` THEN
  GHOST_INTRO_TAC `fov:byte`
   `read (memory :> bytes8 (word_add cfg
      (word s2n_config__client_cert_auth_type_overridden)))` THEN
  GHOST_INTRO_TAC `ftype:int32`
   `read (memory :> bytes32 (word_add cfg
      (word s2n_config__client_cert_auth_type)))` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  run THEN S2N_PC_TAC[VAL_EQ_0; WORD_ZX_ZX_32_64] THEN run THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;
