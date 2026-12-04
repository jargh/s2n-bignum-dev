(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_CN_SET_CONFIG_FRESH_STMT of s2n_connection_new_spec.ml:      *)
(* s2n_connection_set_config(conn, config) for a fresh connection.           *)
(*                                                                           *)
(* The configuration is not described by the statement, so the fields that   *)
(* the code reads are given ghost values at the start (S2N_CSC_GHOST_TAC).   *)
(* The code has many paths that merge, and the proof is split at the labels  *)
(* where they do, into tail lemmas, each from a label to the return and for  *)
(* the same frame, proved in turn from the last one to the first (as         *)
(* subgoals, their statements built by S2N_CSC_TAIL from lists of facts):    *)
(*                                                                           *)
(*  - tailE at 5d290: the validator of the connection is wiped (it is empty  *)
(*    in a fresh connection) and replaced by the copy of the one that is on  *)
(*    the stack at sp + 136, which is wiped (it is then empty), the          *)
(*    configuration is stored, and the function returns 0;                   *)
(*  - tailC at 5d258: the flags of the connection are set from the          *)
(*    configuration (the offload field, the bits copied or set for client    *)
(*    authentication) and tailE follows;                                     *)
(*  - tailB at 5d244: the certificates check of the configuration (the       *)
(*    error report if the default certificate is missing), the QUIC mode     *)
(*    (s2n_connection_enable_quic, proved here for flags with bit 21 clear   *)
(*    in S2N_CSC_QUIC from the spec of s2n_connection_validate_tls13_        *)
(*    support) and tailC follow;                                             *)
(*  - tailA at 5d208: the validator of the stack at sp + 80 is copied to sp  *)
(*    + 136, the maximum fragment length is set (the code of s2n_connection_ *)
(*    set_max_fragment_length is simulated in line, for a fresh connection:  *)
(*    no negotiated code and no output buffer) and the PSK mode is set with  *)
(*    s2n_connection_set_psk_mode, then tailB follows; the errors (a PSK     *)
(*    mode that is not 0 or 1) wipe the copy and return -1;                  *)
(*  - tailZ at 5d1b0: the validator on the stack is zeroed and set up by     *)
(*    s2n_x509_validator_init_no_x509_validation, or by s2n_x509_validator_  *)
(*    init and the verify-host callback and maximum chain depth of the       *)
(*    configuration, with the wipe of the validator on the errors, then      *)
(*    tailA follows;                                                         *)
(*  - the main proof: the NULL checks, the number of default certificates    *)
(*    of the configuration (the code of s2n_config_get_num_default_certs is  *)
(*    simulated in line) and the error for several default certificates of   *)
(*    a client, then tailZ.                                                  *)
(*                                                                           *)
(* The corner cases that the statement allows are covered: a configuration   *)
(* whose trust store address config + 320 is 0 (then the init function       *)
(* reports an error) and a stack frame whose validator is at the address 0   *)
(* (then the functions that test their validator argument for NULL fail).    *)
(* Besides the contracts that the spec of the function has, the proof uses   *)
(* the specs of its callees s2n_x509_validator_init, s2n_x509_validator_     *)
(* init_no_x509_validation, s2n_x509_validator_set_max_chain_depth,          *)
(* s2n_x509_validator_wipe (the _EMPTY and _NO_CRL statements),              *)
(* s2n_connection_set_psk_mode, s2n_connection_validate_tls13_support and    *)
(* s2n_calculate_stacktrace.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_init_no_x509_validation_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_set_max_chain_depth_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_psk_mode_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_validate_tls13_support_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(* ------------------------------------------------------------------------- *)
(* The code: the function, the PLT stub of __tls_get_addr, and the leaf      *)
(* callees that are simulated in line (s2n_config_get_num_default_certs and  *)
(* s2n_connection_set_max_fragment_length for a fresh connection).           *)
(* ------------------------------------------------------------------------- *)

let S2N_CSC_EXEC_FN =
  let th = S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_set_config"; "plt_tls_get_addr";
    "s2n_config_get_num_default_certs";
    "s2n_connection_set_max_fragment_length"] in
  fun () -> th;;

(* ------------------------------------------------------------------------- *)
(* A non-NULL region that is apart from the address 0.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CSC_NONNULL = prove
 (`!a:int64 n. nonoverlapping (a,n) (word 0,1) /\ ~(n = 0) ==> ~(a = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ASM_CASES_TAC `a:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `0`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Zero bytes (as in s2n_connection_new_proof.ml).                           *)
(* ------------------------------------------------------------------------- *)

let S2N_CSC_ZERO_SUB = prove
 (`!(a:int64) n k m s.
     read (memory :> bytes(a,n)) s = 0 /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`; `k:num`; `read memory s`]
                READ_BYTES_DIV) THEN
  ASM_REWRITE_TAC[DIV_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`word_add a (word k):int64`; `n - k:num`; `m:num`;
                 `read memory s`] READ_BYTES_MOD) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[MOD_0] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` SUBST1_TAC THENL
   [ASM_ARITH_TAC; MESON_TAC[]]);;

let S2N_CSC_ZERO_WORDS = prove
 (`(!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 8 <= n
      ==> read (memory :> bytes64(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 4 <= n
      ==> read (memory :> bytes32(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 2 <= n
      ==> read (memory :> bytes16(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 1 <= n
      ==> read (memory :> bytes8(word_add a (word k))) s = word 0)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_CSC_ZERO_SUB) THEN
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; READ_COMPONENT_COMPOSE;
              asword; through; read] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* The fact that the sz bytes (8, 4, 2 or 1) at offset k of the zero region  *)
(* (reg,n) of the current state are zero, with the address normalized        *)

let S2N_CSC_ZW_TAC reg n k sz =
  W(fun (asl,w) ->
    let s = rand w in
    let th = el (match sz with 8 -> 0 | 4 -> 1 | 2 -> 2 | _ -> 3)
                (CONJUNCTS S2N_CSC_ZERO_WORDS) in
    let inst = SPECL [reg; mk_small_numeral n; mk_small_numeral k; s] th in
    MP_TAC inst THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
      DISCH_THEN(fun th ->
        ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_ADDR_CONV) th))]);;

let S2N_CSC_BYTES_ZERO = prove
 (`(!(a:int64) s.
      read (memory :> bytes128 a) s = word 0 <=>
      read (memory :> bytes(a,16)) s = 0) /\
   (!(a:int64) s.
      read (memory :> bytes64 a) s = word 0 <=>
      read (memory :> bytes(a,8)) s = 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[bytes128; bytes64; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_128; DIMINDEX_64] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT; ARITH_RULE `2 EXP 128 = 2 EXP (8 * 16)`;
           ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`] THEN
  REWRITE_TAC[ARITH]);;

(* The 56 bytes of a struct zeroed by three 128-bit stores and a 64-bit one  *)

let S2N_CSC_ZERO56 = prove
 (`!(a:int64) s.
     read (memory :> bytes128 a) s = word 0 /\
     read (memory :> bytes128 (word_add a (word 16))) s = word 0 /\
     read (memory :> bytes128 (word_add a (word 32))) s = word 0 /\
     read (memory :> bytes64 (word_add a (word 48))) s = word 0
     ==> read (memory :> bytes(a,56)) s = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CSC_BYTES_ZERO] THEN STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `56 = 16 + 40`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `40 = 16 + 24`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `24 = 16 + 8`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_enable_quic for a connection whose flags have bit 21       *)
(* clear (as those of a fresh connection): with s2n_connection_validate_     *)
(* tls13_support, whose result is 0 for a non-NULL connection, it sets bit   *)
(* 2 of the flags. It uses 32 bytes of stack for its frame and the 48 bytes  *)
(* of its callee.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CSC_QUIC_STMT =
 `!conn w pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (conn,4))
         [word pc,libs2n_size; word_sub stackpointer (word 80),80]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_enable_quic) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32 conn) s = w /\ ~bit 21 w /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32 conn) s = word_or w (word 4))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(conn,4);
                      memory :> bytes(word_sub stackpointer (word 80),80)])`;;

let S2N_CSC_QUIC_EXEC_FN =
  let th = S2N_TLS_GCC13_O2_EXEC ["s2n_connection_enable_quic"] in
  fun () -> th;;

let S2N_CSC_QUIC = prove(S2N_CSC_QUIC_STMT,
  let ex = S2N_CSC_QUIC_EXEC_FN () in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_connection_validate_tls13_support",
    (fun k ->
       S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
       S2N_CONNECTION_VALIDATE_TLS13_SUPPORT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
        [`read X0 s`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
         `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)]) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `w:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  run THEN S2N_PC_TAC[BIT_WORD_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  run THEN S2N_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_RULE; CONV_TAC WORD_BLAST]);;


(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word(sk + 208)),(sk + 208) + 192) contains *)
(* the frame of the function and the stacks of its callees                   *)
(* (ALLOC_CONTAINED_TAC).                                                    *)
(* ------------------------------------------------------------------------- *)

(* the stack windows of the callees as offsets from the base of the stack    *)
(* region word_sub stackpointer (word(sk + 208)): word_sub sp (word k) and   *)
(* word_sub sp (word(sk + c)) become word_add base (word j), the form that   *)
(* ALLOC_CONTAINED_TAC accepts                                               *)

let sc_stack_conv =
  let base = `word_sub stackpointer (word(sk + 208)):int64` in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k))
        when sp = `stackpointer:int64` ->
        let j =
          if is_numeral k && dest_numeral k <=/ num 208 then
            mk_comb(`(+) sk`, mk_numeral(num 208 -/ dest_numeral k))
          else
            (match k with
               Comb(Comb(Const("+",_),v),c)
                 when v = `sk:num` && is_numeral c &&
                      dest_numeral c </ num 208 ->
                 mk_numeral(num 208 -/ dest_numeral c)
             | _ -> failwith "sc_stack_conv") in
        let tm' = mk_binop `word_add:int64->int64->int64` base
                    (mk_comb(`word:num->int64`,j)) in
        prove(mk_eq(tm,tm'),
              REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE)
    | _ -> failwith "sc_stack_conv";;

let S2N_CSC_SUBSUMED_TAC =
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
      | _ ->
          (TRY(CONV_TAC(LAND_CONV(DEPTH_CONV sc_stack_conv))) THEN
           ALLOC_SUBSUMED_LEAF_TAC) g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CSC_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  W(fun (asl,w) ->
    let s = rand(rator w) and s' = rand w in
    FIRST_ASSUM
     (MATCH_MP_TAC o MATCH_MP pth o check (is_frame_between s s'))) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_CSC_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The set-up: the variables and hypotheses, the stack region split into the *)
(* frame of the function and the window of its callees, the registers to be  *)
(* preserved; and the ghost values of the fields of the configuration        *)
(* (which the statement leaves unconstrained) that the code reads.           *)
(* ------------------------------------------------------------------------- *)

let S2N_CSC_PRE_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `config:int64`; `mode:int32`; `v1:int32`; `v2:int16`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 192 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `xnf:int64`; `snf:int64`; `xcf:int64`; `xpf:int64`;
    `x9f:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `xv:num->int64->x509_obj option`; `xo:num->K`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 400 = (sk + 208) + 192`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; WORD_ADD_0;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  STRIP_TAC THEN ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `4280`] S2N_CSC_NONNULL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  ENSURES_PRESERVED_TAC "x25_init" `X25`;;

let S2N_CSC_GHOST_TAC =
  GHOST_INTRO_TAC `cfl:int32` `read (memory :> bytes32 config)` THEN
  GHOST_INTRO_TAC `cfq:int64` `read (memory :> bytes64 config)` THEN
  GHOST_INTRO_TAC `d1:int128`
    `read (memory :> bytes128 (word_add config (word 24)))` THEN
  GHOST_INTRO_TAC `d2:int128`
    `read (memory :> bytes128 (word_add config (word 40)))` THEN
  GHOST_INTRO_TAC `xs:int64`
    `read (memory :> bytes64 (word_add config (word 320)))` THEN
  GHOST_INTRO_TAC `vfn:int64`
    `read (memory :> bytes64 (word_add config (word 240)))` THEN
  GHOST_INTRO_TAC `vctx:int64`
    `read (memory :> bytes64 (word_add config (word 248)))` THEN
  GHOST_INTRO_TAC `mfl:int16`
    `read (memory :> bytes16 (word_add config (word 314)))` THEN
  GHOST_INTRO_TAC `mflb:byte`
    `read (memory :> bytes8 (word_add config (word 316)))` THEN
  GHOST_INTRO_TAC `dep:int16`
    `read (memory :> bytes16 (word_add config (word 336)))` THEN
  GHOST_INTRO_TAC `pskm:int32`
    `read (memory :> bytes32 (word_add config (word 452)))` THEN
  GHOST_INTRO_TAC `p368:int64`
    `read (memory :> bytes64 (word_add config (word 368)))` THEN
  GHOST_INTRO_TAC `q500:int32`
    `read (memory :> bytes32 (word_add config (word 500)))`;;

(* ------------------------------------------------------------------------- *)
(* S2N_RUN_TAC of common.ml with a list of stop addresses (offsets of        *)
(* instructions in the image where it returns without stepping), and a       *)
(* branch on the condition of a conditional PC.                              *)
(* ------------------------------------------------------------------------- *)

(* After the return of a callee that is simulated in line, the stack        *)
(* pointer has the form word_add (word_sub sp (word a)) (word b): put it in *)
(* the form word_add sp (word(b - a)), or word_sub sp (word(a - b)), that   *)
(* the addresses of the stack slots have (S2N_CSC_RUN_TAC applies this).    *)

let sc_sp_norm tm =
  match tm with
    Comb(Comb(Const("word_add",_),
              Comb(Comb(Const("word_sub",_),x),Comb(Const("word",_),a))),
         Comb(Const("word",_),b))
      when is_numeral a && is_numeral b ->
        let an = dest_numeral a and bn = dest_numeral b in
        let tm' =
          if bn =/ an then x
          else if bn >/ an then
            mk_binop `word_add:int64->int64->int64` x
              (mk_comb(`word:num->int64`,mk_numeral(bn -/ an)))
          else
            mk_binop `word_sub:int64->int64->int64` x
              (mk_comb(`word:num->int64`,mk_numeral(an -/ bn))) in
        prove(mk_eq(tm,tm'),CONV_TAC WORD_RULE)
  | _ -> failwith "sc_sp_norm";;

let S2N_CSC_SP_NORM_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let l = mk_comb(`read SP:armstate->int64`,s) in
    match (try Some(snd(find (fun (_,th) -> is_eq(concl th) &&
                              lhand(concl th) = l) asl))
           with Failure _ -> None) with
      Some th when can (find_term (fun t -> can sc_sp_norm t))
                       (rand(concl th)) ->
        FIRST_X_ASSUM(fun th' ->
          if concl th' = concl th
          then ASSUME_TAC(CONV_RULE(RAND_CONV(DEPTH_CONV sc_sp_norm)) th')
          else NO_TAC)
    | _ -> ALL_TAC);;

let S2N_CSC_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_CSC_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_CSC_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_CSC_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         if mem n stops then ALL_TAC gl else
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_CSC_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_CSC_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN S2N_CSC_SP_NORM_TAC THEN run)
         gl in
    run;;

(* Split on the condition of the conditional PC of the current state, and   *)
(* resolve the PC in both cases (the case facts are dropped).                *)

let S2N_CSC_BR_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let pct = mk_comb(`read PC:armstate->int64`, s) in
    let pcth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
    let c = match rand(concl pcth) with
        Comb(Comb(Comb(Const("COND",_),c),_),_) -> c
      | _ -> failwith "S2N_CSC_BR_TAC: no conditional PC" in
    ASM_CASES_TAC c THEN S2N_PC_TAC [] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = c || concl th = mk_neg c then ALL_TAC else NO_TAC));;

(* Abbreviate the value of the component c in the current state as nm        *)

let S2N_CSC_ABBREV_TAC (nm:string) (c:term) =
  W(fun (asl,w) ->
    let s = rand w in
    let l = mk_comb(c,s) in
    let t = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                              lhand(concl th) = l) asl))) in
    ABBREV_TAC(mk_eq(mk_var(nm,type_of t),t)));;

(* ------------------------------------------------------------------------- *)
(* The high half of a 128-bit read as the 64-bit read at offset 8, for the   *)
(* chunks of the struct s2n_x509_validator that the code copies.             *)
(* ------------------------------------------------------------------------- *)

let S2N_CSC_HI64 = prove
 (`!(a:int64) s.
     read (memory :> bytes64 (word_add a (word 8))) s =
     word_subword (read (memory :> bytes128 a) s) (64,64)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes128; bytes64; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[word_subword; VAL_WORD; DIMINDEX_128; DIMINDEX_64] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT;
           ARITH_RULE `2 EXP 128 = 2 EXP (8 * 16)`] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the three 64-bit fields (the store context, the chain, the CRL list) of   *)
(* a validator whose 56 bytes are held in the four chunks of the code        *)

let S2N_CSC_Z128_TAC =
  let pth = SPEC_ALL(CONJUNCT1 S2N_CSC_BYTES_ZERO) in
  W(fun (asl,w) ->
    let s = rand w in
    let ths = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_eq c && rand c = `word 0:int128` && free_in s c &&
         (match lhand c with
            Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
                 Comb(Const("bytes128",_),_))),_) -> true
          | _ -> false)
      then CONV_RULE(REWR_CONV pth) th
      else failwith "no") asl in
    MAP_EVERY ASSUME_TAC ths);;

(* the zero struct of 56 bytes at sp + 136 (three 128-bit zero chunks and a  *)
(* zero 64-bit one) as the zero fields that s2n_x509_validator_wipe reads    *)

let S2N_CSC_TEMP_ZERO_TAC =
  S2N_CSC_Z128_TAC THEN
  S2N_CSC_ZW_TAC `word_add stackpointer (word 136):int64` 16 8 8 THEN
  S2N_CSC_ZW_TAC `word_add stackpointer (word 152):int64` 16 8 8 THEN
  S2N_CSC_ZW_TAC `word_add stackpointer (word 168):int64` 16 8 8;;

(* Normalize the addresses word_add (word_add x (word a)) (word b)           *)

let sc_addr_conv tm =
  match tm with
    Comb(Comb(Const("word_add",_),
              Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),a))),
         Comb(Const("word",_),b))
      when is_numeral a && is_numeral b -> S2N_ADDR_CONV tm
  | _ -> failwith "sc_addr_conv";;

let sc_norm_addr th = CONV_RULE(DEPTH_CONV sc_addr_conv) th;;

(* ------------------------------------------------------------------------- *)
(* The tail lemmas: for a label L of the code that several paths reach, a    *)
(* lemma !ghosts. ensures arm (M L ghosts) Q C, with Q and C the             *)
(* postcondition and the frame of the whole function (with the preserved     *)
(* registers), and M the description of the state at L (the stack slots of   *)
(* the saved registers, the connection, the configuration, ...). The proof   *)
(* of a path that reaches L ends by using the lemma as a subroutine.         *)
(* ------------------------------------------------------------------------- *)

let sc_frame_slots =
  ["stackpointer","x29_init"; "word_add stackpointer (word 8)","returnaddress";
   "word_add stackpointer (word 16)","x19_init";
   "word_add stackpointer (word 24)","x20_init";
   "word_add stackpointer (word 32)","x21_init";
   "word_add stackpointer (word 40)","x22_init";
   "word_add stackpointer (word 48)","x23_init";
   "word_add stackpointer (word 56)","x24_init";
   "word_add stackpointer (word 64)","x25_init"];;

let sc_slots_facts =
  map (fun (a,v) -> Printf.sprintf "read (memory :> bytes64 (%s)) s = %s" a v)
      sc_frame_slots;;

let sc_common_facts label =
  ["aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc";
   Printf.sprintf "read PC s = word(pc + %d)" label;
   "read SP s = stackpointer"; "read X29 s = stackpointer";
   "read X19 s = config"; "read X25 s = conn"] @ sc_slots_facts;;

let sc_x509_pure =
  ["(ctx = word 0 \\/ xv m1 ctx = SOME X509_store_ctx)";
   "(ch = word 0 \\/ (?n. xv m1 ch = SOME(X509_cert_stack n)))";
   "x509_frame (xv:num->int64->x509_obj option) (xo:num->K) m [ctx; ch] m1"];;

(* the chunks c0 c1 c2 c3 of a validator at address a, and its three fields *)

let sc_validator_chunks a =
  [Printf.sprintf "read (memory :> bytes128 (%s)) s = c0" a;
   Printf.sprintf
    "read (memory :> bytes128 (word_add (%s) (word 16))) s = c1" a;
   Printf.sprintf
    "read (memory :> bytes128 (word_add (%s) (word 32))) s = c2" a;
   Printf.sprintf
    "read (memory :> bytes64 (word_add (%s) (word 48))) s = c3" a;
   "word_subword c0 (64,64) = ctx"; "word_subword c1 (64,64) = ch";
   "word_subword c2 (64,64) = word 0:int64"];;

let sc_conj fs = String.concat " /\\ " fs;;

(* The postconditions of the tails: Qs for those that never fail, and Qd    *)
(* for those that may (the result -1, nothing else said). Both have the      *)
(* preserved registers, and the facts about the validator and AWS-LC's       *)
(* region with the ghosts ctx, ch, m1 of the tail.                           *)

let sc_post_preserved =
  ["read SP s = word_add stackpointer (word 192)";
   "read X30 s = returnaddress"; "read X29 s = x29_init";
   "read X19 s = x19_init"; "read X20 s = x20_init"; "read X21 s = x21_init";
   "read X22 s = x22_init"; "read X23 s = x23_init"; "read X24 s = x24_init";
   "read X25 s = x25_init"];;

let sc_post_success =
  ["read X0 s = word 0";
   "read (memory :> bytes64 (word_add conn (word 8))) s = config";
   "(?fl'. read (memory :> bytes32 conn) s = fl' /\\ " ^
   "~bit 0 fl' /\\ ~bit 7 fl' /\\ ~bit 8 fl')";
   "read (memory :> bytes64 (word_add conn (word 3600))) s = ctx";
   "read (memory :> bytes64 (word_add conn (word 3616))) s = ch";
   "read (memory :> bytes64 (word_add conn (word 3632))) s = word 0";
   "read (memory :> bytes(ka,kl)) s = m1"];;

let sc_qs =
  "\\s. read PC s = returnaddress /\\ " ^
  String.concat " /\\ " (sc_post_success @ sc_post_preserved);;

let sc_qd =
  "\\s. read PC s = returnaddress /\\ " ^
  "(read X0 s = word 0xffffffff \\/ " ^
  String.concat " /\\ " sc_post_success ^ ") /\\ " ^
  String.concat " /\\ " sc_post_preserved;;

let sc_tail_stmt ghost_names facts post (asl,w) =
  let pre = parse_term ("\\s. " ^ sc_conj facts) in
  let pre = try rand(concl(DEPTH_CONV sc_addr_conv pre))
            with Failure _ -> pre in
  let post = parse_term post in
  let fvs = frees pre @ frees post in
  let ghosts = map (fun n -> find (fun v -> fst(dest_var v) = n) fvs)
                   ghost_names in
  let c = rand w in
  list_mk_forall(ghosts, list_mk_icomb "ensures" [`arm`; pre; post; c]);;

(* Prove the lemma with tac, then continue with it as the assumption name    *)

let S2N_CSC_TAIL name ghost_names facts post tac =
  W(fun g ->
    SUBGOAL_THEN (sc_tail_stmt ghost_names facts post g) (LABEL_TAC name)
    THENL [tac; ALL_TAC]);;

(* T_E: from 5d290 (the validator is wiped and replaced by the copy of the   *)
(* one at sp + 136, the configuration is stored), flags fl                   *)

let sc_tail_E_names =
  ["fl";"x22v";"x23v";"x24v";"c0";"c1";"c2";"c3";"ctx";"ch";"m1"];;

let sc_tail_E_facts =
  sc_common_facts 0x5d290 @
  ["read X20 s = word_add stackpointer (word 136)";
   "read X22 s = x22v"; "read X23 s = x23v"; "read X24 s = x24v";
   "read (memory :> bytes32 conn) s = fl";
   "read (memory :> bytes64 (word_add conn (word 3600))) s = word 0";
   "read (memory :> bytes64 (word_add conn (word 3616))) s = word 0";
   "read (memory :> bytes64 (word_add conn (word 3632))) s = word 0";
   "read (memory :> bytes(ka,kl)) s = m1";
   "~bit 0 fl"; "~bit 7 fl"; "~bit 8 fl"] @
  sc_validator_chunks "word_add stackpointer (word 136)" @ sc_x509_pure;;

(* ------------------------------------------------------------------------- *)
(* The callees: handlers of S2N_CSC_RUN_TAC for the calls of functions in    *)
(* the image, with the theorems of their spec files.                         *)
(* ------------------------------------------------------------------------- *)

let sc_lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;

let sc_cs_tac = S2N_CALCULATE_STACKTRACE_TAC (S2N_CSC_EXEC_FN ());;

let sc_wipe_empty k =
  S2N_SUBROUTINE_SIM_TAC (sc_lth, S2N_CSC_EXEC_FN (),
    S2N_X509_VALIDATOR_WIPE_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `pc:num`; `read X30 s`; `read SP s`] k;;

let sc_subs_E =
  [layout "s2n_calculate_stacktrace",
   (fun k -> sc_cs_tac [`pc:num`; `read X30 s`] k);
   layout "s2n_x509_validator_wipe", sc_wipe_empty];;

(* ------------------------------------------------------------------------- *)
(* The proof of T_E (the tail from 5d290): the wipe of the validator of the  *)
(* connection (empty as in a fresh connection), the copy of the validator    *)
(* of the stack, the wipe of the copy (then empty), and the epilogue.        *)
(* ------------------------------------------------------------------------- *)

let S2N_CSC_HI64_TAC a =
  W(fun (asl,w) ->
    let sf = rand(rand w) in
    MP_TAC(CONV_RULE(DEPTH_CONV sc_addr_conv)
             (ISPECL [a; sf] S2N_CSC_HI64)) THEN
    DISCH_THEN(fun th -> ASSUME_TAC th));;

let sc_tail_E_tac =
  let ex = S2N_CSC_EXEC_FN () in
  let run_to = S2N_CSC_RUN_TAC (ex, sc_subs_E, [0x5d2d8])
  and run_all = S2N_CSC_RUN_TAC (ex, sc_subs_E, []) in
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  run_to THEN S2N_CSC_BR_TAC THEN run_to THEN S2N_CSC_TEMP_ZERO_TAC THEN
  run_all THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  S2N_CSC_HI64_TAC `word_add conn (word 3592):int64` THEN
  S2N_CSC_HI64_TAC `word_add conn (word 3608):int64` THEN
  S2N_CSC_HI64_TAC `word_add conn (word 3624):int64` THEN
  (CONJ_TAC THENL [ASM_REWRITE_TAC[UNWIND_THM1]; S2N_CSC_FRAME_TAC]);;

(* ------------------------------------------------------------------------- *)
(* T_C: from 5d258 (the flags of the connection, the check of the offload    *)
(* field of the configuration, the bit of the flags of the configuration     *)
(* that is copied, and the client authentication bit, then the label 5d290   *)
(* of T_E).                                                                  *)
(* ------------------------------------------------------------------------- *)

let sc_conn_val_zero =
  ["read (memory :> bytes64 (word_add conn (word 3600))) s = word 0";
   "read (memory :> bytes64 (word_add conn (word 3616))) s = word 0";
   "read (memory :> bytes64 (word_add conn (word 3632))) s = word 0"];;

let sc_tail_C_names = sc_tail_E_names;;

let sc_tail_C_facts =
  sc_common_facts 0x5d258 @
  ["read X1 s = word_zx (cfl:int32):int64";
   "read X20 s = word_add stackpointer (word 136)";
   "read X22 s = x22v"; "read X23 s = x23v"; "read X24 s = x24v";
   "read (memory :> bytes32 conn) s = fl";
   "read (memory :> bytes32 (word_add conn (word 92))) s = mode";
   "read (memory :> bytes32 config) s = cfl";
   "read (memory :> bytes64 config) s = cfq";
   "read (memory :> bytes32 (word_add config (word 500))) s = q500";
   "read (memory :> bytes(ka,kl)) s = m1";
   "~bit 0 fl"; "~bit 7 fl"; "~bit 8 fl"] @
  sc_conn_val_zero @
  sc_validator_chunks "word_add stackpointer (word 136)" @ sc_x509_pure;;

(* the call of T_E (as a subroutine) at its label                            *)

let sc_E_ilist =
  [`read (memory :> bytes32 conn) s`; `read X22 s`; `read X23 s`;
   `read X24 s`;
   `read (memory :> bytes128 (word_add stackpointer (word 136))) s`;
   `read (memory :> bytes128 (word_add stackpointer (word 152))) s`;
   `read (memory :> bytes128 (word_add stackpointer (word 168))) s`;
   `read (memory :> bytes64 (word_add stackpointer (word 184))) s`;
   `ctx:int64`; `ch:int64`; `m1:num`];;

let sc_call_E k = S2N_CALL_TAC "tailE" (S2N_CSC_EXEC_FN ()) sc_E_ilist k;;

let sc_subs_C = [layout "s2n_connection_set_config" + 0x140, sc_call_E];;

(* The offset n of the PC of the current state if it is word(pc + n)         *)

let sc_current_pc_offset (asl,w) =
  let s = rand w in
  let pct = mk_comb(`read PC:armstate->int64`,s) in
  let v = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                            lhand(concl th) = pct) asl))) in
  match v with
    Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
      when is_numeral n -> Some(dest_small_numeral n)
  | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
         Comb(Const("word",_),n))
      when is_numeral n -> Some(dest_small_numeral n)
  | _ -> None;;

(* Run (with the tactic run, which stops at unresolved branches, at the      *)
(* addresses of stops and at the return), split at each unresolved branch,   *)
(* finish each path that reaches stop with fstop and each path that returns  *)
(* with fret.                                                                *)

let S2N_CSC_PC_VALUE (asl,w) =
  let s = rand w in
  let pct = mk_comb(`read PC:armstate->int64`,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = pct) asl)));;

let rec S2N_CSC_PATHS_TAC run stop fstop fret (asl,w as g) =
  (run THEN
   (fun (asl,w as g) ->
      match sc_current_pc_offset g with
        Some n when n = stop -> fstop g
      | Some n -> failwith ("S2N_CSC_PATHS_TAC: stopped at " ^ string_of_int n)
      | None ->
          (match S2N_CSC_PC_VALUE g with
             Var("returnaddress",_) -> fret g
           | _ -> (S2N_CSC_BR_TAC THEN
                   S2N_CSC_PATHS_TAC run stop fstop fret) g))) g;;

(* The state number of the current state plus one: for the handlers of the   *)
(* calls at the current state                                                *)

let sc_next_state_number (asl,w) =
  match w with
    Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1)) + 1
  | _ -> failwith "sc_next_state_number";;

let S2N_CSC_CALL_HERE_TAC call = fun g -> call (sc_next_state_number g) g;;

(* The bits 0, 7 and 8 of the flags of the connection in the current state   *)
(* are clear, if they were at the start (the facts ~bit 0 fl, ...)           *)

let S2N_CSC_FLAGS_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let l = mk_comb(`read (memory :> bytes32 conn):armstate->int32`,s) in
    let e = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                              lhand(concl th) = l) asl))) in
    let bt k = mk_neg(mk_comb(mk_comb(`bit:num->int32->bool`,
                                      mk_small_numeral k),e)) in
    let tm = list_mk_conj(map bt [0;7;8]) in
    let th = prove(mk_imp(`~bit 0 (fl:int32) /\ ~bit 7 fl /\ ~bit 8 fl`,
                          tm),BITBLAST_TAC) in
    SUBGOAL_THEN tm STRIP_ASSUME_TAC THENL
     [MP_TAC th THEN ASM_REWRITE_TAC[]; ALL_TAC]);;

let sc_finish_C =
  S2N_CSC_FLAGS_TAC THEN S2N_CSC_CALL_HERE_TAC sc_call_E THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[UNWIND_THM1];;

let sc_tail_C_tac =
  let ex = S2N_CSC_EXEC_FN () in
  let run_C_to = S2N_CSC_RUN_TAC (ex, sc_subs_C, [0x5d290]) in
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_CSC_PATHS_TAC run_C_to 0x5d290 sc_finish_C
    (fun g -> failwith "T_C: unexpected return" );;

(* ------------------------------------------------------------------------- *)
(* T_B: from 5d244 (after the PSK mode is set: the flags are 0), the check   *)
(* of the certificates of the configuration, the QUIC mode (the code of      *)
(* s2n_connection_enable_quic, with s2n_connection_validate_tls13_support    *)
(* and the RSA-PSS predicates, is simulated in line, for flags 0), then the  *)
(* label 5d258 of T_C. The errors: the error report, then the wipe of the    *)
(* copy of the validator and the epilogue (the result -1).                   *)
(* ------------------------------------------------------------------------- *)

let sc_env_facts =
  ["read (memory :> bytes64 (word(pc + got_tls_get_addr))) s = tga";
   "read (memory :> bytes64 (word(pc + got_X509_STORE_CTX_free))) s = xcf";
   "read (memory :> bytes64 (word(pc + got_OPENSSL_sk_pop_free_ex))) s = xpf";
   "read (memory :> bytes64 (word(pc + got_globdat_X509_free))) s = x9f";
   "read (memory :> bytes8 (word(pc + data_s_s2n_stack_traces_enabled))) \
    s = word 0";
   "read (memory :> bytes(ea,el)) s = ev"];;

let sc_tail_B_names =
  ["x22v";"x23v";"x24v";"c0";"c1";"c2";"c3";"ctx";"ch";"m1"];;

let sc_tail_B_facts =
  sc_common_facts 0x5d244 @
  ["read X20 s = word_add stackpointer (word 136)";
   "read X22 s = x22v"; "read X23 s = x23v"; "read X24 s = x24v";
   "read (memory :> bytes32 conn) s = word 0";
   "read (memory :> bytes32 (word_add conn (word 92))) s = mode";
   "read (memory :> bytes32 config) s = cfl";
   "read (memory :> bytes64 config) s = cfq";
   "read (memory :> bytes32 (word_add config (word 500))) s = q500";
   "read (memory :> bytes64 (word_add config (word 368))) s = p368";
   "read (memory :> bytes(ka,kl)) s = m1"] @
  sc_conn_val_zero @ sc_env_facts @
  sc_validator_chunks "word_add stackpointer (word 136)" @ sc_x509_pure;;

(* the call of T_C at its label, for the flags of the current state          *)

let sc_C_ilist =
  [`read (memory :> bytes32 conn) s`; `read X22 s`; `read X23 s`;
   `read X24 s`;
   `read (memory :> bytes128 (word_add stackpointer (word 136))) s`;
   `read (memory :> bytes128 (word_add stackpointer (word 152))) s`;
   `read (memory :> bytes128 (word_add stackpointer (word 168))) s`;
   `read (memory :> bytes64 (word_add stackpointer (word 184))) s`;
   `ctx:int64`; `ch:int64`; `m1:num`];;

let sc_call_C k = S2N_CALL_TAC "tailC" (S2N_CSC_EXEC_FN ()) sc_C_ilist k;;

(* the facts about the three 64-bit fields of the copy of the validator at   *)
(* sp + 136 from its chunks (for the wipe of the copy)                       *)

let S2N_CSC_FIELD_TAC a =
  W(fun (asl,w) ->
    let s = rand w in
    let th = CONV_RULE(DEPTH_CONV sc_addr_conv) (ISPECL [a; s] S2N_CSC_HI64) in
    ASSUM_LIST(fun ths -> ASSUME_TAC(REWRITE_RULE ths th)));;

let S2N_CSC_COPY_FIELDS_TAC =
  S2N_CSC_FIELD_TAC `word_add stackpointer (word 136):int64` THEN
  S2N_CSC_FIELD_TAC `word_add stackpointer (word 152):int64` THEN
  S2N_CSC_FIELD_TAC `word_add stackpointer (word 168):int64`;;

(* the wipe of the copy of the validator (no CRL list), as on the errors     *)

let sc_wipe_nocrl k =
  S2N_CSC_COPY_FIELDS_TAC THEN
  ASM_CASES_TAC `ctx:int64 = word 0 /\ ch:int64 = word 0` THEN
  S2N_SUBROUTINE_SIM_TAC (sc_lth, S2N_CSC_EXEC_FN (),
    S2N_X509_VALIDATOR_WIPE_NO_CRL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `ctx:int64`; `ch:int64`; `m1:num`; `pc:num`;
    `read X30 s`; `read SP s`; `xcf:int64`; `xpf:int64`; `x9f:int64`;
    `sk:num`; `ka:int64`; `kl:num`; `xv:num->int64->x509_obj option`;
    `xo:num->K`; `ea:int64`; `el:num`; `ev:num`] k;;

let sc_quic k =
  S2N_SUBROUTINE_SIM_TAC (sc_lth, S2N_CSC_EXEC_FN (), S2N_CSC_QUIC)
   [`read X0 s`; `read (memory :> bytes32 conn) s`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] k;;

let sc_subs_B =
  [layout "s2n_calculate_stacktrace",
   (fun k -> sc_cs_tac [`pc:num`; `read X30 s`] k);
   layout "s2n_x509_validator_wipe", sc_wipe_nocrl;
   layout "s2n_connection_enable_quic", sc_quic;
   layout "s2n_connection_set_config" + 0x108, sc_call_C];;

(* a variant of S2N_CSC_FLAGS_TAC for the flags that are known words *)

let S2N_CSC_FLAGS0_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let l = mk_comb(`read (memory :> bytes32 conn):armstate->int32`,s) in
    let e = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                              lhand(concl th) = l) asl))) in
    let bt k = mk_neg(mk_comb(mk_comb(`bit:num->int32->bool`,
                                      mk_small_numeral k),e)) in
    let tm = list_mk_conj(map bt [0;7;8]) in
    SUBGOAL_THEN tm STRIP_ASSUME_TAC THENL
     [CONV_TAC(BITBLAST_RULE); ALL_TAC]);;

let sc_finish_B_call =
  S2N_CSC_FLAGS0_TAC THEN S2N_CSC_CALL_HERE_TAC sc_call_C THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[UNWIND_THM1] THEN
  S2N_CSC_FRAME_TAC;;

let sc_finish_ret =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN S2N_CSC_FRAME_TAC;;

let sc_tail_B_tac =
  let ex = S2N_CSC_EXEC_FN () in
  let run_B = S2N_CSC_RUN_TAC (ex, sc_subs_B, [0x5d258]) in
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `~bit 21 (word 0:int32)` ASSUME_TAC THENL
   [CONV_TAC BITBLAST_RULE; ALL_TAC] THEN
  S2N_CSC_PATHS_TAC run_B 0x5d258 sc_finish_B_call sc_finish_ret;;

(* ------------------------------------------------------------------------- *)
(* T_A: from 5d208 (the validator built on the stack at sp + 80 by the init  *)
(* functions): the copy of the validator to sp + 136, the maximum fragment   *)
(* length (the code of s2n_connection_set_max_fragment_length is simulated   *)
(* in line, for a connection with no negotiated code and no output buffer),  *)
(* the PSK mode (s2n_connection_set_psk_mode), then the label 5d244 of T_B.  *)
(* The errors: the invalid PSK mode (the result -1 after the wipe of the     *)
(* copy of the validator).                                                   *)
(* ------------------------------------------------------------------------- *)

let sc_tail_A_names =
  ["x22v";"x23v";"x24v";"c0";"c1";"c2";"c3";"ctx";"ch";"m1"];;

let sc_tail_A_facts =
  sc_common_facts 0x5d208 @
  ["read X21 s = word_add stackpointer (word 80)";
   "read X22 s = x22v"; "read X23 s = x23v"; "read X24 s = x24v";
   "read (memory :> bytes32 conn) s = word 0";
   "read (memory :> bytes32 (word_add conn (word 92))) s = mode";
   "read (memory :> bytes32 (word_add conn (word 1576))) s = word 0";
   "read (memory :> bytes64 (word_add conn (word 1752))) s = word 0";
   "read (memory :> bytes8 (word_add conn (word 2088))) s = word 0";
   "read (memory :> bytes32 config) s = cfl";
   "read (memory :> bytes64 config) s = cfq";
   "read (memory :> bytes16 (word_add config (word 314))) s = mfl";
   "read (memory :> bytes8 (word_add config (word 316))) s = mflb";
   "read (memory :> bytes32 (word_add config (word 452))) s = pskm";
   "read (memory :> bytes32 (word_add config (word 500))) s = q500";
   "read (memory :> bytes64 (word_add config (word 368))) s = p368";
   "read (memory :> bytes(ka,kl)) s = m1"] @
  sc_conn_val_zero @ sc_env_facts @
  sc_validator_chunks "word_add stackpointer (word 80)" @ sc_x509_pure;;

(* the call of T_B at its label                                              *)

let sc_B_ilist =
  [`read X22 s`; `read X23 s`; `read X24 s`;
   `read (memory :> bytes128 (word_add stackpointer (word 136))) s`;
   `read (memory :> bytes128 (word_add stackpointer (word 152))) s`;
   `read (memory :> bytes128 (word_add stackpointer (word 168))) s`;
   `read (memory :> bytes64 (word_add stackpointer (word 184))) s`;
   `ctx:int64`; `ch:int64`; `m1:num`];;

let sc_call_B k = S2N_CALL_TAC "tailB" (S2N_CSC_EXEC_FN ()) sc_B_ilist k;;

(* the 32-bit register W1 from X1 (which holds a zero extension of a        *)
(* 32-bit value), as the callee s2n_connection_set_psk_mode reads it         *)

let S2N_CSC_W1_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let x = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = mk_comb(`read X1:armstate->int64`,s)) asl))) in
    let tm = mk_eq(mk_comb(`read W1:armstate->int32`,s),
                   mk_comb(`word_zx:int64->int32`,x)) in
    SUBGOAL_THEN tm (fun th -> ASSUME_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64] th))
    THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32]; ALL_TAC]);;

(* the call of s2n_connection_set_psk_mode for the connection (a fresh one,  *)
(* with no pre-shared keys), after splitting on the mode (the frame of the   *)
(* callee depends on whether it is valid)                                    *)

let sc_psk_sim k =
  S2N_CSC_W1_TAC THEN
  S2N_SUBROUTINE_SIM_TAC (sc_lth, S2N_CSC_EXEC_FN (),
    S2N_CONNECTION_SET_PSK_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `read W1 s`; `read (memory :> bytes32 conn) s`;
    `read (memory :> bytes32 (word_add conn (word 1544))) s`;
    `read (memory :> bytes32 (word_add conn (word 1576))) s`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] k;;

let sc_psk k =
  (ASM_CASES_TAC `pskm = word 0:int32` THENL
    [FIRST_X_ASSUM SUBST_ALL_TAC THEN sc_psk_sim k;
     ASM_CASES_TAC `pskm = word 1:int32` THENL
      [FIRST_X_ASSUM SUBST_ALL_TAC THEN sc_psk_sim k;
       sc_psk_sim k]]);;

let sc_subs_A =
  [layout "s2n_calculate_stacktrace",
   (fun k -> sc_cs_tac [`pc:num`; `read X30 s`] k);
   layout "s2n_x509_validator_wipe", sc_wipe_nocrl;
   layout "s2n_connection_set_psk_mode", sc_psk;
   layout "s2n_connection_set_config" + 0xf4, sc_call_B];;

(* The flags of the connection after the PSK mode is set are 0 again: the    *)
(* fact about them replaced by one with the value 0                          *)

let S2N_CSC_FLAGS_ZERO_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let l = mk_comb(`read (memory :> bytes32 conn):armstate->int32`,s) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = l) asl) in
    let e = rand(concl th) in
    let zth = prove(mk_eq(e,`word 0:int32`),CONV_TAC WORD_BLAST) in
    FIRST_X_ASSUM(fun th' ->
      if concl th' = concl th then ASSUME_TAC(TRANS th zth) else NO_TAC));;

let sc_finish_A_call =
  S2N_CSC_FLAGS_ZERO_TAC THEN S2N_CSC_CALL_HERE_TAC sc_call_B THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[UNWIND_THM1] THEN
  S2N_CSC_FRAME_TAC;;

let sc_tail_A_tac =
  let ex = S2N_CSC_EXEC_FN () in
  let run_A = S2N_CSC_RUN_TAC (ex, sc_subs_A, [0x5d244]) in
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_CSC_PATHS_TAC run_A 0x5d244 sc_finish_A_call sc_finish_ret;;

(* ------------------------------------------------------------------------- *)
(* T_Z: from 5d1b0 (after the checks of the configuration and of the number  *)
(* of default certificates): the validator on the stack at sp + 80, zeroed,  *)
(* is set up from the configuration (s2n_x509_validator_init_no_x509_        *)
(* validation, or s2n_x509_validator_init with the verify-host callback and  *)
(* the maximum chain depth of the configuration), then the label 5d208 of    *)
(* T_A. Its postcondition is that of the function.                           *)
(* ------------------------------------------------------------------------- *)

let sc_tail_stmt_q ghost_names facts (asl,w) =
  let pre = parse_term ("\\s. " ^ sc_conj facts) in
  let pre = try rand(concl(DEPTH_CONV sc_addr_conv pre))
            with Failure _ -> pre in
  let fvs = frees pre in
  let ghosts = map (fun n -> find (fun v -> fst(dest_var v) = n) fvs)
                   ghost_names in
  let q = rand(rator w) and c = rand w in
  list_mk_forall(ghosts, list_mk_icomb "ensures" [`arm`; pre; q; c]);;

let S2N_CSC_TAIL_Q name ghost_names facts tac =
  W(fun g ->
    SUBGOAL_THEN (sc_tail_stmt_q ghost_names facts g) (LABEL_TAC name)
    THENL [tac; ALL_TAC]);;

let sc_cfg_facts =
  ["read (memory :> bytes32 config) s = cfl";
   "read (memory :> bytes64 config) s = cfq";
   "read (memory :> bytes64 (word_add config (word 320))) s = xs";
   "read (memory :> bytes64 (word_add config (word 240))) s = vfn";
   "read (memory :> bytes64 (word_add config (word 248))) s = vctx";
   "read (memory :> bytes16 (word_add config (word 314))) s = mfl";
   "read (memory :> bytes8 (word_add config (word 316))) s = mflb";
   "read (memory :> bytes16 (word_add config (word 336))) s = dep";
   "read (memory :> bytes32 (word_add config (word 452))) s = pskm";
   "read (memory :> bytes64 (word_add config (word 368))) s = p368";
   "read (memory :> bytes32 (word_add config (word 500))) s = q500"];;

let sc_tail_Z_names = [];;

let sc_tail_Z_facts =
  ["aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc";
   "read PC s = word(pc + 0x5d1b0)";
   "read SP s = stackpointer"; "read X29 s = stackpointer";
   "read X19 s = config"; "read X25 s = conn";
   "read X23 s = x23_init"; "read X24 s = x24_init";
   "read (memory :> bytes64 stackpointer) s = x29_init";
   "read (memory :> bytes64 (word_add stackpointer (word 8))) s = \
    returnaddress";
   "read (memory :> bytes64 (word_add stackpointer (word 16))) s = x19_init";
   "read (memory :> bytes64 (word_add stackpointer (word 24))) s = x20_init";
   "read (memory :> bytes64 (word_add stackpointer (word 32))) s = x21_init";
   "read (memory :> bytes64 (word_add stackpointer (word 40))) s = x22_init";
   "read (memory :> bytes64 (word_add stackpointer (word 64))) s = x25_init";
   "read (memory :> bytes32 conn) s = word 0";
   "read (memory :> bytes32 (word_add conn (word 92))) s = mode";
   "read (memory :> bytes32 (word_add conn (word 1576))) s = word 0";
   "read (memory :> bytes64 (word_add conn (word 1752))) s = word 0";
   "read (memory :> bytes8 (word_add conn (word 2088))) s = word 0";
   "read (memory :> bytes8 (word_add conn (word 3784))) s = word 0";
   "read (memory :> bytes(ka,kl)) s = m";
   "read (memory :> bytes64 (word(pc + got_X509_STORE_CTX_new))) s = xnf";
   "read (memory :> bytes64 (word(pc + got_OPENSSL_sk_new_null))) s = snf"] @
  sc_conn_val_zero @ sc_cfg_facts @ sc_env_facts;;

(* The facts about the zero validator at sp + 80 (stored by the four        *)
(* stores): its 56 bytes, the 36 bytes from offset 20, its three fields     *)

let S2N_CSC_ZERO80_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let a = `word_add stackpointer (word 80):int64` in
    MP_TAC(CONV_RULE(DEPTH_CONV sc_addr_conv) (ISPECL [a; s] S2N_CSC_ZERO56))
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC] THEN
    MP_TAC(CONV_RULE(DEPTH_CONV sc_addr_conv)
            (ISPECL [a; `56`; `20`; `36`; s] S2N_CSC_ZERO_SUB)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
                    NO_TAC;
                    DISCH_TAC]);;

let S2N_CSC_ZERO80_FIELDS_TAC =
  S2N_CSC_ZW_TAC `word_add stackpointer (word 80):int64` 56 8 8 THEN
  S2N_CSC_ZW_TAC `word_add stackpointer (word 80):int64` 56 24 8 THEN
  S2N_CSC_ZW_TAC `word_add stackpointer (word 80):int64` 56 40 8;;

(* the 16-bit register W1 : bottom_16 from X1 (a zero extension of a        *)
(* 16-bit value)                                                            *)

let S2N_CSC_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_CSC_ZX_CONV =
  SIMP_CONV[S2N_CSC_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8; DIMINDEX_16;
            DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_CSC_W1_16_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let x = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = mk_comb(`read X1:armstate->int64`,s)) asl))) in
    let tm = mk_eq(mk_comb(`read (W1 :> bottom_16):armstate->int16`,s),
                   mk_comb(`word_zx:int64->int16`,x)) in
    SUBGOAL_THEN tm
     (fun th -> ASSUME_TAC(CONV_RULE(RAND_CONV S2N_CSC_ZX_CONV) th))
    THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                      DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
      CONV_TAC WORD_BLAST; ALL_TAC]);;

(* Split on the condition of an assumption that is a conditional (a callee's *)
(* postcondition), keeping the case fact, and resolve it                     *)

let S2N_CSC_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),c),_),_) ->
        ASM_CASES_TAC c THEN
        FIRST_ASSUM(fun cth ->
          if concl cth = c || concl cth = mk_neg c then
            STRIP_ASSUME_TAC(REWRITE_RULE[cth] th)
          else NO_TAC)
    | _ -> NO_TAC);;

(* the callees *)

let sc_init_nox k =
  S2N_CSC_ZERO80_TAC THEN
  ASM_CASES_TAC `word_add stackpointer (word 80) = word 0:int64` THEN
  S2N_SUBROUTINE_SIM_TAC (sc_lth, S2N_CSC_EXEC_FN (),
  S2N_X509_VALIDATOR_INIT_NO_X509_VALIDATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `0`; `m:num`; `pc:num`; `read X30 s`; `read SP s`;
    `snf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `xv:num->int64->x509_obj option`; `xo:num->K`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;


(* the facts from the result of s2n_x509_validator_init (c, r, m') or of     *)
(* s2n_x509_validator_init_no_x509_validation (r, m'): the store context     *)
(* and the chain are NULL or objects of AWS-LC's region                      *)

let S2N_CSC_C_PURE_TAC =
  SUBGOAL_THEN
   `(c:int64) = word 0 \/
    (xv:num->int64->x509_obj option) (m':num) c = SOME X509_store_ctx`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `c:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(c:int64 = word 0)`
      then MP_TAC(CONJUNCT2(MP th (ASSUME `~(c:int64 = word 0)`))) THEN
           ASM_REWRITE_TAC[]
      else NO_TAC);
    ALL_TAC];;

let S2N_CSC_R_PURE_TAC =
  SUBGOAL_THEN
   `(r:int64) = word 0 \/
    (?n. (xv:num->int64->x509_obj option) (m':num) r =
         SOME(X509_cert_stack n))`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `r:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(r:int64 = word 0)`
      then EXISTS_TAC `0` THEN
           MP_TAC(CONJUNCT2(MP th (ASSUME `~(r:int64 = word 0)`))) THEN
           ASM_REWRITE_TAC[]
      else NO_TAC);
    ALL_TAC];;

(* the three fields of the validator at sp + 80 as the high halves of its    *)
(* chunks, oriented as the pure facts of T_A have them                       *)

let S2N_CSC_FIELD2_TAC a =
  W(fun (asl,w) ->
    let s = rand w in
    let th = CONV_RULE(DEPTH_CONV sc_addr_conv) (ISPECL [a; s] S2N_CSC_HI64) in
    ASSUM_LIST(fun ths -> ASSUME_TAC(SYM(REWRITE_RULE ths th))));;

let S2N_CSC_FIELDS2_TAC =
  S2N_CSC_FIELD2_TAC `word_add stackpointer (word 80):int64` THEN
  S2N_CSC_FIELD2_TAC `word_add stackpointer (word 96):int64` THEN
  S2N_CSC_FIELD2_TAC `word_add stackpointer (word 112):int64`;;

(* the call of T_A at its label, from the validator at sp + 80 *)

let sc_A_ilist =
  [`read X22 s`; `read X23 s`; `read X24 s`;
   `read (memory :> bytes128 (word_add stackpointer (word 80))) s`;
   `read (memory :> bytes128 (word_add stackpointer (word 96))) s`;
   `read (memory :> bytes128 (word_add stackpointer (word 112))) s`;
   `read (memory :> bytes64 (word_add stackpointer (word 128))) s`;
   `read (memory :> bytes64 (word_add stackpointer (word 88))) s`;
   `read (memory :> bytes64 (word_add stackpointer (word 104))) s`;
   `read (memory :> bytes(ka,kl)) s`];;

let sc_call_A k =
  S2N_CSC_FIELDS2_TAC THEN
  S2N_CALL_TAC "tailA" (S2N_CSC_EXEC_FN ()) sc_A_ilist k;;

(* the wipes of the validator at sp + 80 on the error paths: empty (after a  *)
(* failure of the init function, which leaves it with NULL fields) or with   *)
(* the store context and the chain of the init function                      *)

let sc_wipe_empty_z k =
  TRY(S2N_CSC_ZW_TAC `word_add stackpointer (word 80):int64` 56 8 8) THEN
  S2N_CSC_ZW_TAC `word_add stackpointer (word 100):int64` 36 4 8 THEN
  S2N_CSC_ZW_TAC `word_add stackpointer (word 100):int64` 36 20 8 THEN
  sc_wipe_empty k;;

(* the call of s2n_x509_validator_init *)

let sc_init_sim k =
  S2N_SUBROUTINE_SIM_TAC (sc_lth, S2N_CSC_EXEC_FN (),
    S2N_X509_VALIDATOR_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `read X1 s`; `read (W2 :> bottom_16 :> bottom_8) s`;
    `xs:int64`; `0`; `m:num`; `pc:num`; `read X30 s`; `read SP s`;
    `xnf:int64`; `snf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `xv:num->int64->x509_obj option`; `xo:num->K`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let sc_init k =
  S2N_CSC_ZERO80_TAC THEN
  ASM_CASES_TAC `word_add config (word 320) = word 0:int64` THEN
  sc_init_sim k THEN TRY S2N_CSC_COND_TAC;;

(* the call of T_A with the pure facts about the result of the init function *)

let S2N_CSC_C_PURE_IF_TAC =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> vfree_in `c:int64` (concl th)) asl
    then S2N_CSC_C_PURE_TAC else ALL_TAC);;

let sc_call_A_gen k =
  S2N_CSC_C_PURE_IF_TAC THEN S2N_CSC_R_PURE_TAC THEN sc_call_A k;;

(* the call of s2n_x509_validator_set_max_chain_depth (the validator on the  *)
(* stack may be at the address 0 in a corner case)                           *)

let sc_depth_sim k =
  S2N_SUBROUTINE_SIM_TAC (sc_lth, S2N_CSC_EXEC_FN (),
    S2N_X509_VALIDATOR_SET_MAX_CHAIN_DEPTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `read (W1 :> bottom_16) s`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* the case of a NULL validator (the stack at the address 0) is dropped      *)
(* after the call, as its equation rewrites the validator address that the   *)
(* later calls get as an argument                                            *)

let sc_drop_null_validator =
  FIRST_X_ASSUM(fun th ->
    if concl th = `word_add stackpointer (word 80) = word 0:int64`
    then ALL_TAC else NO_TAC);;

let sc_depth k =
  S2N_CSC_W1_16_TAC THEN
  (ASM_CASES_TAC `word_add stackpointer (word 80) = word 0:int64` THENL
    [sc_depth_sim k THEN sc_drop_null_validator;
     ASM_CASES_TAC `dep = word 0:int16` THENL
      [sc_depth_sim k; sc_depth_sim k]]);;

(* the wipe of the validator after the init function succeeded (the store    *)
(* context c and the chain r, in AWS-LC's region m')                         *)

let sc_wipe_nocrl_z k =
  S2N_CSC_C_PURE_TAC THEN S2N_CSC_R_PURE_TAC THEN
  ASM_CASES_TAC `c:int64 = word 0 /\ r:int64 = word 0` THEN
  S2N_SUBROUTINE_SIM_TAC (sc_lth, S2N_CSC_EXEC_FN (),
    S2N_X509_VALIDATOR_WIPE_NO_CRL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `c:int64`; `r:int64`; `m':num`; `pc:num`; `read X30 s`;
    `read SP s`; `xcf:int64`; `xpf:int64`; `x9f:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `xv:num->int64->x509_obj option`; `xo:num->K`;
    `ea:int64`; `el:num`; `ev:num`] k;;

(* the paths of T_Z: a call site is a stop whose tactic steps the bl and     *)
(* applies the handler of the callee (then the paths go on), the label of    *)
(* T_A ends a path with the call of the lemma                                *)

let rec S2N_CSC_PATHS2_TAC run stops fret (asl,w as g) =
  (run THEN
   (fun (asl,w as g) ->
      match sc_current_pc_offset g with
        Some n ->
          let (tac,cont) =
            (try assoc n stops
             with Failure _ ->
               failwith ("S2N_CSC_PATHS2_TAC: stopped at " ^
                         string_of_int n)) in
          if cont then (tac THEN S2N_CSC_PATHS2_TAC run stops fret) g
          else tac g
      | None ->
          (match S2N_CSC_PC_VALUE g with
             Var("returnaddress",_) -> fret g
           | _ -> (S2N_CSC_BR_TAC THEN
                   S2N_CSC_PATHS2_TAC run stops fret) g))) g;;

(* step the bl at the current PC and run the handler h of the callee         *)

let sc_call_site h =
  fun g -> let k = sc_next_state_number g in
           (ARM_STEPS_TAC (S2N_CSC_EXEC_FN ()) [k] THEN h (k + 1)) g;;

(* the end of the paths of T_Z that reach T_A: the call, then the post of   *)
(* the function from that of T_A                                            *)

let S2N_CSC_NOX_FRAME_TAC =
  TRY(FIRST_ASSUM(fun th ->
    if concl th = `x509_frame (xv:num->int64->x509_obj option) (xo:num->K)
                              m [r:int64] m'`
    then ASSUME_TAC(EQ_MP (SYM(ISPECL [`xv:num->int64->x509_obj option`;
           `xo:num->K`; `m:num`; `[r:int64]`; `m':num`] X509_FRAME_CONS0)) th)
    else NO_TAC));;

let sc_wit_tac (asl,w as g) =
  if is_exists w then
    let (vars,body) = strip_exists w in
    let cs = conjuncts body in
    let wits = map (fun x ->
      tryfind (fun c ->
        if is_eq c && rand c = x && not (mem x (frees (lhand c))) then lhand c
        else if is_eq c && lhand c = x && not (mem x (frees (rand c)))
        then rand c
        else failwith "no") cs) vars in
    MAP_EVERY EXISTS_TAC wits g
  else ALL_TAC g;;

(* the closing of a path that returned from a tail lemma with the           *)
(* postcondition of the function: the facts of the post (split by the call) *)
(* give it, with the witnesses of the equations, and the frame               *)

(* the pure facts about the store context and the chain that remain after    *)
(* the witnesses: the frame of AWS-LC's region (its assumption has the       *)
(* ghosts ctx and ch, which the case facts make NULL), and the chain as an   *)
(* object of the region (the witness of the size)                            *)

let sc_pure_close =
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Comb(Comb(Const("x509_frame",_),_),_),_),_),_) ->
        ASSUM_LIST(fun ths ->
          let eqs = filter (fun t ->
            match concl t with
              Comb(Comb(Const("=",_),Var(("ctx"|"ch"),_)),
                   Comb(Const("word",_),_)) -> true
            | _ -> false) ths in
          ACCEPT_TAC(REWRITE_RULE eqs th))
    | _ -> NO_TAC);;

let sc_cert_wit_tac (asl,w as g) =
  match w with
    Comb(Const("?",_),Abs(v,Comb(Comb(Const("=",_),
         Comb(Const("SOME",_),Comb(Const("X509_cert_stack",_),a))),_))) ->
      (EXISTS_TAC a THEN REWRITE_TAC[]) g
  | _ -> failwith "sc_cert_wit_tac";;

let rec sc_pure_all (asl,w as g) =
  match w with
    Comb(Comb(Const("/\\",_),_),_) -> (CONJ_TAC THEN sc_pure_all) g
  | Comb(Comb(Const("\\/",_),_),Comb(Const("?",_),_)) ->
      (DISJ2_TAC THEN sc_cert_wit_tac) g
  | Comb(Const("?",_),_) -> sc_cert_wit_tac g
  | Comb(Comb(Comb(Comb(Comb(Const("x509_frame",_),_),_),_),_),_) ->
      sc_pure_close g
  | _ -> (ASM_REWRITE_TAC[] THEN NO_TAC) g;;

let sc_close_Q =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[UNWIND_THM1] THEN
  TRY CONJ_TAC THEN
  (fun g -> if maychange_term (snd g) then S2N_CSC_FRAME_TAC g
            else (DISJ2_TAC THEN sc_wit_tac THEN ASM_REWRITE_TAC[] THEN
                  TRY sc_pure_all) g);;

let sc_finish_Z_call =
  S2N_CSC_NOX_FRAME_TAC THEN S2N_CSC_CALL_HERE_TAC sc_call_A_gen THEN
  sc_close_Q;;

let sc_subs_Z =
  [layout "s2n_calculate_stacktrace",
   (fun k -> sc_cs_tac [`pc:num`; `read X30 s`] k);
   layout "s2n_x509_validator_init_no_x509_validation", sc_init_nox;
   layout "s2n_x509_validator_init", sc_init;
   layout "s2n_x509_validator_set_max_chain_depth", sc_depth];;

let sc_stops_Z =
  [0x5d208, (sc_finish_Z_call, false);
   0x5d3cc, (sc_call_site sc_wipe_empty_z, true);
   0x5d370, (sc_call_site sc_wipe_nocrl_z, true)];;

let sc_tail_Z_tac =
  let ex = S2N_CSC_EXEC_FN () in
  let run_Z = S2N_CSC_RUN_TAC (ex, sc_subs_Z, map fst sc_stops_Z) in
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_CSC_PATHS2_TAC run_Z sc_stops_Z sc_finish_ret;;

(* ------------------------------------------------------------------------- *)
(* The main proof: the checks of the arguments, the number of default        *)
(* certificates (the code of s2n_config_get_num_default_certs, simulated in  *)
(* line), then the label 5d1b0 of T_Z.                                       *)
(* ------------------------------------------------------------------------- *)

let sc_call_Z k = S2N_CALL_TAC "tailZ" (S2N_CSC_EXEC_FN ()) [] k;;

let S2N_CSC_MAIN_ZERO_TAC =
  S2N_CSC_ZW_TAC `conn:int64` 92 8 8 THEN
  S2N_CSC_ZW_TAC `conn:int64` 92 16 8 THEN
  S2N_CSC_ZW_TAC `conn:int64` 92 0 4 THEN
  S2N_CSC_ZW_TAC `word_add conn (word 96):int64` 1940 1480 4 THEN
  S2N_CSC_ZW_TAC `word_add conn (word 96):int64` 1940 1656 8 THEN
  S2N_CSC_ZW_TAC `word_add conn (word 2066):int64` 2214 22 1 THEN
  S2N_CSC_ZW_TAC `word_add conn (word 2066):int64` 2214 1718 1 THEN
  S2N_CSC_ZW_TAC `word_add conn (word 2066):int64` 2214 1534 8 THEN
  S2N_CSC_ZW_TAC `word_add conn (word 2066):int64` 2214 1550 8 THEN
  S2N_CSC_ZW_TAC `word_add conn (word 2066):int64` 2214 1566 8;;

let sc_subs_M =
  [layout "s2n_calculate_stacktrace",
   (fun k -> sc_cs_tac [`pc:num`; `read X30 s`] k)];;

let sc_stops_M =
  [0x5d1b0, (S2N_CSC_CALL_HERE_TAC sc_call_Z THEN sc_close_Q, false);
   0x5d19c, ((fun g ->
      let k = sc_next_state_number g in
      (S2N_CSC_ABBREV_TAC "nc" `read X0:armstate->int64` THEN
       ARM_STEPS_TAC (S2N_CSC_EXEC_FN ()) [k]) g), true)];;

let sc_main_tac =
  let ex = S2N_CSC_EXEC_FN () in
  let run_M = S2N_CSC_RUN_TAC (ex, sc_subs_M, map fst sc_stops_M) in
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_CSC_MAIN_ZERO_TAC THEN
  ASM_CASES_TAC `val(config:int64) = 0` THENL
   [(* a NULL configuration: the error report *)
    run_M THEN S2N_PC_TAC [] THEN run_M THEN sc_finish_ret;
    SUBGOAL_THEN `~(config:int64 = word 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(val(config:int64) = 0)` THEN REWRITE_TAC[VAL_EQ_0];
      ALL_TAC] THEN
    run_M THEN
    S2N_PC_TAC [VAL_EQ_0; WORD_SUB_LZERO; WORD_NEG_EQ_0] THEN
    S2N_CSC_PATHS2_TAC run_M sc_stops_M sc_finish_ret];;

(* ------------------------------------------------------------------------- *)
(* The theorem: the set-up, the tail lemmas in turn (each proved with only   *)
(* the lemma that it uses in the assumptions), and the main proof.           *)
(* ------------------------------------------------------------------------- *)

let sc_keep_tails keep =
  EVERY (map (fun nm ->
    if mem nm keep then ALL_TAC
    else TRY(REMOVE_THEN nm (K ALL_TAC)))
    ["tailE"; "tailC"; "tailB"; "tailA"; "tailZ"]);;

let S2N_CN_SET_CONFIG_FRESH = prove
 (S2N_CN_SET_CONFIG_FRESH_STMT,
  S2N_CSC_PRE_TAC THEN S2N_CSC_GHOST_TAC THEN
  S2N_CSC_TAIL "tailE" sc_tail_E_names sc_tail_E_facts sc_qs
   sc_tail_E_tac THEN
  S2N_CSC_TAIL "tailC" sc_tail_C_names sc_tail_C_facts sc_qs
   (sc_keep_tails ["tailE"] THEN sc_tail_C_tac) THEN
  S2N_CSC_TAIL "tailB" sc_tail_B_names sc_tail_B_facts sc_qd
   (sc_keep_tails ["tailC"] THEN sc_tail_B_tac) THEN
  S2N_CSC_TAIL "tailA" sc_tail_A_names sc_tail_A_facts sc_qd
   (sc_keep_tails ["tailB"] THEN sc_tail_A_tac) THEN
  S2N_CSC_TAIL_Q "tailZ" sc_tail_Z_names sc_tail_Z_facts
   (sc_keep_tails ["tailA"] THEN sc_tail_Z_tac) THEN
  sc_keep_tails ["tailZ"] THEN sc_main_tac);;
