(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_RFH_BODY2 (the statement is in                               *)
(* s2n_read_full_record_parts_spec.ml): the fragment of                      *)
(* s2n_read_full_record, from the point s2n_read_full_record + 172 (the      *)
(* record header has been parsed and the type of the record stored; the      *)
(* length len of the fragment is in X2 and on the stack) to the return. The  *)
(* bytes of the view in of the previous record are given back to buffer_in   *)
(* (s2n_stuffer_rewind_read by the number of the bytes of the view),         *)
(* s2n_recv_buffer_in(conn, len) makes buffer_in hold len bytes from its     *)
(* read cursor (it compacts buffer_in if the bytes do not fit after the      *)
(* cursor, and receives the missing bytes with the callback of the           *)
(* connection: the theorem of s2n_recv_buffer_in_heap_cbw_spec.ml), and      *)
(* s2n_recv_in_init(conn, the smaller of the unread bytes and len, len)      *)
(* makes in the view of the fragment. If the fragment is not all there the   *)
(* function returns -1 (the error code of the receive is kept); otherwise it *)
(* goes on with the tail of the function, S2N_RFV_TAIL (the test of the      *)
(* trial decryption of early data, s2n_record_parse and the stop for the     *)
(* error blinding).                                                          *)
(*                                                                           *)
(* The proof has one path through the receive. The theorem of                *)
(* s2n_recv_buffer_in, with the cursors after its compaction made            *)
(* existential and the union of its two frames (S2N_RB2_RBI_U), gives two    *)
(* numbers, the number m of the bytes received and the offset off of the     *)
(* unread bytes in buffer_in; the lemma S2N_RB2_U states the facts about the *)
(* state in terms of m and off for all the outcomes (the fragment already in *)
(* buffer_in, with m = 0; the receive without or with compaction). The case  *)
(* of the incomplete fragment (ucnt + m < len: s2n_recv_in_init views the    *)
(* bytes that are there and the function returns -1) and that of the         *)
(* complete fragment (the tail is called as a heap callee on the block of    *)
(* buffer_in) are then proved by the simulation. s2n_recv_in_init is used    *)
(* through its theorem for the arguments for which it succeeds               *)
(* (S2N_RB2_RII_OK).                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_parts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_heap_cbw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_in_init_free0_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_codes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;


(* ------------------------------------------------------------------------- *)
(* The code of the function and of its callees that the simulation steps     *)
(* through, as decoded for the simulation.                                   *)
(* ------------------------------------------------------------------------- *)


let S2N_RB2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_read_full_record"; "s2n_stuffer_rewind_read";
                         "s2n_connection_apply_error_blinding";
                         "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Helpers copied from s2n_read_full_record_codes_proof.ml (the lemmas and   *)
(* tactics of the proof of the statement of the codes file that this proof   *)
(* uses, with the prefix S2N_RB2C_ in place of S2N_RFC_).                    *)
(* ------------------------------------------------------------------------- *)


(* ------------------------------------------------------------------------- *)
(* Lemmas about words: the carry flag of a 32-bit subtraction, values of     *)
(* small words, zero and sign extensions, the CSEL of the smaller of two     *)
(* lengths, and subregions.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RB2C_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;


let S2N_RB2C_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;


(* Chains of zero extensions *)

let S2N_RB2C_WORD_ZX_ZX = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> word_zx(word_zx x:N word):P word = word_zx x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:M word` VAL_BOUND) THEN
  MATCH_MP_TAC(ARITH_RULE `a <= b ==> x < a ==> x < b`) THEN
  ASM_REWRITE_TAC[LE_EXP] THEN ARITH_TAC);;


let S2N_RB2C_ZX_CONV =
  SIMP_CONV[WORD_ZX_ZX; S2N_RB2C_WORD_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8;
            DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;


let S2N_RB2C_ZX16_64 = WORD_BLAST
 `word_zx(word_zx(x:int16):int32):int64 = word_zx x`;;


(* The csel of the smaller of a and the zero-extended length l *)

let S2N_RB2C_CSEL_LE = prove
 (`!a:int32 l:int16.
     val(word_zx l:int32) = val l /\ val l <= val a
     ==> (if ~(&(val a) - &(val l):int = &(val(word_sub a (word_zx l))) /\
              ~(val(word_sub a (word_zx l)) = 0))
          then a else word_zx l) = word_zx l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_sub a (word_zx l:int32)) = val a - val(l:int16)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC);;


let S2N_RB2C_CSEL_LT = prove
 (`!a:int32 l:int16.
     val(word_zx l:int32) = val l /\ val a < val l
     ==> (if ~(&(val a) - &(val l):int = &(val(word_sub a (word_zx l))) /\
              ~(val(word_sub a (word_zx l)) = 0))
          then a else word_zx l) = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&(val(a:int32)) - &(val(l:int16)):int =
                  &(val(word_sub a (word_zx l))))`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(INT_ARITH `x < y /\ &0 <= z ==> ~(x - y:int = z)`) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; INT_POS]);;


(* Subregions of a region and a pointer into a blob *)

let S2N_RB2C_NONOVERLAPPING_SUB = prove
 (`!(a:int64) m i n (x:int64) k.
     nonoverlapping (a,m) (x,k) /\ i + n <= m
     ==> nonoverlapping (word_add a (word i),n) (x,k) /\
         nonoverlapping (x,k) (word_add a (word i),n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[NONOVERLAPPING_SYM]
   `nonoverlapping (p:int64,n) (q,k) ==>
    nonoverlapping (p,n) (q,k) /\ nonoverlapping (q,k) (p,n)`) THEN
  MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`; `x:int64`; `k:num`] THEN
  ASM_REWRITE_TAC[CONTAINED_REFL] THEN
  REWRITE_TAC[contained] THEN CONTAINED_TAC);;


let S2N_RB2C_SUB_LIST_APPEND_RIGHT = prove
 (`!(l1:A list) l2 i n.
     SUB_LIST(LENGTH l1 + i,n) (APPEND l1 l2) = SUB_LIST(i,n) l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;


let S2N_RB2C_SUB_LIST_APPEND_LEFT = prove
 (`!(l:A list) m p q.
     p + q <= LENGTH l ==> SUB_LIST(p,q) (APPEND l m) = SUB_LIST(p,q) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND] THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THENL
   [INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC] THEN
    DISCH_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES; LE_SUC] THEN
    ASM_SIMP_TAC[]]);;


let S2N_RB2C_LENGTH_BYTELIST = prove
 (`!(a:int64) n s. LENGTH(read (memory :> bytelist(a,n)) s) = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;


let S2N_RB2C_BYTELIST_APPEND = prove
 (`!(a:int64) m n l1 l2 s.
     read (memory :> bytelist(a,m)) s = l1 /\
     read (memory :> bytelist(word_add a (word m),n)) s = l2
     ==> read (memory :> bytelist(a,m + n)) s = APPEND l1 l2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(l1:byte list) = m /\ LENGTH(l2:byte list) = n`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[S2N_RB2C_LENGTH_BYTELIST]; ALL_TAC] THEN
  MP_TAC(INST [`a:int64`,`pc:int64`; `read memory s`,`s:int64->byte`]
          (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; GSYM READ_COMPONENT_COMPOSE]);;


let S2N_RB2C_BYTELIST_SPLIT = prove
 (`!(a:int64) m n l s.
     read (memory :> bytelist(a,m + n)) s = l
     ==> read (memory :> bytelist(a,m)) s = SUB_LIST(0,m) l /\
         read (memory :> bytelist(word_add a (word m),n)) s =
         SUB_LIST(m,n) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`a:int64`; `m:num`; `n:num`;
                 `read (memory :> bytelist(a:int64,m)) s`;
                 `read (memory :> bytelist(word_add (a:int64) (word m),n)) s`;
                 `s:armstate`] S2N_RB2C_BYTELIST_APPEND) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `m:num`; `s:armstate`]
                S2N_RB2C_LENGTH_BYTELIST) THEN
  MP_TAC(ISPECL [`word_add (a:int64) (word m)`; `n:num`; `s:armstate`]
                S2N_RB2C_LENGTH_BYTELIST) THEN
  SPEC_TAC(`read (memory :> bytelist(word_add (a:int64) (word m),n)) s`,
           `l2:byte list`) THEN
  SPEC_TAC(`read (memory :> bytelist(a:int64,m)) s`,`l1:byte list`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THENL
   [SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH];
    MP_TAC(ISPECL [`l1:byte list`; `l2:byte list`; `0`;
                   `LENGTH(l2:byte list)`]
                  S2N_RB2C_SUB_LIST_APPEND_RIGHT) THEN
    REWRITE_TAC[ADD_CLAUSES; SUB_LIST_LENGTH] THEN SIMP_TAC[]]);;


let S2N_RB2C_PEER_SUB = prove
 (`!mode (p:int64) a b n (x:int64) k.
     a + n <= s2n_crypto_parameters_size /\
     b + n <= s2n_crypto_parameters_size /\
     nonoverlapping (p,s2n_crypto_parameters_size) (x,k)
     ==> nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode p a b,n) (x,k) /\
         nonoverlapping (x,k) (s2n_record_parse_peer_gcc13_O2 mode p a b,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  MATCH_MP_TAC S2N_RB2C_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `s2n_crypto_parameters_size:num` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;


let S2N_RB2C_PEER_ADD = prove
 (`!mode (p:int64) a b c.
     word_add (s2n_record_parse_peer_gcc13_O2 mode p a b) (word c) =
     s2n_record_parse_peer_gcc13_O2 mode p (a + c) (b + c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_rewind_read(stuffer, n) for a stuffer that is not NULL (as in *)
(* s2n_tls13_parse_record_type_proof.ml): after s2n_blob_validate, if the    *)
(* read cursor rc is below n it reports S2N_ERR_STUFFER_OUT_OF_DATA, and     *)
(* otherwise the read cursor becomes rc - n.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_RB2C_REWIND = prove
 (`!stuffer n rc pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word_sub stackpointer (word 48),48;
          tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_rewind_read) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = n /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val rc < val n then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word_sub rc n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 48),48)])`,
  let ex = S2N_RB2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k)]) in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int32`; `rc:int32`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `val(rc:int32) < val(n:int32)` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `n:int32` `x1:int64` THEN
  run THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_RB2C_CS; NOT_LE] THEN run THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]);;


(* ------------------------------------------------------------------------- *)
(* Tactics for the calls: S2N_RFC_AT t k is t at the state sk; S2N_RFC_SIM   *)
(* calls an image function by its theorem, S2N_RFC_NSIM by its theorem with  *)
(* the arguments named by the theorem's variables; S2N_RFC_CONTRACT_TAC lab  *)
(* args k calls by the contract labelled lab (args at the state of the call, *)
(* before the step k); S2N_RFC_COND_TAC splits on the condition of a         *)
(* conditional assumption left by a callee; S2N_RFC_WREG_TAC proves a fact   *)
(* about a W register from those about the X registers.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_RB2C_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;


let S2N_RB2C_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_RB2_EXEC, th);;


(* The postcondition of an EK variant (success ==> the code is as before,    *)
(* with the code abbreviated before the call) is resolved at the call, as    *)
(* its antecedent holds there and the next step would lose it                *)

let S2N_RB2C_EK_RESOLVE_TAC k =
  let errk = S2N_RB2C_AT `read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s` k in
  TRY(FIRST_X_ASSUM(fun th ->
        let c = concl th in
        if is_imp c && is_eq(rand c) && lhand(rand c) = errk then
          SUBGOAL_THEN (rand c) ASSUME_TAC THENL
           [MP_TAC th THEN ASM_REWRITE_TAC[]; ALL_TAC]
        else failwith "S2N_RFC_EK_RESOLVE_TAC"));;


let S2N_RB2C_WREG_TAC tm =
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC S2N_RB2C_ZX_CONV THEN
    REWRITE_TAC[WORD_ZX_0] THEN
    TRY(CONV_TAC WORD_REDUCE_CONV) THEN TRY(CONV_TAC WORD_RULE); ALL_TAC];;


(* ------------------------------------------------------------------------- *)
(* S2N_RFC_RUN_TAC stops: S2N_RUN_TAC of common.ml, stopping also at the     *)
(* offsets in stops (the calls of the error blinding, which the entry does). *)
(* ------------------------------------------------------------------------- *)

let S2N_RB2C_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RFC_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_RFC_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RFC_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) stops ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match (try pc_offset (value asl pcread s) with Failure _ -> None) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_RFC_RUN_TAC: TLS variable")
              | None -> failwith "S2N_RFC_RUN_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;


(* ------------------------------------------------------------------------- *)
(* The regions of the fields of the peer in p (the IV at ivp, the MAC state  *)
(* at mac, the sequence number at seqp and the AEAD context at key + 8) are  *)
(* disjoint from each region that p is disjoint from: S2N_RFC_PEER_FACTS_TAC *)
(* adds those facts for the nonoverlapping assumptions about p.              *)
(* ------------------------------------------------------------------------- *)

let S2N_RB2C_PEER_FACTS_TAC =
  let pp = `p:int64,952` in
  let fields =
   [`ivp:int64`,(`904`,`920`,`12`);
    `mac:int64`,(`40`,`472`,`432`);
    `seqp:int64`,(`936`,`944`,`8`);
    `word_add (key:int64) (word 8)`,(`16`,`32`,`8`)] in
  let peq (asl:(string*thm)list) x =
    snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && rand c = x &&
      (match strip_comb(lhand c) with
         (Const("s2n_record_parse_peer_gcc13_O2",_),_) -> true
       | _ -> false)) asl) in
  let le a n =
    EQT_ELIM(NUM_REDUCE_CONV
      (mk_binop `(<=):num->num->bool` (mk_binop `(+):num->num->num` a n)
                `952`)) in
  W(fun (asl,w) ->
    let regths = mapfilter (fun (_,th) ->
      let c = concl th in
      match strip_comb c with
        (Const("nonoverlapping",_),[l;r]) ->
          if l = pp then th
          else if r = pp then ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th
          else failwith ""
      | _ -> failwith "") asl in
    let one (x,(a,b,n)) =
      let eqth =
        match x with
          Comb(Comb(Const("word_add",_),key),_) ->
            let th = peq asl key in
            let th1 = AP_THM (AP_TERM `word_add:int64->int64->int64` th)
                        `word 8:int64` in
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_RB2C_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      MAP_EVERY (fun rth ->
        let r = rand(concl rth) in
        let th = SPECL [mode; `p:int64`; a; b; n; fst(dest_pair r);
                        snd(dest_pair r)] S2N_RB2C_PEER_SUB in
        let th1 = REWRITE_RULE[eqth] th in
        let th2 = MP th1 (CONJ (le a n) (CONJ (le b n) rth)) in
        STRIP_ASSUME_TAC th2) regths in
    MAP_EVERY one fields);;


(* The bytes of the view and after it in buffer_in, from those from its read *)
(* cursor brc (u, then the first m bytes received from l)                    *)

let S2N_RB2C_SUB_LIST_PREFIX = prove
 (`!(u:A list) l m p q.
     p + q <= LENGTH u + m /\ m <= LENGTH l
     ==> SUB_LIST(p,q) (APPEND u (SUB_LIST(0,m) l)) =
         SUB_LIST(p,q) (APPEND u l)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
   [GSYM(ISPECL [`l:A list`; `m:num`] SUB_LIST_TOPSPLIT)] THEN
  REWRITE_TAC[APPEND_ASSOC] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_RB2C_SUB_LIST_APPEND_LEFT THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
  ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN m n = m`]);;


let S2N_RB2C_VIEW_BYTES = prove
 (`!(bdata:int64) brc len n u (l:byte list) m s.
     read (memory :> bytelist(word_add bdata (word brc),n)) s =
     APPEND u (SUB_LIST(0,m) l) /\
     len <= n /\ m <= LENGTH l
     ==> read (memory :> bytelist(word_add bdata (word brc),len)) s =
         SUB_LIST(0,len) (APPEND u l) /\
         read (memory :> bytelist(word_add bdata (word(brc + len)),n - len))
              s =
         SUB_LIST(len,n - len) (APPEND u l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n = LENGTH(u:byte list) + m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:byte list->num` o
                  check (is_eq o concl)) THEN
    REWRITE_TAC[S2N_RB2C_LENGTH_BYTELIST; LENGTH_APPEND; LENGTH_SUB_LIST;
                SUB_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN m n = m`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`word_add (bdata:int64) (word brc)`; `len:num`;
                 `n - len:num`; `APPEND (u:byte list) (SUB_LIST(0,m) l)`;
                 `s:armstate`] S2N_RB2C_BYTELIST_SPLIT) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `len + n - len:num = n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC S2N_RB2C_SUB_LIST_PREFIX THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The tactics of the proofs of the heap statement of s2n_read_full_record   *)
(* that this proof uses: the calls of the callees that change the state of   *)
(* the allocator, the snapshots of the live blocks and the frames (prefix    *)
(* S2N_RB2H_).                                                               *)
(* ------------------------------------------------------------------------- *)


let S2N_RB2H_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;


let S2N_RB2H_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_RB2H_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;


let S2N_RB2H_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_RB2H_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;


let S2N_RB2H_STACK_BOUND = prove
 (`!(sp:int64) sk k a n.
     nonoverlapping (word_sub sp (word sk),sk + k) (a,n) /\ ~(n = 0)
     ==> sk + k <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `sk + k = 0` THEN
  ASM_REWRITE_TAC[LE_0] THEN
  MP_TAC(ISPECL [`2 EXP 64`; `val(word_sub sp (word sk):int64)`;
                 `sk + k:num`; `val(a:int64)`; `n:num`]
                NONOVERLAPPING_IMP_SMALL_2) THEN
  ASM_REWRITE_TAC[GSYM DIMINDEX_64; GSYM nonoverlapping] THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;


(* word_sub (word_add x (word c)) (word(y + k)) for numerals c >= k, as      *)
(* word_sub (word_add x (word(c - k))) (word y) or word_sub x (word y)       *)

let S2N_RB2H_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;


let S2N_RB2H_ALL_FILTER = prove
 (`!(P:A->bool) Q l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; FILTER] THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[ALL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;


(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_RB2H_SNAPSHOT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hr = el 2 (snd(strip_comb(concl model_th)))
    and lv = el 3 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lth =
      if is_comb blocks && rator blocks = lv &&
         rand blocks = rand(rator(concl hth))
      then [CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth))]
      else
        (match blocks with
           Comb(Comb(Const("FILTER",_),q),l) ->
             (try
                let cth =
                  if is_comb l && rator l = lv &&
                     rand l = rand(rator(concl hth))
                  then CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE
                                  (CONJ model_th hth))
                  else snd(find (fun (_,th) -> match concl th with
                    Comb(Comb(Const("ALL",_),
                              Abs(b,Comb(Comb(Const("EX",_),
                                Comb(Const("contained",_),b')),_))),l') ->
                      b' = b && l' = l
                  | _ -> false) asl) in
                [MP (ISPECL [rand(rator(concl cth)); q; l]
                       S2N_RB2H_ALL_FILTER) cth]
              with Failure _ -> [])
         | _ -> []) in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;


(* The conditions of the theorem of a callee                                 *)

let S2N_RB2H_SIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;


(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_RB2H_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_RB2H_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_RB2H_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_RB2H_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_RB2H_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;


(* Frames: a copy of the tactics of alloc_call.ml that show that a range is  *)
(* contained in a region of the frame, with ALLOC_CONTAINED_TAC extended to  *)
(* an address that is the sum of the base of the region and a symbolic       *)
(* offset (word_add b0 (word(c + e)) in the region at word_add b0 (word c))  *)

let S2N_RB2H_CONTAINED_TAC =
  let plus = `(+):num->num->num` in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t =
          if a = b then `0` else
          match a with
            Comb(Comb(Const("word_add",_),b'),Comb(Const("word",_),j))
              when b' = b -> j
          | Comb(Comb(Const("word_add",_),b0),
                 Comb(Const("word",_),Comb(Comb(Const("+",_),c'),e)))
              when (match b with
                      Comb(Comb(Const("word_add",_),b0'),
                           Comb(Const("word",_),c)) ->
                        b0' = b0 && is_numeral c && c' = c
                    | _ -> false) -> e
          | _ ->
            let sp,wsk = (match b with
                Comb(Comb(Const("word_sub",_),sp),wsk) -> sp,wsk
              | _ -> failwith "S2N_RFH_CONTAINED_TAC") in
            let sk = rand wsk in
            match a with
              _ when a = sp -> sk
            | Comb(Comb(Const("word_add",_),sp'),Comb(Const("word",_),j))
                when sp' = sp -> mk_binop plus sk j
            | Comb(Comb(Const("word_sub",_),
                        Comb(Comb(Const("word_add",_),sp'),
                             Comb(Const("word",_),j))),wsk')
                when sp' = sp && wsk' = wsk -> j
            | _ -> failwith "S2N_RFH_CONTAINED_TAC" in
        let nty = hd(snd(dest_type(type_of a))) in
        let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                              mk_comb(mk_const("word",[nty,`:N`]),t)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [t; t] (INST_TYPE [nty,`:N`] VAL_WORD_LE))) THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num`))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_RFH_CONTAINED_TAC");;


let S2N_RB2H_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_RB2H_CONTAINED_TAC in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;


let S2N_RB2H_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_RB2H_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;


let S2N_RB2H_FINAL_STATE_TAC sv =
  S2N_RB2H_IDEMPOT_TAC THEN
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_RB2H_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;


(* The snapshot gives ALL P l; the goal may want ALL P (FILTER Q l): add   *)
(* the instances of S2N_RFH_ALL_FILTER that the goal wants                  *)

let S2N_RB2H_FILTER_FACTS_TAC =
  W(fun (asl,w) ->
    let is_allfilter t =
      match t with
        Comb(Comb(Const("ALL",_),_),Comb(Comb(Const("FILTER",_),_),_)) -> true
      | _ -> false in
    let fts = find_terms is_allfilter w in
    MAP_EVERY (fun t ->
      let p = rand(rator t) and fl = rand t in
      let q = rand(rator fl) and l = rand fl in
      let want = mk_comb(mk_comb(rator(rator t),p),l) in
      match (try Some(snd(find (fun (_,th) -> aconv (concl th) want) asl))
             with Failure _ -> None) with
        Some th -> ASSUME_TAC(MP (ISPECL [p;q;l] S2N_RB2H_ALL_FILTER) th)
      | None -> ALL_TAC) fts);;


(* The fields of the parameters p that the code reads or writes (the keys,  *)
(* the sequence number, the MAC state) are apart from the regions of the    *)
(* allocator, if p is: the calls carry the facts about them only if they    *)
(* can show that                                                            *)

let S2N_RB2H_ALL_PEER = prove
 (`!mode (p:int64) a b n (regions:(int64#num)list).
     a + n <= s2n_crypto_parameters_size /\
     b + n <= s2n_crypto_parameters_size /\
     ALL (nonoverlapping (p,s2n_crypto_parameters_size)) regions
     ==> ALL (nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode p a b,n))
             regions`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int64`; `k:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x:int64,k:num)` o
    REWRITE_RULE[GSYM ALL_MEM] o
    check (fun th -> can (term_match []
      `ALL (nonoverlapping (p:int64,s2n_crypto_parameters_size)) regions`)
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`mode:int32`; `p:int64`; `a:num`; `b:num`; `n:num`; `x:int64`;
                `k:num`] S2N_RB2C_PEER_SUB) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;


let S2N_RB2H_PEER_ALL_TAC =
  let pp = `p:int64,952` in
  let fields =
   [`ivp:int64`,(`904`,`920`,`12`);
    `mac:int64`,(`40`,`472`,`432`);
    `seqp:int64`,(`936`,`944`,`8`);
    `word_add (key:int64) (word 8)`,(`16`,`32`,`8`)] in
  let peq (asl:(string*thm)list) x =
    snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && rand c = x &&
      (match strip_comb(lhand c) with
         (Const("s2n_record_parse_peer_gcc13_O2",_),_) -> true
       | _ -> false)) asl) in
  let le a n =
    EQT_ELIM(NUM_REDUCE_CONV
      (mk_binop `(<=):num->num->bool` (mk_binop `(+):num->num->num` a n)
                `952`)) in
  W(fun (asl,w) ->
    let allp = snd(find (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),l)),r) ->
          l = pp && type_of r = `:(int64#num)list` &&
          (match r with Var _ -> true | _ -> false)
      | _ -> false) asl) in
    let regs = rand(concl allp) in
    let one (x,(a,b,n)) =
      let eqth =
        match x with
          Comb(Comb(Const("word_add",_),key),_) ->
            let th = peq asl key in
            let th1 = AP_THM (AP_TERM `word_add:int64->int64->int64` th)
                        `word 8:int64` in
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_RB2C_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      let th = SPECL [mode; `p:int64`; a; b; n; regs] S2N_RB2H_ALL_PEER in
      let th1 = REWRITE_RULE[eqth] th in
      ASSUME_TAC(MP th1 (CONJ (le a n) (CONJ (le b n) allp))) in
    MAP_EVERY one fields);;


(* The corollary of the heap theorem of s2n_recv_buffer_in in which the     *)
(* cursors after the shift and its test (brc1, bwc1, sh) are existential    *)
(* in the postcondition: variables of the proof of a caller                 *)

let S2N_RB2H_ENS_WEAK = prove
 (`!(step:A->A->bool) P (Q:A->bool) (Q':A->bool) C.
     (!s. Q s ==> Q' s) ==> ensures step P Q C ==> ensures step P Q' C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[]);;


(* The callee statement with its window skh + 192 + cbw written as sw + 448 *)
(* for a variable sw with skh + cbw = sw + 256 (the stack region of the *)
(* statements of the proofs has the window variable sw) *)

let S2N_RB2H_RBI_SW =
  let th = S2N_RECV_BUFFER_IN_HEAP_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs,bod = strip_forall(concl th) in
  let hyp,ens = dest_imp bod in
  let win = rfc_map (fun t -> t = `skh + 192 + cbw`) (fun _ -> `sw + 448`) in
  let stmt = list_mk_forall(vs @ [`sw:num`],
    mk_imp(mk_conj(win hyp,`skh + cbw = sw + 256`),win ens)) in
  prove(stmt,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun hth ->
      let h,e = CONJ_PAIR hth in
      let weq = MP (ARITH_RULE `skh + cbw = sw + 256
                                ==> skh + 192 + cbw = sw + 448`) e in
      ACCEPT_TAC(MP (REWRITE_RULE[weq] (SPEC_ALL th)) h)));;


let S2N_RB2H_RBI_EX =
  let th = S2N_RB2H_RBI_SW in
  let vs,bod = strip_forall(concl th) in
  let hyp,ens = dest_imp bod in
  let hcs = conjuncts hyp in
  let is_def v t = is_eq t && lhand t = v in
  let shc = find (is_def `sh:bool`) hcs
  and brcc = find (is_def `brc1:int32`) hcs
  and bwcc = find (is_def `bwc1:int32`) hcs in
  let hcs' = filter (fun t -> t <> shc && t <> brcc && t <> bwcc) hcs in
  let form = rand shc in
  let sub t = vsubst [form,`sh:bool`] t in
  let brct = sub (rand brcc) and bwct = sub (rand bwcc) in
  let c,args = strip_comb ens in
  let q = el 2 args in
  let s,qb = dest_abs q in
  let qb' = list_mk_exists([`brc1:int32`;`bwc1:int32`;`sh:bool`],
             list_mk_conj [shc; brcc; bwcc; qb]) in
  let q' = mk_abs(s,qb') in
  let ens' = list_mk_comb(c,[el 0 args; el 1 args; q'; el 3 args]) in
  let vs' = filter (fun v -> not(mem v [`brc1:int32`;`bwc1:int32`;`sh:bool`]))
            vs in
  let stmt = list_mk_forall(vs',mk_imp(list_mk_conj hcs',ens')) in
  let insts = map (fun v ->
      if v = `brc1:int32` then brct else if v = `bwc1:int32` then bwct
      else if v = `sh:bool` then form else v) vs in
  prove(stmt,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL insts th) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC S2N_RB2H_ENS_WEAK THEN
    X_GEN_TAC `s:armstate` THEN BETA_TAC THEN DISCH_TAC THEN
    EXISTS_TAC brct THEN EXISTS_TAC bwct THEN EXISTS_TAC form THEN
    ASM_REWRITE_TAC[]);;


let S2N_RB2H_FLIP_TAC v =
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = v then ASSUME_TAC(SYM th)
    else failwith "S2N_RFH_FLIP_TAC");;


(* The proof of the prefix *)

let S2N_RB2H_PFX_PREP1_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4624):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sw + 4624 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RB2H_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  S2N_RB2C_PEER_FACTS_TAC THEN S2N_RB2H_PEER_ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The tactics of the fragment: the facts at the entry, the calls of         *)
(* s2n_stuffer_rewind_read and s2n_recv_buffer_in, and the tail as a heap    *)
(* callee.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RB2H_TAIL_BASE = S2N_RFV_TAIL;;

let s2n_rb2_norm_str s = String.concat " " (List.filter (fun x -> x <> "")
  (String.split_on_char ' ' (String.concat " " (String.split_on_char '\n'
  s))));;

let s2n_rb2_contains s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i+1)) in go 0;;


(* A copy of SUBSUMED_MAYCHANGE_TAC (relational.ml) whose leaves use the    *)
(* containment tactic of this proof (offsets that are not numerals)        *)

let S2N_RB2H_SUBSUMED_MAYCHANGE_TAC =
  let lemma_step = prove
   (`(D ,, D = D ==> C1 subsumed D) /\
     (D ,, D = D ==> C2 subsumed D)
     ==> (D ,, D = D ==> (C1 ,, C2) subsumed D)`,
    MESON_TAC[SUBSUMED_FOR_SEQ])
  and lemma_start = prove
   (`D ,, D = D /\
     (D ,, D = D ==> C1 subsumed D) /\
     (D ,, D = D ==> C2 subsumed D)
    ==> (C1 ,, C2) subsumed D`,
    MESON_TAC[SUBSUMED_FOR_SEQ]) in
  let rec tac gl =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; SUBSUMED_ID_MAYCHANGE_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [SUBSUMED_ID_MAYCHANGE_TAC; tac]) ORELSE
    S2N_RB2H_SUBSUMED_LEAF_TAC) gl in
  MATCH_ACCEPT_TAC SUBSUMED_TRIVIAL ORELSE (
  CONV_TAC(BINOP_CONV MAYCHANGE_CANON_CONV) THEN
  TRY(MATCH_MP_TAC lemma_start THEN CONJ_TAC THENL
       [MAYCHANGE_IDEMPOT_TAC THEN NO_TAC; CONJ_TAC] THEN
      REPEAT(MATCH_MP_TAC lemma_step THEN CONJ_TAC) THEN
      DISCH_THEN(K ALL_TAC)) THEN
  ((POP_ASSUM_LIST(K ALL_TAC) THEN tac) ORELSE tac));;


(* BODY2: the introduction (the hypotheses are kept as they are: a           *)
(* disjunction among them must not split the goal) and the facts about the   *)
(* words                                                                     *)

let S2N_RB2H_B2_INTRO_TAC =
  REPEAT GEN_TAC THEN
  SPEC_TAC(`stackpointer:int64`,`stackpointer:int64`) THEN
  WORD_FORALL_OFFSET_TAC 4624 THEN X_GEN_TAC `stackpointer:int64` THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  S2N_RB2H_PFX_PREP1_TAC;;


let S2N_RB2H_B2_FACTS_TAC =
  SUBGOAL_THEN
   `val(word_zx(len:int16):int64) = val len /\
    val(word_zx(len:int16):int32) = val len /\
    val(len:int16) < 2 EXP 32 /\
    val(bd:int64) + val(bsz:int32) <= 2 EXP 64 /\
    val(bwc:int32) <= val bsz /\
    val(word_sub (iw:int32) ir) = val iw - val ir /\
    ~(word_add conn (word 1672):int64 = word 0) /\
    ~(val(conn:int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
    MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
    DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(len:int16) < 2 EXP 16` THEN
      ARITH_TAC;
      MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(len:int16) < 2 EXP 16` THEN
      ARITH_TAC;
      UNDISCH_TAC `val(len:int16) < 2 EXP 16` THEN ARITH_TAC;
      UNDISCH_TAC `val(bd:int64) + val(bsz:int32) < 2 EXP 64` THEN ARITH_TAC;
      UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
      UNDISCH_TAC `val(bhwm:int32) <= val(bsz:int32)` THEN ARITH_TAC;
      REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
      UNDISCH_TAC `val(ir:int32) <= val(iw:int32)` THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ARITH_TAC;
      REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `val(conn:int64) + 1672 < 18446744073709551616`
      ASSUME_TAC THENL
       [UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
        ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC];
      ASM_REWRITE_TAC[VAL_EQ_0]];
    ALL_TAC];;


(* The block (bd, val ball) of buffer_in is disjoint from what is disjoint *)
(* from all the regions of the allocator, at the state sv                  *)

let S2N_RB2H_BLOCK_NONOV2 = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H) s
    (bd:int64) (n:num) (xa:int64) (xn:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     MEM (bd,n) (live h) /\
     ALL (nonoverlapping (xa,xn)) regions
     ==> nonoverlapping (bd,n) (xa,xn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ
    (ASSUME `allocator_model regions align (heap_repr:H->armstate->bool)
              live alloc free`)
    (ASSUME `(heap_repr:H->armstate->bool) (h:H) s`))) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(bd:int64,n:num)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]);;


let S2N_RB2H_B2_BLOCK_FACTS_TAC sv =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = mk_comb(`(heap_repr:H->armstate->bool)
      (h:H)`,sv)) in
    let mem = find_th (fun c -> c = `MEM (bd:int64,val(ball:int32)) (live
      (h:H))`) in
    let regs = el 0 (snd(strip_comb(concl model))) in
    let facts = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),
                                      Comb(Comb(Const(",",_),_),_))),r) ->
          r = regs
      | _ -> false) asl in
    let lem = SPECL [el 0 (snd(strip_comb(concl model)));
                     el 1 (snd(strip_comb(concl model)));
                     el 2 (snd(strip_comb(concl model)));
                     el 3 (snd(strip_comb(concl model)));
                     el 4 (snd(strip_comb(concl model)));
                     el 5 (snd(strip_comb(concl model)));
                     `h:H`; sv; `bd:int64`; `val(ball:int32)`]
                    S2N_RB2H_BLOCK_NONOV2 in
    MAP_EVERY (fun (_,fth) ->
      let a,n = dest_pair(rand(rand(rator(concl fth)))) in
      let th = SPECL [a;n] lem in
      ASSUME_TAC(MP th (CONJ model (CONJ hr (CONJ mem fth)))))
     facts);;


(* BODY2: the start (the registers, the state, the snapshot of the heap and *)
(* the facts of the block) and the calls                                    *)

let S2N_RB2H_B2_REWIND_TAC k =
  S2N_RB2C_WREG_TAC (S2N_RB2C_AT `read W1 s = word_sub (iw:int32) ir` (k-1))
    THEN
  S2N_RB2C_SIM S2N_RB2C_REWIND
   [`word_add conn (word 1672):int64`; `word_sub (iw:int32) ir`; `brc:int32`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;


let S2N_RB2H_B2_RUN1_TAC =
  let ex = S2N_RB2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RB2C_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_rewind_read", S2N_RB2H_B2_REWIND_TAC])
   [layout "s2n_recv_buffer_in"];;


let S2N_RB2H_B2_PRE_TAC =
  S2N_RB2H_B2_INTRO_TAC THEN S2N_RB2H_B2_FACTS_TAC THEN
  S2N_RB2H_FLIP_TAC `ucnt:num` THEN
  SUBGOAL_THEN `~(val(brc:int32) < val(iw:int32) - val(ir:int32))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `val(iw:int32) - val(ir:int32) <= val(brc:int32)` THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_sub (brc:int32) (word_sub (iw:int32) ir)) =
    val brc - (val iw - val ir)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`brc:int32`; `word_sub (iw:int32) ir`]
                  VAL_WORD_SUB_CASES) THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      if concl th = `val(word_sub (iw:int32) ir) = val iw - val ir`
      then REWRITE_TAC[th] else failwith "F1") THEN
    UNDISCH_TAC `val(iw:int32) - val(ir:int32) <= val(brc:int32)` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(bwc:int32) - (val(brc:int32) - (val(iw:int32) - val(ir:int32))) =
    ucnt` ASSUME_TAC THENL
   [UNDISCH_TAC `val(bwc:int32) - val(brc:int32) + val(iw:int32) -
                 val(ir:int32) = ucnt` THEN
    UNDISCH_TAC `val(iw:int32) - val(ir:int32) <= val(brc:int32)` THEN
    UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(brc:int32) - (val(iw:int32) - val(ir:int32)) <= val(bwc:int32)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_sub (bwc:int32) (word_sub (brc:int32) (word_sub (iw:int32) ir))) =
    ucnt` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`bwc:int32`; `word_sub (brc:int32) (word_sub (iw:int32)
     ir)`]
                  VAL_WORD_SUB_CASES) THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      if concl th = `val(word_sub (brc:int32) (word_sub (iw:int32) ir)) =
                     val brc - (val iw - val ir)`
      then REWRITE_TAC[th] else failwith "F3") THEN
    UNDISCH_TAC `val(bwc:int32) - (val(brc:int32) - (val(iw:int32) -
                 val(ir:int32))) = ucnt` THEN
    UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) <=
                 val(bwc:int32)` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_RB2C_PEER_FACTS_TAC;;


let S2N_RB2H_B2_LS_TAC =
  RULE_ASSUM_TAC(fun t ->
    match concl t with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const("PC",_)),_)),_)
        -> CONV_RULE(RAND_CONV S2N_RB2C_ZX_CONV) t
    | _ -> t) THEN
  SUBGOAL_THEN
   `~(val(len:int16) = 0)
    ==> val(iw:int32) - val(ir:int32) < val len /\
        val(word_sub (word_zx(len:int16):int32) (word_sub iw ir)) =
        val len - (val iw - val ir)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `val(iw:int32) - val(ir:int32) < val(len:int16)` ASSUME_TAC
    THENL
     [UNDISCH_TAC `val(iw:int32) - val(ir:int32) = 0 \/
                   val iw - val ir < val(len:int16)` THEN
      UNDISCH_TAC `~(val(len:int16) = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `val(iw:int32) - val(ir:int32) < val(len:int16)` THEN
    UNDISCH_TAC `~(val(iw:int32) - val(ir:int32) <= val(len:int16))` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(if ~(val(len:int16) = 0)
     then (&(val len):int) - &(val(iw:int32) - val(ir:int32)) =
          &(val(word_sub (word_zx(len:int16):int32) (word_sub iw ir)))
     else true) /\
    ~(if ~(val len = 0)
      then val(word_sub (word_zx(len:int16):int32) (word_sub (iw:int32) ir)) =
           0
      else false)` ASSUME_TAC THENL
   [ASM_CASES_TAC `val(len:int16) = 0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(val(len:int16) = 0)`
      then STRIP_ASSUME_TAC(MP th (ASSUME `~(val(len:int16) = 0)`))
      else failwith "ls") THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_SUB THEN
      UNDISCH_TAC `val(iw:int32) - val(ir:int32) < val(len:int16)` THEN
      ARITH_TAC;
      UNDISCH_TAC `val(iw:int32) - val(ir:int32) < val(len:int16)` THEN
      ARITH_TAC];
    ALL_TAC] THEN
  S2N_PC_TAC[WORD_SUB_0];;


let S2N_RB2H_B2_RBI_ARGS =
  [`conn:int64`; `word_zx(len:int16):int64`; `bd:int64`; `bsz:int32`;
   `word_sub (brc:int32) (word_sub (iw:int32) (ir:int32))`;
   `bwc:int32`; `bhwm:int32`; `bfl:byte`; `ball:int32`; `bg:byte`;
   `ubb:byte list`; `cfl:int32`; `recvf:int64`; `ctx:int64`; `wb:int64`;
   `rcl:int32`; `st:num`; `bd:int64`; `bsz:int32`;
   `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
   `cont:int64#num->num`; `pb:int64`; `h1:H`; `fm:int64`; `ff:int64`;
   `msf:int64`; `mmf:int64`; `skh:num`; `pc:num`; `read X30 s`;
   `read SP s`; `tga:int64`; `errf:int64`; `eloc:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`; `io:int64`; `iol:num`;
   `inp:num->byte list`; `intr:num->num`; `outp:num->byte list`;
   `fair:bool`; `cbw:num`; `sw:num`];;


let S2N_RB2H_B2_F3_TAC =
  SUBGOAL_THEN
   `val(word_sub (bwc:int32) (word_sub (brc:int32) (word_sub (iw:int32) ir))) =
    ucnt` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`bwc:int32`; `word_sub (brc:int32) (word_sub (iw:int32)
     ir)`]
                  VAL_WORD_SUB_CASES) THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      if concl th = `val(word_sub (brc:int32) (word_sub (iw:int32) ir)) =
                     val brc - (val iw - val ir)`
      then REWRITE_TAC[th] else failwith "F3") THEN
    UNDISCH_TAC `val(bwc:int32) - (val(brc:int32) - (val(iw:int32) -
                 val(ir:int32))) = ucnt` THEN
    UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) <=
                 val(bwc:int32)` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC];;


(* The region (bd + off, n) inside the block (bd, val ball): it is disjoint  *)
(* from each region from which the block is (the facts are added for every  *)
(* assumption nonoverlapping (bd,val ball) (xa,xk)), given off + n <= ball *)

let S2N_RB2H_B2_SUBVIEW_TAC off n bound_tac =
  W(fun (asl,w) ->
    let blk = `(bd:int64,val(ball:int32))` in
    let facts = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),Comb(Comb(Const(",",_),_),_))
          -> a = blk
      | _ -> false) asl in
    let bound = mk_binop `(<=):num->num->bool` (mk_binop `(+):num->num->num`
      off n)
                         `val(ball:int32)` in
    SUBGOAL_THEN bound ASSUME_TAC THENL
     [bound_tac; ALL_TAC] THEN
    W(fun (asl',_) ->
      let bth = snd(find (fun (_,th) -> concl th = bound) asl') in
      MAP_EVERY (fun (_,fth) ->
        let x,k = dest_pair(rand(concl fth)) in
        let th = SPECL [`bd:int64`; `val(ball:int32)`; off; n; x; k]
                       S2N_RB2C_NONOVERLAPPING_SUB in
        let th1 = MP th (CONJ fth bth) in
        STRIP_ASSUME_TAC th1) facts));;


let S2N_RB2H_B2_PRE2_TAC =
  S2N_RB2H_B2_PRE_TAC THEN S2N_RB2H_B2_F3_TAC;;


let S2N_RB2H_B2_RUN2_TAC =
  let ex = S2N_RB2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RB2C_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)])
   [layout "s2n_recv_in_init"];;


let S2N_RB2H_B2_RUN3_TAC =
  let ex = S2N_RB2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RB2C_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)])
   [513888; 514296];;


(* The tail with its frame weakened to the block (bl,bn) of buffer_in, which *)
(* holds the view (bl + off,len), and with the bytes that follow the view in *)
(* the block, (bl + (off + len),n2), kept: they are apart from the regions   *)
(* that the tail writes                                                      *)

let S2N_RB2H_TAIL_PRESERVE_TAC =
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,num)component) R1 R2.
         (!s s'. R1 s s' ==> read c s' = read c s) /\
         (!s s'. R2 s s' ==> read c s' = read c s)
         ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
      REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac;;


let S2N_RB2H_ADJ_NONOV = prove
 (`!(b:int64) i n m bn.
     val b + bn <= 2 EXP 64 /\ i + n + m <= bn
     ==> nonoverlapping (word_add b (word(i + n)),m) (word_add b (word i),n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NONOVERLAPPING_QFREE; DIMINDEX_64] THEN
  SUBGOAL_THEN
   `word_sub (word_add (b:int64) (word(i + n))) (word_add b (word i)) =
    word n`
  SUBST1_TAC THENL [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC]
    THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `val(b:int64) + bn <= 2 EXP 64` THEN
    UNDISCH_TAC `i + n + m <= bn` THEN UNDISCH_TAC `0 < m` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  UNDISCH_TAC `val(b:int64) + bn <= 2 EXP 64` THEN
  UNDISCH_TAC `i + n + m <= bn` THEN ARITH_TAC);;


let S2N_RB2H_TAIL_WR =
  let tail_th = S2N_RB2H_TAIL_BASE in
  let vs,body = strip_forall(concl tail_th) in
  let pd = `pd:int64` in
  let pd' = `word_add (bl:int64) (word off)` in
  let sub = vsubst [pd',pd] in
  let p,ens = dest_imp body in
  let c = sub (rand ens) in
  let c' = rfc_map
   (fun t -> t = `memory :> bytes(word_add (bl:int64) (word off),
                                  val(len:int16))`)
   (fun _ -> `memory :> bytes(bl:int64,bn:num)`) c in
  let c0,args = strip_comb (sub ens) in
  let s0,preb = dest_abs(el 1 args) and s1,postb = dest_abs(el 2 args) in
  let fact s = vsubst [s,`s:armstate`]
   `read (memory :> bytelist(word_add (bl:int64) (word(off + val(len:int16))),
                             n2)) s = (r:byte list)` in
  let pre' = mk_abs(s0,mk_conj(preb,fact s0))
  and post' = mk_abs(s1,mk_conj(postb,fact s1)) in
  let ens' = list_mk_comb(c0,[el 0 args; pre'; post'; c']) in
  let extras =
   `val(bl:int64) + b0 <= 2 EXP 64 /\ b0 <= bn /\
    off + val(len:int16) + n2 <= b0 /\ LENGTH(r:byte list) = n2 /\
    nonoverlapping (word_add bl (word(off + val len)),n2)
                   (word_sub (stackpointer:int64) (word 4624),4624) /\
    nonoverlapping (word_add bl (word(off + val len)),n2)
                   (tlsb:int64,libs2n_tls_size) /\
    nonoverlapping (word_add bl (word(off + val len)),n2)
                   (conn:int64,s2n_connection_size) /\
    nonoverlapping (word_add bl (word(off + val len)),n2) (seqp:int64,8) /\
    nonoverlapping (word_add bl (word(off + val len)),n2) (mac:int64,432) /\
    nonoverlapping (word_add bl (word(off + val len)),n2) (ka:int64,kl) /\
    nonoverlapping (word_add bl (word(off + val len)),n2) (rt:int64,1)` in
  let vs' = filter (fun v -> v <> pd) vs @
            [`bl:int64`; `bn:num`; `off:num`; `n2:num`; `r:byte list`;
             `b0:num`] in
  let stmt = list_mk_forall(vs',mk_imp(mk_conj(sub p,extras),ens')) in
  let jtm = `\s:armstate. read (memory :> bytelist(word_add (bl:int64)
               (word(off + val(len:int16))),n2)) s = (r:byte list)` in
  let sv = `s:armstate` and sv' = `s':armstate` in
  let aa = `word_add (bl:int64) (word(off + val(len:int16)))` in
  let rd t s = mk_comb(mk_comb(`read:(armstate,num)component->armstate->num`,
                               t),s) in
  let comp = `memory :> bytes(word_add (bl:int64) (word(off + val(len:int16))),
                              n2)` in
  let pres = mk_forall(sv,mk_forall(sv',
    mk_imp(list_mk_comb(c,[sv;sv']),mk_eq(rd comp sv',rd comp sv)))) in
  prove(stmt,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let pth,eth = CONJ_PAIR th in
      MAP_EVERY ASSUME_TAC (CONJUNCTS eth) THEN
      SUBGOAL_THEN `off + val(len:int16) <= bn` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`bl:int64`; `off:num`; `val(len:int16)`; `n2:num`;
                    `b0:num`] S2N_RB2H_ADJ_NONOV) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN pres ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN SPEC_TAC(`s':armstate`,`s':armstate`) THEN
        SPEC_TAC(`s:armstate`,`s:armstate`) THEN
        S2N_RB2H_TAIL_PRESERVE_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC c THEN
      CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_RB2H_SUBSUMED_MAYCHANGE_TAC;
        MP_TAC(ISPECL [`arm`; el 1 args; el 2 args; c; jtm]
                      ENSURES_FRAME_INVARIANT) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
            REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
            FIRST_X_ASSUM(MP_TAC o SPECL [`s:armstate`; `s':armstate`] o
              check (fun th -> concl th = pres)) THEN
            ASM_REWRITE_TAC[];
            ACCEPT_TAC(MP (SPECL (map (fun v -> if v = pd then pd' else v) vs)
                                 tail_th) pth)];
          ALL_TAC] THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN DISCH_THEN ACCEPT_TAC]));;


(* a non-NULL view at an offset of the block *)

let S2N_RB2H_NONNULL = prove
 (`!(bd:int64) off n.
     ~(bd = word 0) /\ val bd + n < 2 EXP 64 /\ off <= n
     ==> ~(word_add bd (word off) = word 0) /\
         val(word_add bd (word off)) = val bd + off`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add (bd:int64) (word off)) = val bd + off`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `off MOD 2 EXP 64 = off` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;


let s2n_rb2h_args th alist =
  let vs = fst(strip_forall(concl th)) in
  map (fun v -> try assoc (fst(dest_var v)) alist with Failure _ -> v) vs;;


(* BODY2: the words of the cipher that the tail reads. When the cipher is   *)
(* not the null cipher, the precondition has them as an implication about   *)
(* the initial state, which the heap calls drop: they are named by ghosts   *)
(* (plain facts, which the calls carry, and the implication in pure form),  *)
(* and the implication about a later state is made again before the tail   *)

let S2N_RB2H_CIPHER_NAME_TAC =
  ABBREV_TAC `cw:int32 = read (memory :> bytes32 c) s0` THEN
  ABBREV_TAC `ciw:byte = read (memory :> bytes8(word_add (c:int64)
      (word s2n_cipher__io__aead__fixed_iv_size))) s0` THEN
  ABBREV_TAC `crw:byte = read (memory :> bytes8(word_add (c:int64)
      (word s2n_cipher__io__aead__record_iv_size))) s0` THEN
  ABBREV_TAC `ctw:byte = read (memory :> bytes8(word_add (c:int64)
      (word s2n_cipher__io__aead__tag_size))) s0` THEN
  ABBREV_TAC `cdw:int64 = read (memory :> bytes64(word_add (c:int64)
      (word s2n_cipher__io__aead__decrypt))) s0`;;


let S2N_RB2H_CIPHER_RESTORE_TAC sv =
  let s = mk_var(sv,`:armstate`) in
  let at t = vsubst [s,`s:armstate`] t in
  let nn = `~(c:int64 = word(pc + data_s2n_null_cipher))` in
  SUBGOAL_THEN
   (at `~(c:int64 = word(pc + data_s2n_null_cipher))
        ==> read (memory :> bytes32 c) s = word 2 /\
            read (memory :> bytes8(word_add c
              (word s2n_cipher__io__aead__fixed_iv_size))) s = word 12 /\
            read (memory :> bytes8(word_add c
              (word s2n_cipher__io__aead__record_iv_size))) s = word 0 /\
            read (memory :> bytes8(word_add c
              (word s2n_cipher__io__aead__tag_size))) s = word 16 /\
            read (memory :> bytes64(word_add c
              (word s2n_cipher__io__aead__decrypt))) s = decf`)
   ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = nn &&
         can (find_term ((=) `cw:int32`)) (concl th)
      then STRIP_ASSUME_TAC(MP th (ASSUME nn)) else failwith "CIPHER_RESTORE")
    THEN ASM_REWRITE_TAC[];
    ALL_TAC];;


let S2N_RB2H_B2_START_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_RB2H_CIPHER_NAME_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && can (find_term ((=) `stackpointer:int64`)) c &&
       can (find_term ((=) `s0:armstate`)) (lhand c)
    then CONV_RULE S2N_STACK_ADDR_CONV th else th) THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_RB2H_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_RB2H_B2_BLOCK_FACTS_TAC `s0:armstate` THEN
  S2N_RB2H_B2_SUBVIEW_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32))`
   `ucnt:num`
   (UNDISCH_TAC `val(bwc:int32) - (val(brc:int32) - (val(iw:int32) -
                 val(ir:int32))) = ucnt` THEN
    UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) <=
                 val(bwc:int32)` THEN
    UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
    UNDISCH_TAC `val(bhwm:int32) <= val(bsz:int32)` THEN
    UNDISCH_TAC `val(bsz:int32) <= val(ball:int32)` THEN ARITH_TAC);;


(* BODY2: the fields of the parameters p that the tail reads are apart from *)
(* the regions of the allocator (the receive call carries the facts about   *)
(* them if it can show that)                                                *)

let S2N_RB2H_ALL_PEER = prove
 (`!mode (p:int64) a b n (regions:(int64#num)list).
     a + n <= s2n_crypto_parameters_size /\
     b + n <= s2n_crypto_parameters_size /\
     ALL (nonoverlapping (p,s2n_crypto_parameters_size)) regions
     ==> ALL (nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode p a b,n))
             regions`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int64`; `k:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x:int64,k:num)` o
    REWRITE_RULE[GSYM ALL_MEM] o
    check (fun th -> can (term_match []
      `ALL (nonoverlapping (p:int64,s2n_crypto_parameters_size)) regions`)
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`mode:int32`; `p:int64`; `a:num`; `b:num`; `n:num`; `x:int64`;
                `k:num`] S2N_RB2C_PEER_SUB) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;


let S2N_RB2H_B2_PEER_ALL_TAC =
  let pp = `p:int64,952` in
  let fields =
   [`ivp:int64`,(`904`,`920`,`12`);
    `mac:int64`,(`40`,`472`,`432`);
    `seqp:int64`,(`936`,`944`,`8`);
    `word_add (key:int64) (word 8)`,(`16`,`32`,`8`)] in
  let peq (asl:(string*thm)list) x =
    snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && rand c = x &&
      (match strip_comb(lhand c) with
         (Const("s2n_record_parse_peer_gcc13_O2",_),_) -> true
       | _ -> false)) asl) in
  let le a n =
    EQT_ELIM(NUM_REDUCE_CONV
      (mk_binop `(<=):num->num->bool` (mk_binop `(+):num->num->num` a n)
                `952`)) in
  W(fun (asl,w) ->
    let allp = snd(find (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),l)),r) ->
          l = pp && type_of r = `:(int64#num)list` &&
          (match r with Var _ -> true | _ -> false)
      | _ -> false) asl) in
    let regs = rand(concl allp) in
    let one (x,(a,b,n)) =
      let eqth =
        match x with
          Comb(Comb(Const("word_add",_),key),_) ->
            let th = peq asl key in
            let th1 = AP_THM (AP_TERM `word_add:int64->int64->int64` th)
                        `word 8:int64` in
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_RB2C_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      let th = SPECL [mode; `p:int64`; a; b; n; regs] S2N_RB2H_ALL_PEER in
      let th1 = REWRITE_RULE[eqth] th in
      ASSUME_TAC(MP th1 (CONJ (le a n) (CONJ (le b n) allp))) in
    MAP_EVERY one fields);;


(* The block of buffer_in is inside the regions of the allocator (the frame *)
(* of a callee that writes it is then subsumed by the frame of the owned    *)
(* regions)                                                                  *)

let S2N_RB2H_B2_BLOCK_IN_REGIONS_TAC sv =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = mk_comb(`(heap_repr:H->armstate->bool)
      (h:H)`,sv)) in
    let mem = find_th (fun c -> c = `MEM (bd:int64,val(ball:int32)) (live
      (h:H))`) in
    let th1 = CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model hr)) in
    let th2 = REWRITE_RULE[GSYM ALL_MEM] th1 in
    let th3 = SPEC `(bd:int64,val(ball:int32))` th2 in
    ASSUME_TAC(MP th3 mem));;


(* Drop the facts about the memory at the state sv that the predicate says  *)
(* are not needed (by the component that the fact reads)                    *)

let S2N_RB2H_DROP_MEM_TAC (needed:string->bool) (sv:term) =
  W(fun (asl,w) ->
    MAP_EVERY (fun (n,th) ->
      let c = concl th in
      match c with
        Comb(Comb(Const("=",_),
              (Comb(Comb(Const("read",_),cmp),s) as lhs)),_)
        when s = sv &&
             can (find_term (fun t -> t =
               `memory:(armstate,int64->byte)component`)) cmp
             && not(needed(s2n_rb2_norm_str(string_of_term lhs))) ->
          (fun g -> FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = c)) g)
      | _ -> ALL_TAC) asl);;


(* The tail as a heap-aware callee: its frame ends with the owned regions   *)
(* (as that of the allocator contracts and of s2n_recv_buffer_in), the      *)
(* block (bl,bn) of buffer_in, in which it writes, is one of the live       *)
(* blocks of the allocator state h, and the allocator state and the         *)
(* contents of the other live blocks are kept                               *)

let S2N_RB2H_BLOCK_ALL_NONOV = prove
 (`!(l:(int64#num)list) (b:int64#num).
     PAIRWISE nonoverlapping l /\ MEM b l
     ==> ALL (nonoverlapping b) (FILTER (\x. ~(x = b)) l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE; FILTER; ALL] THEN
  X_GEN_TAC `b:int64#num` THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_RB2H_ALL_FILTER THEN ASM_REWRITE_TAC[];
    ASM_CASES_TAC `h:int64#num = b` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_RB2H_ALL_FILTER THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ALL] THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num` o
          REWRITE_RULE[GSYM ALL_MEM] o
          check (fun th -> concl th = `ALL (nonoverlapping (h:int64#num)) t`))
        THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[NONOVERLAPPING_SYM; PAIR];
        FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num` o
          check (fun th -> is_forall(concl th))) THEN
        ASM_REWRITE_TAC[]]]]);;


let S2N_RB2H_TAIL_H =
  let wr = S2N_RB2H_TAIL_WR in
  let vs,body = strip_forall(concl wr) in
  let hyp,ens = dest_imp body in
  let c0,args = strip_comb ens in
  let arm_tm = el 0 args in
  let pre = el 1 args and post = el 2 args and cwr = el 3 args in
  let s0,preb = dest_abs pre and s1,postb = dest_abs post in
  let blocks = `FILTER (\b. ~(b = (bl:int64,bn:num))) (live (h:H))` in
  let heapfacts s = vsubst [s,`s:armstate`]
   `(heap_repr:H->armstate->bool) (h:H) s /\
    ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
        (FILTER (\b. ~(b = (bl:int64,bn:num))) (live (h:H)))` in
  let pre'' = mk_abs(s0,mk_conj(preb,heapfacts s0))
  and post'' = mk_abs(s1,mk_conj(postb,heapfacts s1)) in
  let block = `memory :> bytes(bl:int64,bn:num)` in
  let c_conc = rfh_drop_elems (fun e -> e = block) cwr in
  let c_new = rfh_add_regions seq_const c_conc in
  let ens'' = list_mk_comb(c0,[arm_tm; pre''; post''; c_new]) in
  let extras = list_mk_conj
   [`allocator_model regions align (heap_repr:H->armstate->bool) live alloc
       free`;
    `MEM (bl:int64,bn:num) (live (h:H))`;
    `EX (contained (bl:int64,bn:num)) regions`;
    `ALL (\b. EX (contained b) regions)
         (FILTER (\b. ~(b = (bl:int64,bn:num))) (live (h:H)))`;
    `ALL (nonoverlapping (bl:int64,bn:num))
         (FILTER (\b. ~(b = (bl:int64,bn:num))) (live (h:H)))`;
    `ALL (nonoverlapping (word_sub (stackpointer:int64) (word 4624),4624))
         regions`;
    `ALL (nonoverlapping (tlsb:int64,libs2n_tls_size)) regions`;
    `ALL (nonoverlapping (conn:int64,s2n_connection_size)) regions`;
    `ALL (nonoverlapping (seqp:int64,8)) regions`;
    `ALL (nonoverlapping (mac:int64,432)) regions`;
    `ALL (nonoverlapping (ka:int64,kl:num)) regions`;
    `ALL (nonoverlapping (rt:int64,1)) regions`] in
  let vs' = vs @ [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                  `cont:int64#num->num`] in
  let stmt = list_mk_forall(vs',mk_imp(mk_conj(hyp,extras),ens'')) in
  let jtm = `\s:armstate. alloc_snapshot (heap_repr:H->armstate->bool) (h:H)
               (FILTER (\b. ~(b = (bl:int64,bn:num))) (live h))
               (cont:int64#num->num) s` in
  prove(stmt,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let wrh,rest = CONJ_PAIR th in
      MAP_EVERY ASSUME_TAC (CONJUNCTS rest) THEN
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC cwr THEN
      CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        W(fun (asl,w) -> S2N_RB2H_SUBSUMED_TAC (S2N_RB2H_FRAME_IDEMPOT_RULE
          (rand w)));
        MP_TAC(ISPECL [arm_tm; pre; post; cwr; jtm] ENSURES_FRAME_INVARIANT)
        THEN ANTS_TAC THENL
         [CONJ_TAC THENL
           [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
            CONV_TAC(DEPTH_CONV BETA_CONV) THEN
            ALLOC_SNAPSHOT_FRAME_TAC;
            ACCEPT_TAC(MP (SPECL vs wr) wrh)];
          ALL_TAC] THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[alloc_snapshot] THEN
        DISCH_THEN ACCEPT_TAC]));;


(* for the statements with the bottom of the stack as the variable *)

let S2N_RB2H_TAIL_HB =
  let sp = `stackpointer:int64` in
  let sp' = `word_add (stackpointer:int64) (word 4624)` in
  let stk t =
    if can (find_term ((=) sp)) t &&
       (match t with
          Comb(Comb(Const("word_sub",_),_),_) -> true
        | Comb(Comb(Const("word_add",_),_),_) -> true
        | _ -> false)
    then
      (let th = (S2N_STACK_ADDR_CONV THENC
                 TRY_CONV(REWR_CONV(CONJUNCT1 WORD_ADD_0))) t in
       if rhs(concl th) = t then failwith "nochange" else th)
    else failwith "stk" in
  let vs,_ = strip_forall(concl S2N_RB2H_TAIL_H) in
  let th1 = SPECL (map (fun v -> if v = sp then sp' else v) vs)
                  S2N_RB2H_TAIL_H in
  let th2 = CONV_RULE (DEPTH_CONV stk) th1 in
  GENL vs th2;;


let S2N_RB2H_B2_BLOCK_ALLNONOV_TAC sv =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c ->
      c = mk_comb(`(heap_repr:H->armstate->bool) (h:H)`,sv)) in
    let mem = find_th (fun c ->
      c = `MEM (bd:int64,val(ball:int32)) ((live:H->(int64#num)list) (h:H))`)
        in
    let first = CONJUNCT1 (REWRITE_RULE[allocator_model] model) in
    let th1 = MP (SPECL [`h:H`; sv] first) hr in
    let pw = el 1 (CONJUNCTS th1) in
    ASSUME_TAC(MP (ISPECL [`(live:H->(int64#num)list) (h:H)`;
                           `(bd:int64,val(ball:int32))`]
                          S2N_RB2H_BLOCK_ALL_NONOV) (CONJ pw mem)));;


(* The version byte: setting the bit 0 of a byte changes none of the bits   *)
(* 1 to 7, and setting it twice is setting it once                          *)

let S2N_RB2H_OR1_BIT = prove
 (`!(x:byte) i. 1 <= i /\ i < 8 ==> (bit i (word_or x (word 1)) <=> bit i x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BIT_WORD_OR; BIT_WORD_1; DIMINDEX_8] THEN
  SUBGOAL_THEN `~(i = 0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;


(* BODY2: the composite tactics of the paths. S2N_RFH_AUTOK f applies f to   *)
(* the index of the state after the next step (the state of the return of a  *)
(* call that the run has stopped at), S2N_RFH_AUTOHEAP f to the state of the *)
(* heap fact of the assumptions                                              *)

let S2N_RB2H_B2_CURK (asl,w) =
  let n = fst(dest_var(rand w)) in
  int_of_string(String.sub n 1 (String.length n - 1));;


let S2N_RB2H_AUTOK (f:int->tactic) : tactic =
  fun g -> f (S2N_RB2H_B2_CURK g + 1) g;;


let S2N_RB2H_AUTOHEAP (f:term->tactic) : tactic = fun (asl,w as g) ->
  let sv = snd(dest_comb(concl(snd(find (fun (_,th) ->
    match concl th with
      Comb(Comb(Var("heap_repr",_),Var("h",_)),Var(_,_)) -> true
    | _ -> false) asl)))) in
  f sv g;;


let s2n_rb2_tail_keep = ["word_add conn (word 1672)"; "word_add conn (word \
  1680)";
 "word_add conn (word 1684)"; "word_add conn (word 1688)";
 "word_add conn (word 1696)"; "word_add conn (word 1700)";
 "word_add conn (word 1704)"; "word_add conn (word 1708)";
 "word_add conn (word 1712)"; "word_add conn (word 1720)";
 "word_add conn (word 1724)"; "word_add conn (word 1728)";
 "word_add conn (word 1736)"; "word_add conn (word 1740)";
 "word_add conn (word 1744)"; "word_add conn (word 1748)";
 "word_add conn (word 2096)"; "word_add conn (word 2120)";
 "(io,iol)"];;

let s2n_rb2_tail_needed str = exists (fun k -> s2n_rb2_contains str k)
  s2n_rb2_tail_keep;;

(* ------------------------------------------------------------------------- *)
(* The proof of the fragment: the corollary of the theorem of                *)
(* s2n_recv_buffer_in with one frame, the lemma of the uniform outcome of    *)
(* the receive, the theorem of s2n_recv_in_init for the arguments for which  *)
(* it succeeds, the calls and the paths.                                     *)
(* ------------------------------------------------------------------------- *)

(* The corollary of the heap theorem of s2n_recv_buffer_in with the frame *)
(* of its failing/receiving outcome on every path (the union frame): the   *)
(* conditional frame of the callee needs a case split before the call      *)
let S2N_RB2_RBI_U =
  let th = S2N_RB2H_RBI_EX in
  let vs,bod = strip_forall(concl th) in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  let frame = el 3 args in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let ls = leaves frame in
  let mc_list t = match t with
      Comb(Const("MAYCHANGE",_),l) -> dest_list l
    | _ -> failwith "mc_list" in
  let regs = el 0 ls and x18 = el 1 ls and tl = el 2 ls and cnd = el 3 ls
  and rgs = el 4 ls in
  let _,(_,y) = dest_cond cnd in
  let mk_mc l = mk_comb(rator tl,mk_list(l,type_of(hd(dest_list(rand tl))))) in
  let frame' = list_mk_binop seq_armstate
     [regs; x18; mk_mc(mc_list tl @ mc_list y); rgs] in
  let ens' = list_mk_comb(c,[el 0 args; el 1 args; el 2 args; frame']) in
  let stmt = list_mk_forall(vs,mk_imp(hyp,ens')) in
  prove(stmt,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun hth ->
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN
      CONJ_TAC THENL
       [COND_CASES_TAC THEN
        REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        W(fun (asl,w) ->
          S2N_RB2H_SUBSUMED_TAC (S2N_RB2H_FRAME_IDEMPOT_RULE (rand w)));
        ACCEPT_TAC(MP (SPECL vs th) hth)]));;


let S2N_RB2_RBI_TAC k =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = S2N_RB2C_AT `read X1 s` (k-1))) THEN
  REWRITE_TAC[S2N_RB2C_ZX16_64] THEN DISCH_TAC THEN
  S2N_RB2H_SUB_TAC
   (S2N_RB2_EXEC, S2N_RB2_RBI_U)
   S2N_RB2H_B2_RBI_ARGS k;;


(* ------------------------------------------------------------------------- *)
(* The uniform outcome of the receive (BODY2): from the outcome of           *)
(* s2n_recv_buffer_in (the heap theorem, with the cursors after the shift    *)
(* and its test as variables) to the number m of the bytes received, the     *)
(* offset off of the view in buffer_in and the facts about the state in      *)
(* terms of them, with the same form for the paths in which the fragment     *)
(* was already in buffer_in (m = 0) and in which it is received.             *)
(* ------------------------------------------------------------------------- *)

let S2N_RB2_U_STMT =
 `!(conn:int64) (bd:int64) (bsz:int32) (bwc:int32) (brc:int32) (bhwm:int32)
   (ubb:byte list) ucnt (iw:int32) (ir:int32) (wb:int64) (rcl:int32)
   (cfl:int32) st (inp:num->byte list) (io:int64) iol (len:int16)
   (tlsb:int64) (eloc:int64) fair (brc1:int32) (bwc1:int32) (sh:bool)
   (s:armstate).
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsz /\
     val len <= val bsz /\ val ir <= val iw /\ val iw - val ir <= val brc /\
     ucnt = (val bwc - val brc) + (val iw - val ir) /\
     (sh <=> ~(val len <= ucnt) /\
             val bsz < val brc - (val iw - val ir) + val len) /\
     brc1 = (if sh then word 0 else word_sub brc (word_sub iw ir)) /\
     bwc1 = (if sh then word_sub bwc (word_sub brc (word_sub iw ir))
             else bwc) /\
     read (memory :> bytes32(word_add conn
            (word s2n_connection__buffer_in__read_cursor))) s = brc1 /\
     read (memory :> bytelist(word_add bd (word(val brc1)),
                              val bwc1 - val brc1)) s = ubb /\
     (if val len <= ucnt then
        read X0 s = word 0 /\
        read (memory :> bytes32(word_add conn
          (word s2n_connection__buffer_in__write_cursor))) s = bwc /\
        read (memory :> bytes32(word_add conn
          (word s2n_connection__buffer_in__high_water_mark))) s = bhwm /\
        read (memory :> bytes64(word_add conn
          (word s2n_connection__wire_bytes_in))) s = wb /\
        read (memory :> bytes32(word_add conn
          (word s2n_connection__read_closed))) s = rcl /\
        read (memory :> bytes(io,iol)) s = st
      else
        ?m. m <= LENGTH(inp st) /\ val bwc1 + m <= val bsz /\
            read (memory :> bytelist(word_add bd (word(val bwc1)),m)) s =
            SUB_LIST(0,m) (inp st) /\
            inp(read (memory :> bytes(io,iol)) s) =
            SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
            read (memory :> bytes32(word_add conn
              (word s2n_connection__buffer_in__write_cursor))) s =
            word(val bwc1 + m) /\
            read (memory :> bytes32(word_add conn
              (word s2n_connection__buffer_in__high_water_mark))) s =
            word(MAX (val bhwm) (val bwc1 + m)) /\
            read (memory :> bytes64(word_add conn
              (word s2n_connection__wire_bytes_in))) s =
            word_add wb (word m) /\
            (if val brc1 + val len <= val bwc1 + m then
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__read_closed))) s = rcl /\
               (~bit 21 cfl ==> val bwc1 + m = val brc1 + val len)
             else
               read X0 s = word 0xffffffff /\
               (read (memory :> bytes32(word_add conn
                  (word s2n_connection__read_closed))) s = word 1 /\
                read (memory :> bytes32(word_add tlsb
                  (word tls_s2n_errno))) s = word S2N_ERR_CLOSED \/
                read (memory :> bytes32(word_add conn
                  (word s2n_connection__read_closed))) s = rcl /\
                read (memory :> bytes32(word_add tlsb
                  (word tls_s2n_errno))) s =
                (if read (memory :> bytes32 eloc) s = word 11
                 then word S2N_ERR_IO_BLOCKED else word S2N_ERR_IO)) /\
               (fair /\
                read (memory :> bytes32(word_add tlsb
                  (word tls_s2n_errno))) s = word S2N_ERR_IO_BLOCKED
                ==> inp(read (memory :> bytes(io,iol)) s) = [])))
     ==> ?m off.
           m <= LENGTH(inp st) /\
           inp(read (memory :> bytes(io,iol)) s) =
           SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
           (val bsz < val brc - (val iw - val ir) + val len ==> off = 0) /\
           (~(val bsz < val brc - (val iw - val ir) + val len)
            ==> off = val brc - (val iw - val ir)) /\
           off + val len <= val bsz /\ off + (ucnt + m) <= val bsz /\
           read (memory :> bytes32(word_add conn
             (word s2n_connection__buffer_in__read_cursor))) s = word off /\
           read (memory :> bytes32(word_add conn
             (word s2n_connection__buffer_in__write_cursor))) s =
           word(off + (ucnt + m)) /\
           read (memory :> bytes32(word_add conn
             (word s2n_connection__buffer_in__high_water_mark))) s =
           word(MAX (val bhwm) (off + (ucnt + m))) /\
           read (memory :> bytes64(word_add conn
             (word s2n_connection__wire_bytes_in))) s = word_add wb (word m) /\
           read (memory :> bytelist(word_add bd (word off),ucnt + m)) s =
           APPEND ubb (SUB_LIST(0,m) (inp st)) /\
           (if ucnt + m < val len then
              read X0 s = word 0xffffffff /\
              (read (memory :> bytes32(word_add conn
                 (word s2n_connection__read_closed))) s = word 1 /\
               read (memory :> bytes32(word_add tlsb
                 (word tls_s2n_errno))) s = word S2N_ERR_CLOSED \/
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__read_closed))) s = rcl /\
               (read (memory :> bytes32(word_add tlsb
                  (word tls_s2n_errno))) s = word S2N_ERR_IO_BLOCKED \/
                read (memory :> bytes32(word_add tlsb
                  (word tls_s2n_errno))) s = word S2N_ERR_IO)) /\
              (fair /\
               read (memory :> bytes32(word_add tlsb
                 (word tls_s2n_errno))) s = word S2N_ERR_IO_BLOCKED
               ==> inp(read (memory :> bytes(io,iol)) s) = []) /\
              (read (memory :> bytes32(word_add tlsb
                 (word tls_s2n_errno))) s = word S2N_ERR_IO_BLOCKED
               ==> read (memory :> bytes32 eloc) s = word 11)
            else
              read X0 s = word 0 /\
              read (memory :> bytes32(word_add conn
                (word s2n_connection__read_closed))) s = rcl /\
              (~bit 21 cfl /\ ~(m = 0) ==> ucnt + m = val len))`;;


let () = if frees S2N_RB2_U_STMT <> [] then failwith "S2N_RB2_U_STMT";;


(* ------------------------------------------------------------------------- *)
(* Proof of the uniform outcome lemma (S2N_RB2_U_STMT)                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RB2_VAL_SUB = prove
 (`!x y:int32. val y <= val x ==> val(word_sub x y) = val x - val y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
  ASM_REWRITE_TAC[]);;


let S2N_RB2_ERRNO = prove
 (`!(e:int32) (c:int32) (r:int32) (k:int32).
     (c = word 1 /\ e = word 134217728 \/
      c = r /\ e = (if k = word 11 then word 201326592 else word 67108864))
     ==> (c = word 1 /\ e = word 134217728 \/
          c = r /\ (e = word 201326592 \/ e = word 67108864)) /\
         (e = word 201326592 ==> k = word 11)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `~(word 201326592:int32 = word 67108864) /\
                ~(word 67108864:int32 = word 201326592) /\
                ~(word 201326592:int32 = word 134217728) /\
                ~(word 134217728:int32 = word 201326592)`
  STRIP_ASSUME_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  ASM_CASES_TAC `k:int32 = word 11` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th))))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th))) THEN
  ASM_REWRITE_TAC[]);;


(* the introduction: the facts about the words, ucnt as the rewrite of the   *)
(* sum                                                                       *)

let S2N_RB2_U_INTRO_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `ucnt = val(bwc:int32) - val(brc:int32) + val(iw:int32) -
                          val(ir:int32)`
    then ASSUME_TAC(SYM th) else failwith "ucnt") THEN
  SUBGOAL_THEN `val(word_sub (iw:int32) ir) = val iw - val ir` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RB2_VAL_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (brc:int32) (word_sub iw ir)) =
                val brc - (val iw - val ir)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`brc:int32`; `word_sub (iw:int32) ir`] S2N_RB2_VAL_SUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (bwc:int32) (word_sub (brc:int32)
                  (word_sub (iw:int32) ir))) = ucnt` ASSUME_TAC THENL
   [MP_TAC(SPECL [`bwc:int32`; `word_sub (brc:int32) (word_sub (iw:int32) ir)`]
                 S2N_RB2_VAL_SUB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN
      UNDISCH_TAC `val(iw:int32) - val(ir:int32) <= val(brc:int32)` THEN
      ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `val(bwc:int32) - val(brc:int32) + val(iw:int32) -
                 val(ir:int32) = ucnt` THEN
    UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN
    UNDISCH_TAC `val(iw:int32) - val(ir:int32) <= val(brc:int32)` THEN
    ARITH_TAC; ALL_TAC];;


(* the last conjunct, from the outcome (the conditional assumption) *)

let S2N_RB2_U_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_cond(concl th) then MP_TAC th else failwith "cond") THEN
  ASM_CASES_TAC `ucnt + m < val(len:int16)` THENL
   [SUBGOAL_THEN `~(val(len:int16) <= ucnt + m)` (fun th -> REWRITE_TAC[th])
    THENL [UNDISCH_TAC `ucnt + m < val(len:int16)` THEN ARITH_TAC; ALL_TAC]
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let a,rest = CONJ_PAIR th in
      let b,c = CONJ_PAIR rest in
      let b1,b2 = CONJ_PAIR (MATCH_MP S2N_RB2_ERRNO b) in
      MAP_EVERY ASSUME_TAC [a;b1;b2;c]) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `val(len:int16) <= ucnt + m` (fun th -> REWRITE_TAC[th])
    THENL [UNDISCH_TAC `~(ucnt + m < val(len:int16))` THEN ARITH_TAC;
           ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let a,rest = CONJ_PAIR th in
      let b,c = CONJ_PAIR rest in
      MAP_EVERY ASSUME_TAC [a;b;c]) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `~bit 21 (cfl:int32)`)) THEN
    FIRST_ASSUM ACCEPT_TAC];;


(* the case sh: the data is moved to the start of buffer_in (off = 0) *)

let S2N_RB2_U_B1_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `sh:bool`; COND_CLAUSES]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_conj(concl th) &&
    lhand(concl th) = `~(val(len:int16) <= ucnt)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `brc1:int32 = word 0`)) THEN
  SUBGOAL_THEN `val(bwc1:int32) = ucnt` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `bwc1 = word_sub (bwc:int32) (word_sub (brc:int32)
                  (word_sub (iw:int32) ir))`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  EXISTS_TAC `m:num` THEN EXISTS_TAC `0` THEN
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) &&
       (match lhand(concl th) with
          Comb(Comb(Const("read",_),_),_) -> true | _ -> false) &&
       can (find_term ((=) `val(bwc1:int32)`)) (concl th)
    then REWRITE_RULE[VAL_WORD_0; ASSUME `val(bwc1:int32) = ucnt`; SUB_0;
                      ADD_CLAUSES] th
    else th) THEN
  REWRITE_TAC[ADD_CLAUSES; ADD_0; VAL_WORD_0] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES] THEN
  DISCH_TAC THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(MATCH_MP_TAC S2N_RB2C_BYTELIST_APPEND THEN ASM_REWRITE_TAC[] THEN
      NO_TAC) THEN
  S2N_RB2_U_COND_TAC;;


(* the case ~sh: buffer_in is not compacted, off = brc - (iw - ir) *)

let S2N_RB2_U_NOSH_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~sh`; COND_CLAUSES]) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `brc1:int32 = word_sub (brc:int32) (word_sub (iw:int32) ir)`))
      THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `bwc1:int32 = bwc`));;


(* the case ~sh and the fragment in buffer_in: m = 0 *)

let S2N_RB2_U_A_TAC =
  S2N_RB2_U_NOSH_TAC THEN
  SUBGOAL_THEN `val(brc:int32) - (val(iw:int32) - val(ir:int32)) + ucnt =
                val(bwc:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `val(bwc:int32) - val(brc:int32) + val(iw:int32) -
                 val(ir:int32) = ucnt` THEN
    UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN
    UNDISCH_TAC `val(iw:int32) - val(ir:int32) <= val(brc:int32)` THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (brc:int32) (word_sub (iw:int32) ir) =
                word(val brc - (val iw - val ir))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `word_sub (brc:int32) (word_sub (iw:int32) ir)` WORD_VAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ACCEPT_TAC(SYM th));
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  EXISTS_TAC `0` THEN
  EXISTS_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32))` THEN
  SUBGOAL_THEN `val(brc:int32) - (val(iw:int32) - val(ir:int32)) +
                val(len:int16) <= val(bsz:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) + ucnt =
                 val(bwc:int32)` THEN
    UNDISCH_TAC `val(len:int16) <= ucnt` THEN
    UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
    UNDISCH_TAC `val(bhwm:int32) <= val(bsz:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(bwc:int32) - (val(brc:int32) - (val(iw:int32) -
                val(ir:int32))) = ucnt` ASSUME_TAC THENL
   [UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) + ucnt =
                 val(bwc:int32)` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ucnt + 0 < val(len:int16))` ASSUME_TAC THENL
   [UNDISCH_TAC `val(len:int16) <= ucnt` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(bsz:int32) < val(brc:int32) - (val(iw:int32) -
                  val(ir:int32)) + val(len:int16))` ASSUME_TAC THENL
   [UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) +
                 val(len:int16) <= val(bsz:int32)` THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(brc:int32) - (val(iw:int32) - val(ir:int32)) + ucnt + 0 <=
                val(bsz:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) + ucnt =
                 val(bwc:int32)` THEN
    UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
    UNDISCH_TAC `val(bhwm:int32) <= val(bsz:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `MAX (val(bhwm:int32)) (val(brc:int32) - (val(iw:int32) -
                val(ir:int32)) + ucnt + 0) = val bhwm` ASSUME_TAC THENL
   [UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) + ucnt =
                 val(bwc:int32)` THEN
    UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
    REWRITE_TAC[MAX] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LE_0; SUB_0; SUB_LIST_LENGTH; ADD_0; WORD_ADD_0;
              SUB_LIST_CLAUSES; APPEND_NIL; WORD_VAL] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
    UNDISCH_TAC `val(bhwm:int32) <= val(bsz:int32)` THEN ARITH_TAC;
    REWRITE_TAC[WORD_VAL];
    SUBGOAL_THEN `MAX (val(bhwm:int32)) (val(bwc:int32)) = val bhwm`
      ASSUME_TAC THENL
     [UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
      REWRITE_TAC[MAX] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[WORD_VAL];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),_)),b) ->
          b = `ubb:byte list` &&
          can (find_term ((=) `val(word_sub (brc:int32) (word_sub (iw:int32)
                                  ir))`)) (concl th)
      | _ -> false)) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(ucnt < val(len:int16))` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `val(len:int16) <= ucnt` THEN ARITH_TAC];;


(* the case ~sh and the fragment received: off = brc - (iw - ir) *)

let S2N_RB2_U_B2_TAC =
  S2N_RB2_U_NOSH_TAC THEN
  SUBGOAL_THEN `val(brc:int32) - (val(iw:int32) - val(ir:int32)) + ucnt =
                val(bwc:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `val(bwc:int32) - val(brc:int32) + val(iw:int32) -
                 val(ir:int32) = ucnt` THEN
    UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN
    UNDISCH_TAC `val(iw:int32) - val(ir:int32) <= val(brc:int32)` THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (brc:int32) (word_sub (iw:int32) ir) =
                word(val brc - (val iw - val ir))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `word_sub (brc:int32) (word_sub (iw:int32) ir)` WORD_VAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ACCEPT_TAC(SYM th));
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. (val(brc:int32) - (val(iw:int32) - val(ir:int32)) +
                     val(len:int16) <= val(bwc:int32) + m) <=>
                    (val len <= ucnt + m)` ASSUME_TAC THENL
   [GEN_TAC THEN
    UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) + ucnt =
                 val(bwc:int32)` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!m. (val(bwc:int32) + m =
                     val(brc:int32) - (val(iw:int32) - val(ir:int32)) +
                     val(len:int16)) <=> (ucnt + m = val len)` ASSUME_TAC THENL
   [GEN_TAC THEN
    UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) + ucnt =
                 val(bwc:int32)` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(bsz:int32) < val(brc:int32) - (val(iw:int32) -
                  val(ir:int32)) + val(len:int16))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `~(~(val(len:int16) <= ucnt) /\ val(bsz:int32) <
                    val(brc:int32) - (val(iw:int32) - val(ir:int32)) +
                    val len)`)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  EXISTS_TAC `m:num` THEN
  EXISTS_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32))` THEN
  SUBGOAL_THEN `val(brc:int32) - (val(iw:int32) - val(ir:int32)) +
                (ucnt + m) = val(bwc:int32) + m` ASSUME_TAC THENL
   [UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) + ucnt =
                 val(bwc:int32)` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(brc:int32) - (val(iw:int32) - val(ir:int32)) +
                val(len:int16) <= val(bsz:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(val(bsz:int32) < val(brc:int32) - (val(iw:int32) -
                   val(ir:int32)) + val(len:int16))` THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word_add (bd:int64) (word(val(brc:int32) -
                  (val(iw:int32) - val(ir:int32))))) (word ucnt) =
                word_add bd (word(val(bwc:int32)))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) + ucnt =
                 val(bwc:int32)` THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(bwc:int32) - (val(brc:int32) - (val(iw:int32) -
                val(ir:int32))) = ucnt` ASSUME_TAC THENL
   [UNDISCH_TAC `val(brc:int32) - (val(iw:int32) - val(ir:int32)) + ucnt =
                 val(bwc:int32)` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytelist(word_add (bd:int64)
                  (word(val(brc:int32) - (val(iw:int32) - val(ir:int32)))),
                  ucnt)) s = ubb` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),_)),b) ->
          b = `ubb:byte list` &&
          can (find_term ((=) `val(word_sub (brc:int32) (word_sub (iw:int32)
                                  ir))`)) (concl th)
      | _ -> false)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `val(brc:int32) - (val(iw:int32) - val(ir:int32)) +
                   (ucnt + m) = val(bwc:int32) + m`
    then REWRITE_TAC[th] else failwith "") THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (MATCH_MP_TAC(SPECL
            [`word_add (bd:int64) (word(val(brc:int32) - (val(iw:int32) -
                val(ir:int32))))`; `ucnt:num`; `m:num`; `ubb:byte list`;
             `SUB_LIST(0,m) ((inp:num->byte list) st)`; `s:armstate`]
            S2N_RB2C_BYTELIST_APPEND) THEN
          CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM(fun th ->
              if concl th = `word_add (word_add (bd:int64) (word(val(brc:int32)
                -
                  (val(iw:int32) - val(ir:int32))))) (word ucnt) =
                  word_add bd (word(val(bwc:int32)))`
              then REWRITE_TAC[th] else failwith "") THEN
            FIRST_ASSUM ACCEPT_TAC]);
         S2N_RB2_U_COND_TAC;
         NO_TAC];;


let S2N_RB2_U = prove(S2N_RB2_U_STMT,
  S2N_RB2_U_INTRO_TAC THEN
  ASM_CASES_TAC `sh:bool` THENL
   [S2N_RB2_U_B1_TAC;
    ASM_CASES_TAC `val(len:int16) <= ucnt` THENL
     [S2N_RB2_U_A_TAC; S2N_RB2_U_B2_TAC]]);;


(* the uniform outcome of the receive at the state sv *)
let S2N_RB2_USE_U_TAC sv =
  let vs = fst(strip_forall(concl S2N_RB2_U)) in
  let inst = map (fun v -> if v = `s:armstate` then sv else v) vs in
  let th = SPECL inst S2N_RB2_U in
  MP_TAC th THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  MAP_EVERY (fun p -> FIRST_X_ASSUM(K ALL_TAC o check p))
   [(fun th -> is_cond(concl th));
    (fun th -> is_eq(concl th) && lhand(concl th) = `brc1:int32`);
    (fun th -> is_eq(concl th) && lhand(concl th) = `bwc1:int32`);
    (fun th -> is_iff(concl th) && lhand(concl th) = `sh:bool`);
    (fun th -> concl th =
      mk_eq(mk_comb(mk_comb(`read:(armstate,int32)component->armstate->int32`,
        `memory :> bytes32(word_add conn (word
          s2n_connection__buffer_in__read_cursor))`),sv),`brc1:int32`));
    (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),s)),b) ->
          s = sv && b = `ubb:byte list` &&
          can (find_term ((=) `val(brc1:int32)`)) c
      | _ -> false)] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `off:num`
    (MAP_EVERY ASSUME_TAC o CONJUNCTS)));;


(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_recv_in_init for in not alloced (or alloced and empty) *)
(* with the errno kept, for the arguments for which it succeeds: the         *)
(* connection is not NULL, written <= total, total - written <= bsize - bwc, *)
(* brc + written <= bwc and the data is not NULL (the conditions of the      *)
(* errors of the postcondition and of its frame are then false).             *)
(* ------------------------------------------------------------------------- *)

let S2N_RB2_RII_OK =
  let th = SPEC_ALL S2N_RECV_IN_INIT_FREE0_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    in
  let vs,_ = strip_forall(concl
    S2N_RECV_IN_INIT_FREE0_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let c = `~(conn:int64 = word 0) /\ val(written:int32) <= val(total:int32) /\
           val total - val written <= val(bsize:int32) - val(bwc:int32) /\
           val(brc:int32) + val written <= val bwc /\ ~(bdata:int64 = word 0)`
             in
  let cth = ASSUME c in
  let [c1;c2;c3;c4;c5] = CONJUNCTS cth in
  let d2 = MP (ARITH_RULE `val(written:int32) <= val(total:int32) ==>
                           ~(val total < val written)`) c2 in
  let d3 = MP (ARITH_RULE `val(total:int32) - val(written:int32) <=
                           val(bsize:int32) - val(bwc:int32) ==>
                           ~(val bsize - val bwc < val total - val written)`)
                             c3 in
  let d4 = MP (ARITH_RULE `val(brc:int32) + val(written:int32) <=
    val(bwc:int32)
                           ==> ~(val bwc < val brc + val written)`) c4 in
  let th' = REWRITE_RULE[c1; d2; d3; d4; c5; COND_CLAUSES; DE_MORGAN_THM] th in
  GENL vs (REWRITE_RULE[IMP_IMP] (DISCH c th'));;


(* the call of s2n_recv_in_init at the state k - 1 (the entry of the
   callee): *)
(* in is made the view (bd + off, len) of buffer_in with written bytes       *)
(* written; the value of W1 is that of the csel of the code                  *)

let S2N_RB2_RII_FACTS_TAC =
  SUBGOAL_THEN `val(word(ucnt + m):int32) = ucnt + m` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RB2C_VAL_WORD32 THEN
    MP_TAC(ISPEC `bsz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `off + (ucnt + m) <= val(bsz:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(off + (ucnt + m)):int32) = off + (ucnt + m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RB2C_VAL_WORD32 THEN
    MP_TAC(ISPEC `bsz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `off + (ucnt + m) <= val(bsz:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word off:int32) = off` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RB2C_VAL_WORD32 THEN
    MP_TAC(ISPEC `bsz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `off + (ucnt + m) <= val(bsz:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (word(off + (ucnt + m)):int32) (word off)) =
                ucnt + m` ASSUME_TAC THENL
   [SUBGOAL_THEN `word_sub (word(off + (ucnt + m)):int32) (word off) =
                  word(ucnt + m)` SUBST1_TAC THENL
     [CONV_TAC WORD_RULE; ALL_TAC] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `off <= off + (ucnt + m)` ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `off + (ucnt + m) <= off + (ucnt + m)` ASSUME_TAC THENL
   [REWRITE_TAC[LE_REFL]; ALL_TAC];;


let S2N_RB2_RII_CASE_TAC fail =
  (if fail then
     SUBGOAL_THEN `ucnt + m <= val(len:int16)` ASSUME_TAC THENL
      [UNDISCH_TAC `ucnt + m < val(len:int16)` THEN ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `val(len:int16) - (ucnt + m) <=
                   val(bsz:int32) - (off + (ucnt + m))` ASSUME_TAC THENL
      [UNDISCH_TAC `off + val(len:int16) <= val(bsz:int32)` THEN
       UNDISCH_TAC `off + (ucnt + m) <= val(bsz:int32)` THEN ARITH_TAC;
       ALL_TAC]
   else
     SUBGOAL_THEN `val(len:int16) <= val len` ASSUME_TAC THENL
      [REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
     SUBGOAL_THEN `val(len:int16) - val len <=
                   val(bsz:int32) - (off + (ucnt + m))` ASSUME_TAC THENL
      [REWRITE_TAC[SUB_REFL; LE_0]; ALL_TAC] THEN
     SUBGOAL_THEN `off + val(len:int16) <= off + (ucnt + m)` ASSUME_TAC THENL
      [UNDISCH_TAC `~(ucnt + m < val(len:int16))` THEN ARITH_TAC; ALL_TAC]);;


let S2N_RB2_W1_TAC fail k =
  let w = if fail then `word(ucnt + m):int32` else `word_zx(len:int16):int32`
    in
  SUBGOAL_THEN (S2N_RB2C_AT (mk_eq(`read W1 s:int32`,w)) (k-1)) ASSUME_TAC
    THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = S2N_RB2C_AT `read X1 s` (k-1)
      then REWRITE_TAC[th] else failwith "W1") THEN
    CONV_TAC S2N_RB2C_ZX_CONV THEN
    FIRST_ASSUM(fun th ->
      if concl th = `val(word_zx(len:int16):int32) = val len`
      then REWRITE_TAC[th] else failwith "W1a") THEN
    (if fail then
       SUBGOAL_THEN `word(ucnt + m):int32 =
                     word_sub (word(off + (ucnt + m)):int32) (word off)`
        (fun th -> REWRITE_TAC[th]) THENL
        [CONV_TAC WORD_RULE; ALL_TAC] THEN
       MATCH_MP_TAC(ISPECL [`word_sub (word(off + (ucnt + m)):int32) (word
         off)`;
                            `len:int16`] S2N_RB2C_CSEL_LT)
     else
       MATCH_MP_TAC(ISPECL [`word_sub (word(off + (ucnt + m)):int32) (word
         off)`;
                            `len:int16`] S2N_RB2C_CSEL_LE)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `ucnt + m < val(len:int16)` ||
         concl th = `~(ucnt + m < val(len:int16))`
      then MP_TAC th else failwith "W1b") THEN ARITH_TAC;
    ALL_TAC];;


let S2N_RB2_RII_TAC fail k =
  S2N_RB2_W1_TAC fail k THEN
  S2N_RB2C_WREG_TAC (S2N_RB2C_AT `read W2 s = word_zx(len:int16):int32` (k-1))
  THEN
  ABBREV_TAC
   (mk_eq(`erii:int32`,
          S2N_RB2C_AT `read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s` (k-1))) THEN
  S2N_RB2C_SIM S2N_RB2_RII_OK
   [`conn:int64`;
    (if fail then `word(ucnt + m):int32` else `word_zx(len:int16):int32`);
    `word_zx(len:int16):int32`; `bd:int64`; `bsz:int32`; `word off:int32`;
    `word(off + (ucnt + m)):int32`; `bfl:byte`; `ifl:byte`; `idata:int64`;
    `isize:int32`; `iall:int32`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `erii:int32`] k THEN
  S2N_RB2C_EK_RESOLVE_TAC k;;


(* the outcome of the receive for the cases of the length: the conditional  *)
(* fact of the uniform outcome is resolved *)

let S2N_RB2_OUTCOME_TAC fail =
  let c = `ucnt + m < val(len:int16)` in
  let cth = if fail then ASSUME c else ASSUME (mk_neg c) in
  FIRST_X_ASSUM(fun th ->
    if is_cond(concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[cth] th))
    else failwith "outcome");;


(* the facts for the call of the tail at the state sv: the view (bd + off,  *)
(* len) in the block of buffer_in is not NULL and does not wrap, its bytes   *)
(* and those after it, the regions of the view and of the bytes after it    *)
(* are apart from those that the block is apart from, and the bytes after   *)
(* the view are apart from the fields of the parameters p that the tail     *)
(* writes                                                                   *)

let S2N_RB2_TAIL_ALIST =
  ["ct",`SUB_LIST(0,val(len:int16)) (APPEND (ubb:byte list)
          ((inp:num->byte list) st))`;
   "bl",`bd:int64`; "bn",`val(ball:int32)`; "b0",`val(bsz:int32)`;
   "off",`off:num`;
   "n2",`(ucnt + m) - val(len:int16)`;
   "r",`SUB_LIST(val(len:int16),(ucnt + m) - val len)
          (APPEND (ubb:byte list) ((inp:num->byte list) st))`;
   "rvb",`word_or (cvb:byte) (word 1)`];;


let S2N_RB2_PEER_REST_TAC =
  let pp = `p:int64,952` in
  let rest = `word_add (bd:int64) (word(off + val(len:int16))),
              (ucnt + m) - val len` in
  let fields =
   [`mac:int64`,(`40`,`472`,`432`);
    `seqp:int64`,(`936`,`944`,`8`)] in
  let peq (asl:(string*thm)list) x =
    snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && rand c = x &&
      (match strip_comb(lhand c) with
         (Const("s2n_record_parse_peer_gcc13_O2",_),_) -> true
       | _ -> false)) asl) in
  let le a n =
    EQT_ELIM(NUM_REDUCE_CONV
      (mk_binop `(<=):num->num->bool` (mk_binop `(+):num->num->num` a n)
                `952`)) in
  W(fun (asl,w) ->
    let rth = snd(find (fun (_,th) ->
      let c = concl th in
      match strip_comb c with
        (Const("nonoverlapping",_),[l;r]) -> l = rest && r = pp
      | _ -> false) asl) in
    let one (x,(a,b,n)) =
      let eqth = peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      let th = SPECL [mode; `p:int64`; a; b; n; fst(dest_pair rest);
                      snd(dest_pair rest)] S2N_RB2C_PEER_SUB in
      let th1 = REWRITE_RULE[eqth] th in
      let rth' = ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] rth in
      let th2 = MP th1 (CONJ (le a n) (CONJ (le b n) rth')) in
      STRIP_ASSUME_TAC th2 in
    MAP_EVERY one fields);;


let S2N_RB2_TAILFACTS_TAC sv =
  let s = mk_var(sv,`:armstate`) in
  SUBGOAL_THEN
   `off <= val(bsz:int32) /\ off + val(len:int16) <= val(ball:int32)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `off + val(len:int16) <= val(bsz:int32)` THEN
    UNDISCH_TAC `val(bsz:int32) <= val(ball:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`bd:int64`; `off:num`; `val(bsz:int32)`] S2N_RB2H_NONNULL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `val(bd:int64) + val(bsz:int32) < 2 EXP 64` THEN ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `val(word_add (bd:int64) (word off)) + val(len:int16) <= 2 EXP 64`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `val(bd:int64) + val(bsz:int32) < 2 EXP 64` THEN
    UNDISCH_TAC `off + val(len:int16) <= val(bsz:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  (* the contents of the view and of the bytes after it *)
  MP_TAC(SPECL [`bd:int64`; `off:num`; `val(len:int16)`; `ucnt + m`;
                `ubb:byte list`; `(inp:num->byte list) st`; `m:num`; s]
               S2N_RB2C_VIEW_BYTES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `~(ucnt + m < val(len:int16))` THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN
  (* the regions of the view and of the bytes after it *)
  S2N_RB2H_B2_SUBVIEW_TAC `off:num` `val(len:int16)`
   (UNDISCH_TAC `off + val(len:int16) <= val(ball:int32)` THEN ARITH_TAC) THEN
  S2N_RB2H_B2_SUBVIEW_TAC `off + val(len:int16)` `(ucnt + m) - val(len:int16)`
   (UNDISCH_TAC `off + (ucnt + m) <= val(bsz:int32)` THEN
    UNDISCH_TAC `val(bsz:int32) <= val(ball:int32)` THEN
    UNDISCH_TAC `~(ucnt + m < val(len:int16))` THEN ARITH_TAC) THEN
  (* the bounds and the length of the bytes after the view, for the tail *)
  SUBGOAL_THEN `val(bd:int64) + val(bsz:int32) <= 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `val(bd:int64) + val(bsz:int32) < 2 EXP 64` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `off + val(len:int16) + ((ucnt + m) - val len) <= val(bsz:int32)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `off + (ucnt + m) <= val(bsz:int32)` THEN
    UNDISCH_TAC `~(ucnt + m < val(len:int16))` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ubb:byte list) = ucnt` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add (bd:int64) (word off)`; `ucnt + m`; s]
                  S2N_RB2C_LENGTH_BYTELIST) THEN
    FIRST_ASSUM(fun th ->
      if concl th = mk_eq(vsubst [s,`s:armstate`]
          `read (memory :> bytelist(word_add (bd:int64) (word off),ucnt + m))
            s`,
          `APPEND (ubb:byte list) (SUB_LIST(0,m) ((inp:num->byte list) st))`)
      then REWRITE_TAC[th] else failwith "ubb") THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN m n = m`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH(SUB_LIST(val(len:int16),(ucnt + m) - val len)
                   (APPEND (ubb:byte list) ((inp:num->byte list) st))) =
    (ucnt + m) - val len`
  ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST; LENGTH_APPEND] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(ucnt + m < val(len:int16))` THEN
    UNDISCH_TAC `m <= LENGTH((inp:num->byte list) st)` THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_RB2_PEER_REST_TAC;;


(* The call tactic of the heap proofs with a tactic applied just before the  *)
(* facts are carried across the call (hook), and the postcondition of the    *)
(* callee kept as the list of its conjuncts: a disjunction of the outcomes   *)
(* of the callee (the tail) is not split into goals                          *)
let S2N_RB2_SUB5_TAC (hook:term->tactic) (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_RB2H_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL; PAIRWISE;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_RB2H_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_RB2H_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MAP_EVERY ASSUME_TAC o CONJUNCTS) ASSUME_TAC)
      THEN
    ALLOC_REBASE_TAC sv sv' THEN
    hook sv THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_RB2H_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;


(* The call of the tail as a heap callee on the block of buffer_in: the      *)
(* facts of the view, the cipher words, the region of in as a value st1 and  *)
(* its growable byte as ig (the facts that the call does not carry as they   *)
(* are), and the call with the facts that the final state needs kept         *)

let S2N_RB2_TAILCALL_TAC =
  W(fun (asl,w) ->
    let cur = rand w in
    let svn = fst(dest_var cur) in
    S2N_RB2H_CIPHER_RESTORE_TAC svn THEN
    S2N_RB2_TAILFACTS_TAC svn THEN
    S2N_RB2H_AUTOHEAP (fun hs ->
      S2N_RB2H_B2_BLOCK_IN_REGIONS_TAC hs THEN
      S2N_RB2H_B2_BLOCK_ALLNONOV_TAC hs) THEN
    ABBREV_TAC (mk_eq(`st1:num`,
      vsubst [cur,`s:armstate`]
       `read (memory :> bytes(io:int64,iol:num)) s`)) THEN
    ABBREV_TAC (mk_eq(`ig:byte`,
      vsubst [cur,`s:armstate`]
       `read (memory :> bytes8 (word_add conn (word 1728))) s`)) THEN
    S2N_RB2H_AUTOK (fun k ->
      S2N_RB2_SUB5_TAC (S2N_RB2H_DROP_MEM_TAC s2n_rb2_tail_needed)
       (S2N_RB2_EXEC, S2N_RB2H_TAIL_HB)
       (s2n_rb2h_args S2N_RB2H_TAIL_HB S2N_RB2_TAIL_ALIST) k));;


(* the closers of the conjuncts of the postcondition of BODY2 that are not  *)
(* assumptions (a goal is closed by the first that applies)                 *)

let s2n_rb2_guard (p:term->bool) (tac:tactic) : tactic =
  W(fun (asl,w) -> if p w then tac else failwith "guard");;


let S2N_RB2_OFF_TAC =
  s2n_rb2_guard (fun w -> is_imp w &&
    can (find_term ((=) `val(bsz:int32)`)) (lhand w) &&
    can (find_term ((=) `val(len:int16)`)) (lhand w))
   (FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
      `~(val(bsz:int32) < val(brc:int32) - (val(iw:int32) - val(ir:int32)) +
                          val(len:int16))
       ==> off = val brc - (val iw - val ir)`)) THEN
    REWRITE_TAC[NOT_LT]);;


let S2N_RB2_MAX_TAC =
  s2n_rb2_guard (can (find_term (fun t -> try fst(dest_const t) = "MAX" with
    Failure _ -> false)))
   (UNDISCH_TAC `val(bhwm:int32) <= val(bsz:int32)` THEN
    UNDISCH_TAC `off + (ucnt + m) <= val(bsz:int32)` THEN
    REWRITE_TAC[MAX] THEN ARITH_TAC);;


let S2N_RB2_RC_TAC sv =
  let at t = vsubst [sv,`s:armstate`] t in
  let l = at `read (memory :> bytes32 (word_add (conn:int64) (word 1696))) s`
    in
  let r = `word_add (word off:int32) (word_zx(len:int16):int32)` in
  s2n_rb2_guard (fun w -> match w with
      Comb(Comb(Const("=",_),l'),
           Comb(Const("word",_),Comb(Comb(Const("+",_),Var("off",_)),_))) ->
        l' = l
    | _ -> false)
   (FIRST_ASSUM(fun th ->
      if concl th = mk_eq(l,r) then
        REWRITE_TAC[th] THEN REWRITE_TAC[word_zx; GSYM WORD_ADD]
      else failwith "rc"));;


let S2N_RB2_IG_TAC sv =
  let at t = vsubst [sv,`s:armstate`] t in
  let l = at `read (memory :> bytes8 (word_add (conn:int64) (word 1728))) s` in
  s2n_rb2_guard (fun w -> is_neg w && can (find_term ((=) l)) w)
   (FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = l && rand(concl th) = `ig:byte`
      then REWRITE_TAC[th] THEN FIRST_ASSUM ACCEPT_TAC
      else failwith "ig"));;


let S2N_RB2_TAILPOST_TAC =
  s2n_rb2_guard (fun w -> is_disj w &&
     can (find_term ((=) `word(pc + 514296):int64`)) w)
   (CONV_TAC S2N_STACK_ADDR_CONV THEN
    FIRST_ASSUM(MP_TAC o CONV_RULE NUM_REDUCE_CONV o check (fun th ->
       is_disj(concl th) &&
       can (find_term ((=) `word(pc + 514296):int64`)) (concl th) &&
       can (find_term ((=) `x30v:int64`)) (concl th))) THEN
    CONV_TAC TAUT);;


let S2N_RB2_VER2_TAC =
  s2n_rb2_guard (fun w -> is_forall w &&
     can (find_term ((=) `cvb:byte`)) w)
   (GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
         can (find_term ((=) `word_or (cvb:byte) (word 1)`)) (concl th)
      then MP_TAC (MP (SPEC `i:num` th) (ASSUME `1 <= i /\ i < 8`))
      else failwith "ver") THEN
    MP_TAC (MP (SPECL [`cvb:byte`; `i:num`] S2N_RB2H_OR1_BIT)
                (ASSUME `1 <= i /\ i < 8`)) THEN
    CONV_TAC TAUT);;


let S2N_RB2_IO_TAC sv =
  let l = vsubst [sv,`s:armstate`]
            `read (memory :> bytes(io:int64,iol:num)) s` in
  s2n_rb2_guard (fun w -> can (find_term ((=) l)) w)
   (FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = l && rand(concl th) = `st1:num`
      then REWRITE_TAC[th] THEN FIRST_ASSUM ACCEPT_TAC
      else failwith "io"));;


(* the read cursor of buffer_in after s2n_recv_in_init when the fragment    *)
(* is not complete: word_add (word off) (word(ucnt + m))                    *)

let S2N_RB2_RC_FAIL_TAC sv =
  let at t = vsubst [sv,`s:armstate`] t in
  let l = at `read (memory :> bytes32 (word_add (conn:int64) (word 1696))) s`
    in
  let r = `word_add (word off:int32) (word(ucnt + m))` in
  s2n_rb2_guard (fun w -> match w with
      Comb(Comb(Const("=",_),l'),Comb(Const("word",_),_)) -> l' = l
    | _ -> false)
   (FIRST_ASSUM(fun th ->
      if concl th = mk_eq(l,r) then
        REWRITE_TAC[th] THEN CONV_TAC WORD_RULE
      else failwith "rc"));;


(* the code of the error: the facts are those of the abbreviation erii of   *)
(* the code before the call of s2n_recv_in_init                             *)

let S2N_RB2_ERRNO_TAC sv =
  let at t = vsubst [sv,`s:armstate`] t in
  let errno_tm = at `read (memory :> bytes32(word_add (tlsb:int64)
                        (word tls_s2n_errno))) s` in
  s2n_rb2_guard (fun w -> can (find_term ((=) errno_tm)) w)
   (FIRST_ASSUM(fun th ->
      if concl th = mk_eq(errno_tm,`erii:int32`) then REWRITE_TAC[th]
      else failwith "errno") THEN
    FIRST_ASSUM ACCEPT_TAC);;


(* the bits 1 to 7 of the version byte: unchanged *)

let S2N_RB2_VER_TAC sv =
  let at t = vsubst [sv,`s:armstate`] t in
  let l = at `read (memory :> bytes8(word_add (conn:int64) (word 3586))) s` in
  s2n_rb2_guard (fun w -> is_forall w && can (find_term ((=) l)) w)
   (GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if concl th = mk_eq(l,`word_or (cvb:byte) (word 1)`)
      then REWRITE_TAC[th] else failwith "ver") THEN
    MATCH_MP_TAC (SPECL [`cvb:byte`; `i:num`] S2N_RB2H_OR1_BIT) THEN
    FIRST_ASSUM ACCEPT_TAC);;


(* The paths of BODY2 after the call of s2n_recv_buffer_in and the lemma of *)
(* the uniform outcome: the fragment is not complete (RBI failed: the       *)
(* return -1 after s2n_recv_in_init) or it is (the tail)                    *)

let S2N_RB2_FAIL_END_TAC sv =
  EXISTS_TAC `m:num` THEN EXISTS_TAC `off:num` THEN
  EXISTS_TAC `MAX (val(bhwm:int32)) (off + (ucnt + m))` THEN
  FIRST_ASSUM(fun th ->
    if concl th = `ucnt + m < val(len:int16)` then REWRITE_TAC[th]
    else failwith "case") THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_RB2_OFF_TAC; S2N_RB2_MAX_TAC;
             S2N_RB2_RC_FAIL_TAC sv; S2N_RB2_ERRNO_TAC sv;
             S2N_RB2_VER_TAC sv]);;


let S2N_RB2_SUCC_END_TAC sv =
  EXISTS_TAC `m:num` THEN EXISTS_TAC `off:num` THEN
  EXISTS_TAC `MAX (val(bhwm:int32)) (off + (ucnt + m))` THEN
  FIRST_ASSUM(fun th ->
    if concl th = `~(ucnt + m < val(len:int16))` then REWRITE_TAC[th]
    else failwith "case") THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_RB2_OFF_TAC; S2N_RB2_MAX_TAC;
             S2N_RB2_RC_TAC sv; S2N_RB2_IG_TAC sv; S2N_RB2_IO_TAC sv;
             S2N_RB2_TAILPOST_TAC; S2N_RB2_VER2_TAC]);;


(* The end of a path (the final state of the heap callee, the facts of the   *)
(* allocator, the conjuncts that are assumptions, and the end tactic of the *)
(* path for the others), the two paths and the whole proof: the facts at the *)
(* entry, the rewind of the view, the receive, the uniform outcome of the *)
(* receive and the case of the length *)

let S2N_RB2_FINAL_TAC (end_tac:term->tactic) : tactic =
  W(fun (asl,w) ->
    let sv = rand w in
    S2N_RB2H_FINAL_STATE_TAC sv THEN S2N_RB2H_FILTER_FACTS_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN end_tac sv);;


let S2N_RB2_FAIL_PATH_TAC =
  S2N_RB2_OUTCOME_TAC true THEN S2N_RB2H_B2_RUN2_TAC THEN
  S2N_RB2_RII_FACTS_TAC THEN S2N_RB2_RII_CASE_TAC true THEN
  S2N_RB2H_AUTOK (S2N_RB2_RII_TAC true) THEN S2N_RB2H_B2_RUN3_TAC THEN
  S2N_RB2_FINAL_TAC S2N_RB2_FAIL_END_TAC;;


let S2N_RB2_SUCC_PATH_TAC =
  S2N_RB2_OUTCOME_TAC false THEN S2N_RB2H_B2_RUN2_TAC THEN
  S2N_RB2_RII_FACTS_TAC THEN S2N_RB2_RII_CASE_TAC false THEN
  S2N_RB2H_AUTOK (S2N_RB2_RII_TAC false) THEN S2N_RB2H_B2_RUN3_TAC THEN
  S2N_RB2_TAILCALL_TAC THEN S2N_RB2_FINAL_TAC S2N_RB2_SUCC_END_TAC;;


let S2N_RB2_MAIN_TAC =
  S2N_RB2H_B2_PRE2_TAC THEN S2N_RB2H_B2_START_TAC THEN
  S2N_RB2H_B2_RUN1_TAC THEN S2N_RB2H_B2_LS_TAC THEN S2N_RB2H_B2_RUN1_TAC THEN
  S2N_RB2H_B2_PEER_ALL_TAC THEN
  S2N_RB2H_AUTOK S2N_RB2_RBI_TAC THEN
  W(fun (asl,w) -> S2N_RB2_USE_U_TAC (rand w)) THEN
  ASM_CASES_TAC `ucnt + m < val(len:int16)` THENL
   [S2N_RB2_FAIL_PATH_TAC; S2N_RB2_SUCC_PATH_TAC];;


let S2N_RFH_BODY2 = prove(S2N_RFH_BODY2_STMT, S2N_RB2_MAIN_TAC);;
