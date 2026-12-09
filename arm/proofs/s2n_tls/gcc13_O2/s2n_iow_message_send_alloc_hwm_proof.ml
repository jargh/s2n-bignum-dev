(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_iow_message_send_alloc_hwm_spec.ml, the       *)
(* statement of s2n_handshake_message_send for an empty out with the high    *)
(* water mark of out on success. It is the proof of the statement of         *)
(* s2n_iow_message_send_alloc_spec.ml (s2n_iow_message_send_alloc_proof.ml,  *)
(* whose structure, lemmas and tactics it copies under the prefixes          *)
(* S2N_IOMH_ and S2N_IOMHL_, so that both files can be loaded in one         *)
(* session) with the contract of the records of the loop with the high water *)
(* mark, s2n_record_write_writev_contract3_gcc13_O2 of                       *)
(* s2n_record_write_hwm_spec.ml, in place of contract2 (the instance of      *)
(* contract2 for TLS_ALERT, which the proof did not use, is gone), and the   *)
(* mark carried through the two lemmas:                                      *)
(*                                                                           *)
(*  - S2N_IOMH_LOOP, the loop of the later records on the fair flush         *)
(*    (s2n_iow_flush_fair_wb_spec.ml, the callback contract                  *)
(*    s2n_send_contract_of1 of s2n_io_fair.ml) with the stack region of the  *)
(*    statement, (sk + n) + 4368 bytes, has the mark ohwm of out in its      *)
(*    precondition (and val ohwm <= val osize) and, at its first exit, the   *)
(*    mark s2n_records_hwm_gcc13_O2 rcd nxt sv (val owc) (val ohwm) of the   *)
(*    fragments, which is at most val osize: each iteration writes a record  *)
(*    with the clause of contract3 (the new mark is the larger of the old    *)
(*    one and the write cursor plus the length of the record), and the fair  *)
(*    flush leaves the mark as it is and the cursors 0;                      *)
(*                                                                           *)
(*  - S2N_IOMH_FIRST, the first iteration, calls s2n_record_writev through   *)
(*    the contract s2n_iow_writev_contract3_gcc13_O2 (the allocation of out; *)
(*    the mark is the length of the first record), s2n_stuffer_skip_read and *)
(*    the fair flush, and goes on with S2N_IOMH_LOOP for the other records   *)
(*    with the mark of the first one (the mark of the fragments is that of   *)
(*    S2N_IOMH_LOOP with the write cursor 0 for the rest), or ends the       *)
(*    message after one record (the mark is its length).                     *)
(*                                                                           *)
(* S2N_IOMH_FLUSH_WIDE is the theorem of the fair flush with its frame       *)
(* widened to the stack region of the caller (ENSURES_FRAME_SUBSUMED), so    *)
(* that the frames of the lemmas contain syntactically the window of the     *)
(* flush, whatever n is; the tactics S2N_IOMHL_ are the loop lemma's (the    *)
(* frames use the symbolic windows of the stack, whose containment is shown  *)
(* by lemmas); S2N_IOMH_SUB_TAC is S2N_HMS_SUB_TAC without the rewriting by  *)
(* equations whose left side is a variable (c = word(pc +                    *)
(* data_s2n_null_cipher), cfg = word 0), which would turn the antecedents of *)
(* the callee into facts about other terms than those of the assumptions,    *)
(* with the windows of the stack normalised and the frames subsumed with the *)
(* containment of a window word_sub x (word s') in word_sub x (word s)       *)
(* (S2N_IOMH_CONTAINED_SUB, which ALLOC_CONTAINED_TAC of alloc_call.ml does  *)
(* not have). The main proof follows the paths of the committed one for      *)
(* QUIC off.                                                                 *)
(*                                                                           *)
(* The other clauses of the statement come from the callees without a lemma  *)
(* of their own: 48 <= n is an antecedent of the fair flush; for the null    *)
(* cipher the AEAD context actx of the key is as before (the clause of       *)
(* contract3, the same clause in the contract of the first record,           *)
(* s2n_iow_writev_contract3_aead_gcc13_O2 of                                 *)
(* s2n_iow_writev_alloc_aead_spec.ml, and the chain through S2N_IOMH_LOOP);  *)
(* the flags byte of handshake.io is the old one with the tainted bit set    *)
(* (the post of s2n_stuffer_raw_read, outside the frames of the lemmas);     *)
(* wire_bytes_out is wbo plus m and reader_warning_out is 0 in the outcome   *)
(* of the failed flush of the first record (the flush with the counter, and  *)
(* the precondition, which no callee changes).                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_message_send_alloc_hwm_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_flush_fair_wb_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The facts of contract3 (the hypothesis of the form                        *)
(* s2n_record_write_writev_contract3_gcc13_O2 ..., whose context and fields  *)
(* are those of contract2): the helpers s2n_rwh_parts and s2n_rwh_assume_all *)
(* of s2n_record_write_helpers.ml for contract3. The larger of two numbers   *)
(* is at most c if both are (ARITH_RULE has MAX).                            *)
(* ------------------------------------------------------------------------- *)

let s2n_iomh_parts th =
  let ctxth,rest2 = CONJ_PAIR
    (REWRITE_RULE[s2n_record_write_writev_contract3_gcc13_O2] th) in
  let fieldsth,call = CONJ_PAIR rest2 in
  CONJUNCTS(REWRITE_RULE[s2n_record_write_writev_ctx2_gcc13_O2] ctxth),
  CONJUNCTS(REWRITE_RULE[s2n_record_write_writev_fields2_gcc13_O2] fieldsth),
  call;;

let s2n_iomh_assume_all th =
  let ctxparts,fparts,call = s2n_iomh_parts th in
  let sl8 = find (fun th -> concl th = `sl = 8`) ctxparts in
  MAP_EVERY ASSUME_TAC ([el 0 ctxparts; el 1 ctxparts] @ fparts),
  SUBST_ALL_TAC sl8,
  call;;

let S2N_IOMH_MAX_LE = ARITH_RULE
  `!a b c. a <= c /\ b <= c ==> MAX a b <= c`;;

let S2N_IOMH_MAX_0 = ARITH_RULE `!n. MAX 0 n = n`;;

let S2N_IOMH_MAX_0_ADD = ARITH_RULE `!n. MAX 0 (0 + n) = n`;;

(* The mark after a record of the loop: the larger of the mark before and   *)
(* the write cursor plus the length of the record (the clause of contract3), *)
(* as a 32-bit word, and the facts about it that the loop needs.            *)

let S2N_IOMHL_HWMT =
  let l = mk_comb(`LENGTH:byte list->num`,S2N_HMS_RC1) in
  let owcl = mk_binop `(+):num->num->num` `val(owc:int32)` l in
  mk_comb(`word:num->int32`,
          mk_binop `MAX:num->num->num` `val(ohwm:int32)` owcl);;

let S2N_IOMHL_HWM_FACTS_TAC =
  let l = mk_comb(`LENGTH:byte list->num`,S2N_HMS_RC1) in
  let owcl = mk_binop `(+):num->num->num` `val(owc:int32)` l in
  let mxt = mk_binop `MAX:num->num->num` `val(ohwm:int32)` owcl in
  let le = mk_binop `(<=):num->num->bool` mxt `val(osize:int32)` in
  SUBGOAL_THEN le ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IOMH_MAX_LE THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`val:int32->num`,S2N_IOMHL_HWMT),mxt))
   ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC le THEN ARITH_TAC;
    ALL_TAC];;

(* The assumptions about the mark are in the form of the fragments the      *)
(* induction hypothesis gives; the goal is unfolded to the form with MAP,   *)
(* so that they are put in that form too (the equations of the outputs get  *)
(* it from the goal by the rewriting of the final state).                   *)

let S2N_IOMHL_NORM_TAC =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_records_hwm_gcc13_O2")) (concl th)
    then REWRITE_RULE[S2N_HMS_FRAGS_W0] th else th);;

(* The null clause of the AWS-LC part of an outcome, c = word(pc +           *)
(* data_s2n_null_cipher) ==> aeadv m' actx = aeadv ma actx: from the        *)
(* clauses of the callees (implications with the same antecedent, which are  *)
(* used as equations once the antecedent is assumed, and the equations of    *)
(* the contract of the first record), by rewriting.                          *)

let S2N_IOMHL_NULL_EQS_TAC =
  W(fun (asl,w) ->
    let ctm = `(c:int64) = word(pc + data_s2n_null_cipher)` in
    let cth = snd(find (fun (_,th) -> concl th = ctm) asl) in
    let eqs = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("==>",_),a'),b) when a' = ctm && is_eq b -> MP th cth
      | _ -> failwith "no") asl in
    ASM_REWRITE_TAC eqs);;

let S2N_IOMHL_NULL_TAC = DISCH_TAC THEN S2N_IOMHL_NULL_EQS_TAC;;

(* The existential of the AWS-LC part of the outcome of a loop: the region  *)
(* is the one read, the frame is the chain of the frames of the calls, and  *)
(* the clauses of the cipher (the AEAD context for a cipher that is not the *)
(* null cipher, and as before for the null cipher).                         *)

let S2N_IOMHL_AEAD_TAC =
  W(fun (asl,w) ->
    let _,bod = dest_exists w in
    let n = lhand(lhand bod) in
    EXISTS_TAC n THEN CONJ_TAC THENL
     [REFL_TAC;
      CONJ_TAC THENL
       [s2n_rwh_aead_chain_tac;
        CONJ_TAC THENL [ASM_REWRITE_TAC[]; S2N_IOMHL_NULL_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a block that is apart from address 0 does not wrap around the end *)
(* of the address space; the sum of a word and a numeral; the length of the  *)
(* record of a null cipher; the first chunk of a message.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_IOMH_NOWRAP = prove
 (`!(a:int64) n. nonoverlapping (a,n) (word 0,1) ==> val a + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nonoverlapping; DIMINDEX_64; nonoverlapping_modulo;
              NOT_EXISTS_THM; VAL_WORD_0] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `val(a:int64) + n <= 2 EXP 64` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`2 EXP 64 - val(a:int64)`; `0`]) THEN
  SUBGOAL_THEN `2 EXP 64 - val(a:int64) < n` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 1`; CONG; ADD_CLAUSES] THEN
  SUBGOAL_THEN `val(a:int64) + (2 EXP 64 - val a) = 2 EXP 64` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_REFL; MOD_0; EXP_EQ_0; ARITH_EQ]);;

let S2N_IOMH_WORD_ADD_VAL = prove
 (`!(x:int32) k. word_add x (word k) = word(val x + k)`,
  REWRITE_TAC[WORD_ADD; WORD_VAL]);;

let S2N_IOMH_LENGTH_RECORD_N = prove
 (`!(ct:byte) (v:int16) (d:byte list) kk. LENGTH d = kk
     ==> LENGTH(tls_record (ct,v,d)) = kk + 5`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_record; tls_vector; LENGTH; LENGTH_APPEND; LENGTH_TLS_UINT;
              tls_u16] THEN ASM_ARITH_TAC);;

let S2N_IOMH_CHUNKS_FIRST = prove
 (`!mx (xl:byte list).
     0 < LENGTH xl
     ==> s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl) 0 =
         CONS (SUB_LIST(0,MIN (LENGTH xl) mx) xl)
              (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl - 1)
                (MIN (LENGTH xl) mx))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`mx:num`; `xl:byte list`; `LENGTH(xl:byte list) - 1`; `0`]
              S2N_HMS_CHUNKS_CONS) THEN
  ASM_REWRITE_TAC[SUB_0; ADD_CLAUSES] THEN
  SUBGOAL_THEN `SUC(LENGTH(xl:byte list) - 1) = LENGTH xl` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fair flush with its stack window widened to the window of the caller: *)
(* the region (word_sub stackpointer (word sk),sk + 4272) below the frame of *)
(* the caller (the stack pointer of the call is stackpointer + 4272).        *)
(* ------------------------------------------------------------------------- *)

let S2N_IOMH_WIN_CONTAINED = prove
 (`!(x:int64) sk n.
     n <= sk + 4144 /\ sk + 4272 < 2 EXP 64
     ==> contained (word_sub (word_add x (word 4272)) (word(128 + n)),128 + n)
                   (word_sub x (word sk),sk + 4272)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub (word_add x (word 4272)) (word(128 + n)))
                         (word_sub x (word sk)):int64 = word((sk + 4144) - n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_SUB] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `((sk + 4144) - n) MOD 2 EXP 64 = (sk + 4144) - n` SUBST1_TAC
  THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_IOMH_FLUSH_WIDE_STMT =
  let st = S2N_IOW_FLUSH_FAIR_WB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs,bod = strip_forall st in
  let skv = `sk:num` in
  let old_pair = `(word_sub stackpointer (word(128 + n)):int64,128 + n)`
  and new_pair = `(word_sub stackpointer (word sk):int64,sk + 4272)` in
  let old_b = `128 + n <= val(stackpointer:int64)` in
  let new_b = `n <= sk + 4144 /\
               sk + 4272 <= val(word_add stackpointer (word 4272):int64)` in
  let t1 = s2n_sfv_rep [old_pair,new_pair; old_b,new_b] bod in
  let t2 = s2n_sfv_rep
   [`aligned 16 (stackpointer:int64)`,
    `aligned 16 (word_add stackpointer (word 4272):int64)`;
    `read SP s = (stackpointer:int64)`,
    `read SP s = word_add stackpointer (word 4272):int64`] t1 in
  let h,e = dest_imp t2 in
  list_mk_forall(vs @ [skv], mk_imp(list_mk_conj(conjuncts h),e));;

let S2N_IOMH_FLUSH_WIDE = prove(S2N_IOMH_FLUSH_WIDE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `sk + 4272 < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `word_add stackpointer (word 4272):int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`conn:int64`; `blocked:int64`; `cfl:int32`; `odata:int64`; `osize:int32`;
    `orc:int32`; `owc:int32`; `ohwm:int32`; `p:byte list`; `wbo:int64`;
    `sendf:int64`; `ctx:int64`; `st:num`; `pc:num`; `returnaddress:int64`;
    `word_add stackpointer (word 4272):int64`; `tga:int64`; `errf:int64`;
    `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `io:int64`;
    `iol:num`; `outp:num->byte list`; `intr:num->num`;
    `inp:num->byte list`; `fair:bool`; `n:num`]
   S2N_IOW_FLUSH_FAIR_WB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_HMS_ALL_CONTAINED THEN
      EXISTS_TAC `(word_sub stackpointer (word sk):int64,sk + 4272)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_IOMH_WIN_CONTAINED THEN
      ASM_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      STRIP_TAC THEN
      FIRST_X_ASSUM(fun th ->
        if lhand(concl th) =
           `~(conn:int64 = word 0) /\ ~(blocked:int64 = word 0)`
        then MP_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN NONOVERLAPPING_TAC];
    DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    W(fun (asl,w) ->
      let bth = snd(find (fun (_,th) ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "ensures"
        with Failure _ -> false) asl) in
      EXISTS_TAC (rand(concl bth)) THEN CONJ_TAC THENL
       [ALL_TAC; ACCEPT_TAC bth]) THEN
    ASM_CASES_TAC `conn:int64 = word 0 \/ blocked:int64 = word 0` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[MAYCHANGE] THEN
    REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THEN
           TRY(MATCH_ACCEPT_TAC SUBSUMED_REFL)) THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN MATCH_MP_TAC S2N_IOMH_WIN_CONTAINED THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The loop of the later records, from its header (at loop1), on the fair    *)
(* flush: S2N_HMS_LOOP for the fair flush without alert (w = word 0), with   *)
(* the stack region of sk' + 4368 bytes (sk' is sk + n at the uses: the      *)
(* window below the frames of the callees of the function is sk' + 4272      *)
(* bytes, of which the fair flush has 128 + n; n <= sk' + 4144), and         *)
(* inp(read (memory :> bytes(io,iol)) s) = inp st on both exits.             *)
(* ------------------------------------------------------------------------- *)

let S2N_IOMH_LOOP_STMT =
 `!conn ct blocked cfl cfg fflags sendf ctx cv1 odata osize idata
   irc iwc xl mx rcd nxt sa sl io iol outp intr ovr mfl htype mode spv ip cp
   spp cpar cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a kv ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   pc sp tga errf eloc mmf slf tlsb ea el ev sk (inp:num->byte list)
   (fair:bool) (n:num).
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\ sk + 4272 <= val sp /\ n <= sk + 4144 /\
     48 <= n /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\
     (~(sendf = word 0)
      ==> s2n_send_contract_of1 fair sendf n pc tga tlsb ea el ev eloc ctx
           io iol inp outp intr) /\
     s2n_record_write_writev_contract3_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn ct cfg ovr mfl htype mode spv ip cp spp cpar
      cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a kv cv1 mx rcd nxt
      sa sl /\
     ~(conn = word 0) /\ ~(blocked = word 0) /\ ~(odata = word 0) /\
     ~bit 17 cfl /\ ~(idata = word 0) /\ val idata + LENGTH xl <= 2 EXP 64 /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val odata + val osize <= 2 EXP 64 /\
     val(irc:int32) + LENGTH xl = val(iwc:int32) /\
     PAIRWISE nonoverlapping
      [word_sub sp (word(sk + 4272)),sk + 4368; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; odata,val osize;
       cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4; ka,kl;
       cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size; idata,LENGTH xl] /\
     ALLPAIRS nonoverlapping
      [word_sub sp (word(sk + 4272)),sk + 4368; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; odata,val osize;
       cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4; ka,kl;
       idata,LENGTH xl]
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALLPAIRS nonoverlapping
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size]
      [word 0,1; word pc,libs2n_size; ea,el] /\
     (~(cfg = word 0)
      ==> ALL (nonoverlapping (cfg,s2n_config_size))
           [word_sub sp (word(sk + 4272)),sk + 4368; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize;
            cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
            ka,kl; cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            c,s2n_cipher_size; idata,LENGTH xl])
     ==> !f wr orc owc ohwm p wbo sv st ma.
           wr < LENGTH xl /\ LENGTH xl - wr <= f /\
           val orc <= val owc /\ val owc <= val osize /\
           val ohwm <= val osize /\
           LENGTH p = val owc - val orc /\
           (~(c = word(pc + data_s2n_null_cipher))
            ==> aeadv ma actx = SOME(a,kv)) /\
           val owc + MIN (LENGTH xl - wr) mx +
           (if c = word(pc + data_s2n_null_cipher) then 5 else 22) <=
           val osize
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s =
                     word(pc + s2n_handshake_message_send_loop1) /\
                     read SP s = sp /\
                     read X19 s = conn /\ read X20 s = word(LENGTH xl) /\
                     read X21 s = word wr /\
                     read X22 s = word_add conn (word 1872) /\
                     read X23 s = blocked /\ read X24 s = word(val ct) /\
                     read X25 s = word_add sp (word 80) /\
                     read (memory :> bytes64(word_add sp (word 80))) s =
                     idata /\
                     read (memory :> bytes64(word_add sp (word 88))) s =
                     word(LENGTH xl) /\
                     read (memory :> bytelist(idata,LENGTH xl)) s = xl /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__handshake__io__read_cursor))) s =
                     word(val(irc:int32) + wr) /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__handshake__io__write_cursor))) s =
                     iwc /\
                     read (memory :> bytes32 conn) s = cfl /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__config))) s = cfg /\
                     (~(cfg = word 0)
                      ==> read (memory :> bytes8 cfg) s = fflags /\
                          read (memory :> bytes32(word_add cfg
                                 (word s2n_config__send_buffer_size_override)))
                               s = ovr) /\
                     read (memory :> bytes8(word_add conn
                            (word s2n_connection__reader_warning_out))) s =
                     word 0 /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__send))) s = sendf /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__send_io_context))) s =
                     ctx /\
                     read (memory :> bytes(word_add conn (word 4),1748)) s =
                     cv1 /\
                     read (memory :> bytes16(word_add conn
                       (word s2n_connection__max_outgoing_fragment_length)))
                       s =
                     mfl /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__handshake__handshake_type))) s =
                     htype /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__mode))) s = mode /\
                     read (memory :> bytes8(word_add conn
                       (word s2n_connection__server_protocol_version))) s =
                     spv /\
                     read (memory :> bytes8(word_add conn
                       (word s2n_connection__actual_protocol_version))) s =
                     word 34 /\
                     read (memory :> bytes64(word_add conn
                       (word s2n_connection__initial))) s = ip /\
                     read (memory :> bytes64(word_add conn
                       (word s2n_connection__client))) s = cp /\
                     read (memory :> bytes64(word_add conn
                       (word s2n_connection__server))) s = spp /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__out))) s = odata /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__blob__size))) s =
                     osize /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__read_cursor))) s =
                     orc /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__write_cursor))) s =
                     owc /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__high_water_mark))) s =
                     ohwm /\
                     read (memory :> bytelist(word_add odata (word(val orc)),
                                              val owc - val orc)) s = p /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__wire_bytes_out))) s = wbo /\
                     read (memory :> bytes(sa,sl)) s = sv /\
                     read (memory :> bytes(io,iol)) s = st /\
                     read (memory :> bytes64 cpar) s = cs /\
                     read (memory :> bytes64(word_add cs
                       (word s2n_cipher_suite__record_alg))) s = ra /\
                     read (memory :> bytes64 ra) s = c /\
                     read (memory :> bytes32(word_add ra
                       (word s2n_record_algorithm__hmac_alg))) s = word 0 /\
                     read (memory :> bytes32(word_add ra
                       (word s2n_record_algorithm__flags))) s = flg /\
                     read (memory :> bytes64(word(pc + got_s2n_null_cipher)))
                     s =
                     word(pc + data_s2n_null_cipher) /\
                     read (memory :> bytes32(word(pc + data_s2n_null_cipher)))
                     s =
                     word 0 /\
                     read (memory :> bytes64(word_add
                       (word(pc + data_s2n_null_cipher))
                       (word s2n_cipher__io__stream__encrypt))) s =
                     word(pc + s2n_stream_cipher_null_endecrypt) /\
                     read (memory :> bytes64
                       (word(pc + got_s2n_unknown_protocol_version))) s =
                     word(pc + data_s2n_unknown_protocol_version) /\
                     read (memory :> bytes8
                       (word(pc + data_s2n_unknown_protocol_version))) s =
                     word 0 /\
                     read (memory :> bytes32 c) s = cty /\
                     read (memory :> bytes8(word_add c
                       (word s2n_cipher__io__aead__fixed_iv_size))) s = fiv /\
                     read (memory :> bytes8(word_add c
                       (word s2n_cipher__io__aead__record_iv_size))) s = riv /\
                     read (memory :> bytes8(word_add c
                       (word s2n_cipher__io__aead__tag_size))) s = tag /\
                     read (memory :> bytes64(word_add c
                       (word s2n_cipher__io__aead__encrypt))) s = encf /\
                     read (memory :> bytelist(ivp,12)) s = ivb /\
                     read (memory :> bytes64(word_add keyp
                       (word s2n_session_key__evp_aead_ctx))) s = actx /\
                     read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal)))
                     s =
                     slf /\
                     read (memory :> bytes(ka,kl)) s = ma /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes64(word(pc + got_errno_location)))
                          s = errf /\
                     read (memory :> bytes64(word(pc + got_memmove))) s =
                     mmf /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. read PC s =
                     word(pc + s2n_handshake_message_send_loop1_exit1) /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__read_cursor))) s =
                     word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__write_cursor))) s =
                     word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__high_water_mark))) s =
                     word(s2n_records_hwm_gcc13_O2 rcd nxt sv (val owc)
                           (val ohwm)
                           (s2n_handshake_fragments_gcc13_O2 ct
                             (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags)
                               (word 0)
                             (s2n_handshake_chunks_gcc13_O2 mx xl f wr))) /\
                     s2n_records_hwm_gcc13_O2 rcd nxt sv (val owc) (val ohwm)
                      (s2n_handshake_fragments_gcc13_O2 ct
                        (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags)
                          (word 0)
                        (s2n_handshake_chunks_gcc13_O2 mx xl f wr)) <=
                     val osize /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__handshake__io__read_cursor))) s =
                     iwc /\
                     read (memory :> bytes32 blocked) s = word 0 /\
                     read (memory :> bytes8(word_add conn
                            (word s2n_connection__reader_warning_out))) s =
                     word 0 /\
                     read (memory :> bytes32 conn) s = cfl /\
                     inp(read (memory :> bytes(io,iol)) s) = inp st /\
                     outp(read (memory :> bytes(io,iol)) s) =
                     APPEND (outp st)
                      (APPEND p
                        (s2n_records_gcc13_O2 rcd nxt sv
                          (s2n_handshake_fragments_gcc13_O2 ct
                            (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags)
                              (word 0)
                            (s2n_handshake_chunks_gcc13_O2 mx xl f wr)))) /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__wire_bytes_out))) s =
                     word_add wbo
                      (word(LENGTH p +
                            LENGTH(s2n_records_gcc13_O2 rcd nxt sv
                             (s2n_handshake_fragments_gcc13_O2 ct
                               (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags)
                               (word 0) (s2n_handshake_chunks_gcc13_O2 mx xl f
                                   wr))))) /\
                     read (memory :> bytes(sa,sl)) s =
                     s2n_record_state_gcc13_O2 nxt sv
                      (s2n_handshake_fragments_gcc13_O2 ct
                        (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags) (word 0)
                        (s2n_handshake_chunks_gcc13_O2 mx xl f wr)) /\
                     read (memory :> bytes(word_add conn (word 4),1748)) s =
                     cv1 /\
                     (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                           aead_frame aeadv blkv cipv ko ma {actx} {} {} m' /\
                           (~(c = word(pc + data_s2n_null_cipher))
                            ==> aeadv m' actx = SOME(a,kv)) /\
                           (c = word(pc + data_s2n_null_cipher)
                            ==> aeadv m' actx = aeadv ma actx)) \/
                     read PC s =
                     word(pc + s2n_handshake_message_send_loop1_exit2) /\
                     inp(read (memory :> bytes(io,iol)) s) = inp st /\
                     ?m. outp(read (memory :> bytes(io,iol)) s) =
                         APPEND (outp st)
                          (SUB_LIST(0,m)
                            (APPEND p
                              (s2n_records_gcc13_O2 rcd nxt sv
                                (s2n_handshake_fragments_gcc13_O2 ct
                                  (bit 2 cfl \/
                                   ~(cfg = word 0) /\ bit 1 fflags) (word 0)
                                  (s2n_handshake_chunks_gcc13_O2 mx xl f
                                    wr))))))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X21; X30] ,,
                 MAYCHANGE [memory :> bytes(word_sub sp (word(sk + 4272)),sk +
                   4272);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(blocked,4);
                            memory :> bytes(conn,4);
                            memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__out__read_cursor),12);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__reader_warning_out),1);
                            memory :> bytes(word_add conn
                             (word s2n_connection__handshake__io__read_cursor),
                                            4);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__wire_bytes_out),8);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(odata,val osize);
                            memory :> bytes(sa,sl);
                            memory :> bytes(ka,kl)])`;;

(* the fair loop lemma: introduction *)
let S2N_IOMHL_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `ct:byte`; `blocked:int64`; `cfl:int32`; `cfg:int64`;
    `fflags:byte`; `sendf:int64`; `ctx:int64`; `cv1:num`; `odata:int64`;
    `osize:int32`; `idata:int64`; `irc:int32`; `iwc:int32`;
    `xl:byte list`; `mx:num`; `rcd:num->byte->byte list->byte list`;
    `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`; `io:int64`;
    `iol:num`; `outp:num->byte list`; `intr:num->num`; `ovr:int32`;
    `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
    `cp:int64`; `spp:int64`; `cpar:int64`; `cs:int64`; `ra:int64`;
    `c:int64`; `flg:int32`; `cty:int32`; `fiv:byte`; `riv:byte`;
    `tag:byte`; `ivp:int64`; `ivb:byte list`; `keyp:int64`; `actx:int64`;
    `encf:int64`; `a:num`; `kv:byte list`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4272 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `errf:int64`; `eloc:int64`;
    `mmf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `sk:num`; `inp:num->byte list`; `fair:bool`; `n:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; PAIRWISE; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spbig,rest = CONJ_PAIR rest in
    let nbig,rest = CONJ_PAIR rest in
    let n48,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let sc,rest = CONJ_PAIR rest in
    let wvc,rest = CONJ_PAIR rest in
    let facts,sl8,_ = s2n_iomh_assume_all wvc in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spbig THEN ASSUME_TAC nbig THEN ASSUME_TAC n48 THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC errc THEN ASSUME_TAC mmc THEN
    ASSUME_TAC sc THEN ASSUME_TAC wvc THEN facts THEN
    STRIP_ASSUME_TAC rest THEN sl8) THEN
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `wr < LENGTH(xl:byte list)` THEN
    UNDISCH_TAC `LENGTH(xl:byte list) - wr <= 0` THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`wr:num`; `orc:int32`; `owc:int32`; `ohwm:int32`;
    `p:byte list`; `wbo:int64`; `sv:num`; `st:num`; `ma:num`] THEN
  STRIP_TAC;;

(* the fair loop lemma: the numeric facts of the iteration *)
let S2N_IOMHL_SETUP_TAC =
  ABBREV_TAC `k = MIN (LENGTH(xl:byte list) - wr) mx` THEN
  SUBGOAL_THEN `0 < k /\ k <= LENGTH(xl:byte list) - wr /\ k <= mx /\
                k < 2 EXP 16` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    MAP_EVERY UNDISCH_TAC [`0 < mx`; `mx < 2 EXP 16`;
                           `wr < LENGTH(xl:byte list)`] THEN
    REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(xl:byte list) < 2 EXP 32 /\ wr < 2 EXP 32 /\
                val(irc:int32) + wr + k <= val(iwc:int32) /\
                wr + k <= LENGTH xl /\
                wr + LENGTH xl - wr <= LENGTH xl /\ k < 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `iwc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(irc:int32) + LENGTH(xl:byte list) = val(iwc:int32)`;
      `k <= LENGTH(xl:byte list) - wr`; `wr < LENGTH(xl:byte list)`;
      `k < 2 EXP 16`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(val(irc:int32) + wr):int32) = val irc + wr /\
                val(word k:int32) = k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONJ_TAC THEN
    MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `iwc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(irc:int32) + wr + k <= val(iwc:int32)`; `k < 2 EXP 32`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(odata:int64) + val(owc:int32) + 5 < 2 EXP 64`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `5 <= (if c:int64 = word(pc + data_s2n_null_cipher)
                        then 5 else 22)` MP_TAC THENL
     [COND_CASES_TAC THEN ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(owc:int32) + k +
       (if c:int64 = word(pc + data_s2n_null_cipher) then 5 else 22) <=
       val(osize:int32)`;
      `val(odata:int64) + val(osize:int32) <= 2 EXP 64`; `0 < k`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add idata (word 0):int64) + LENGTH(xl:byte list) <=
                2 EXP 64` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_HMS_FIELDS_TAC
   [`(word pc:int64),libs2n_size`;
    `(word(pc + libs2n_data):int64),libs2n_data_size`;
    `(tlsb:int64),libs2n_tls_size`; `(ea:int64),(el:num)`;
    `(ka:int64),(kl:num)`; `(conn:int64),s2n_connection_size`;
    `(odata:int64),val(osize:int32)`; `(io:int64),(iol:num)`;
    `(eloc:int64),4`; `(blocked:int64),4`;
    `(cs:int64),s2n_cipher_suite_size`;
    `(ra:int64),s2n_record_algorithm_size`; `(c:int64),s2n_cipher_size`;
    `(idata:int64),LENGTH(xl:byte list)`;
    `(word_sub (stackpointer:int64) (word sk):int64),sk + 4368`];;

(* the stack region split (the window of the allocator below the frame)     *)
let S2N_IOMHL_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4272):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 4368 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HMS_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]);;

(* the call of s2n_record_writev (contract3) at s7, in the offset form *)
let S2N_IOMHL_WVCALL_TAC =
  FIRST_ASSUM(fun th ->
    match strip_comb(concl th) with
      Const("s2n_record_write_writev_contract3_gcc13_O2",_),args
        when el 17 args = `ct:byte` ->
        let th' = CONJUNCT2(CONJUNCT2
          (REWRITE_RULE[s2n_record_write_writev_contract3_gcc13_O2] th)) in
        MP_TAC(SPECL [`word_add stackpointer (word 4352):int64`;
                      `idata:int64`;
                      `xl:byte list`; `wr:num`; `LENGTH(xl:byte list) - wr`;
                      `cfl:int32`; `odata:int64`; `osize:int32`; `orc:int32`;
                      `owc:int32`; `ohwm:int32`; `sv:num`; `ma:num`;
                      `read X30 s7`; `read SP s7`] th')
    | _ -> NO_TAC) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
  ANTS_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC S2N_RWH_NONZERO THEN EXISTS_TAC `16` THEN
        CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC] THEN NO_TAC) THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
  ARM_BIGSTEP_TAC S2N_HMS_EX "s8" THEN S2N_HMS_WIDEN_ASM_TAC;;

(* frame subsumption with the windows of the stack (symbolic sk) *)
let S2N_IOMHL_SUBSUMED_ASSIGNS_TAC =
  MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
  (MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
   CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV THEN NO_TAC) ORELSE
  CONV_TAC(BINOP_CONV(RAND_CONV COMPONENT_CANON_CONV)) THEN
  REPEAT(MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS) THEN
  TRY(MATCH_ACCEPT_TAC SUBSUMED_ASSIGNS_SUBCOMPONENT) THEN
  GEN_REWRITE_TAC (BINOP_CONV o TRY_CONV)
   [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
    ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  (CONTAINED_TAC ORELSE
   (REWRITE_TAC[GSYM contained] THEN ALLOC_CONTAINED_TAC));;

let S2N_IOMHL_SUBSUMED_MAYCHANGE_TAC =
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
    S2N_IOMHL_SUBSUMED_ASSIGNS_TAC) gl in
  MATCH_ACCEPT_TAC SUBSUMED_TRIVIAL ORELSE (
  CONV_TAC(BINOP_CONV MAYCHANGE_CANON_CONV) THEN
  TRY(MATCH_MP_TAC lemma_start THEN CONJ_TAC THENL
       [MAYCHANGE_IDEMPOT_TAC THEN NO_TAC; CONJ_TAC] THEN
      REPEAT(MATCH_MP_TAC lemma_step THEN CONJ_TAC) THEN
      DISCH_THEN(K ALL_TAC)) THEN
  ((POP_ASSUM_LIST(K ALL_TAC) THEN tac) ORELSE tac));;

let S2N_IOMHL_MONOTONE_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_IOMHL_SUBSUMED_MAYCHANGE_TAC;;

let S2N_IOMHL_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_IOMHL_MONOTONE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_IOMHL_MONOTONE_TAC]) THEN
  ASM_REWRITE_TAC[];;

(* the call of the fair flush (wide window) at s19 *)
let S2N_IOMHL_FLUSH_TAC k =
  let rc1 = S2N_HMS_RC1 in
  let l = mk_comb(`LENGTH:byte list->num`,rc1) in
  let owcl = mk_binop `(+):num->num->num` `val(owc:int32)` l in
  let wowcl = mk_comb(`word:num->int32`,owcl) in
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_HMS_EX,
    S2N_IOMH_FLUSH_WIDE)
   [`conn:int64`; `blocked:int64`; `cfl:int32`; `odata:int64`;
    `osize:int32`; `orc:int32`; wowcl; S2N_IOMHL_HWMT;
    mk_binop `APPEND:byte list->byte list->byte list` `p:byte list` rc1;
    `wbo:int64`; `sendf:int64`; `ctx:int64`; `st:num`; `pc:num`;
    `read X30 s`; `stackpointer:int64`; `tga:int64`; `errf:int64`;
    `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `io:int64`; `iol:num`; `outp:num->byte list`; `intr:num->num`;
    `inp:num->byte list`; `fair:bool`; `n:num`; `sk:num`] k THEN
  TRY s2n_rwh_view_back_tac;;

(* the back edge: the induction hypothesis for the offset wr + k, an empty  *)
(* out (cursors 0), no alert and the state after the flush                  *)
let S2N_IOMHL_IH_TAC =
  SUBGOAL_THEN `read (memory :> bytelist(word_add odata (word 0),0)) s23 =
                [] /\
                read (memory :> bytelist(odata,0)) s23 = []`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]; ALL_TAC] THEN
  W(fun (asl,w) ->
    let rhs_of l = rhs(concl(snd(find (fun (_,th) ->
      is_eq(concl th) && lhand(concl th) = l) asl))) in
    let wbo1 = rhs_of
      `read (memory :> bytes64 (word_add conn (word 2104))) s23`
    and sv2 = rhs_of `read (memory :> bytes(sa:int64,8)) s23` in
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`wr + k:num`; `word 0:int32`; `word 0:int32`;
      S2N_IOMHL_HWMT; `[]:byte list`; wbo1; sv2;
      `read (memory :> bytes(io,iol)) s23`;
      `read (memory :> bytes(ka,kl)) s23`] o
     check (fun th -> is_forall(concl th) && free_in `f:num` (concl th)))) THEN
  ASM_REWRITE_TAC[VAL_WORD_0; LE_0; LE_REFL; SUB_REFL; LENGTH] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`LENGTH(xl:byte list) - wr <= SUC f`; `0 < k`]
      THEN ARITH_TAC;
      S2N_HMS_NEXT_ROOM_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[LE_REFL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_HMS_EX "s24";;

(* the ends of the paths of the loop body (no alert: w = word 0) *)
let S2N_IOMHL_UNFOLD_TAC =
  S2N_HMS_UNFOLD_TAC THEN
  REWRITE_TAC[s2n_flush_alerts_gcc13_O2; S2N_HMS_FRAGS_W0; APPEND;
              s2n_records_gcc13_O2; s2n_record_state_gcc13_O2;
              s2n_records_hwm_gcc13_O2];;

let S2N_IOMHL_IHOK_TAC =
  S2N_IOMHL_FINAL_TAC THEN DISJ1_TAC THEN S2N_IOMHL_NORM_TAC THEN
  S2N_IOMHL_UNFOLD_TAC THEN
  REWRITE_TAC[S2N_HMS_FRAGS_W0; APPEND; GSYM APPEND_ASSOC; LENGTH_APPEND;
              ADD_CLAUSES; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC; S2N_IOMHL_AEAD_TAC];;

let S2N_IOMHL_IHERR_TAC k =
  let sv = mk_var("s"^string_of_int k,`:armstate`) in
  let otm = vsubst [sv,`s:armstate`]
    `outp (read (memory :> bytes (io:int64,iol:num)) s):byte list` in
  S2N_IOMHL_FINAL_TAC THEN DISJ2_TAC THEN
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = otm) asl) in
    let r = rhs(concl th) in
    let l = rand(lhand r) in
    let mv = rand(rand(rator(rand r))) in
    EXISTS_TAC (mk_binop `(+):num->num->num`
                  (mk_comb(`LENGTH:byte list->num`,l)) mv)) THEN
  S2N_IOMHL_UNFOLD_TAC THEN
  REWRITE_TAC[APPEND_ASSOC] THEN
  REWRITE_TAC[S2N_HMS_SUB_LIST_APPEND_RIGHT] THEN
  REWRITE_TAC[APPEND_ASSOC];;

let S2N_IOMHL_EXIT_TAC =
  SUBGOAL_THEN `LENGTH(xl:byte list) <= wr + k` ASSUME_TAC THENL
   [UNDISCH_TAC `~(wr + k < LENGTH(xl:byte list))` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word(val(irc:int32) + wr + k):int32 = iwc` ASSUME_TAC THENL
   [SUBGOAL_THEN `val(irc:int32) + wr + k = val(iwc:int32)` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`LENGTH(xl:byte list) <= wr + k`; `wr + k <= LENGTH(xl:byte list)`;
        `val(irc:int32) + LENGTH(xl:byte list) = val(iwc:int32)`] THEN
      ARITH_TAC;
      REWRITE_TAC[WORD_VAL]];
    ALL_TAC] THEN
  S2N_IOMHL_FINAL_TAC THEN DISJ1_TAC THEN S2N_IOMHL_UNFOLD_TAC THEN
  REWRITE_TAC[MATCH_MP S2N_HMS_CHUNKS_NIL
               (ASSUME `LENGTH(xl:byte list) <= wr + k`)] THEN
  REWRITE_TAC[MAP; APPEND_NIL; s2n_records_gcc13_O2;
              s2n_record_state_gcc13_O2; s2n_records_hwm_gcc13_O2; APPEND;
              GSYM APPEND_ASSOC; LENGTH_APPEND] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONJUNCT1 LENGTH; ADD_CLAUSES] THEN
  TRY(CONJ_TAC THENL
       [AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC]) THEN
  S2N_IOMHL_AEAD_TAC;;

let S2N_IOMHL_FLERR_TAC =
  ARM_STEPS_TAC S2N_HMS_EX [21] THEN
  S2N_IOMHL_FINAL_TAC THEN DISJ2_TAC THEN
  W(fun (asl,w) ->
    let l = lhand(snd(dest_exists w)) in
    EXISTS_TAC(rand(rand(rator(rand l))))) THEN
  S2N_IOMHL_UNFOLD_TAC THEN REWRITE_TAC[APPEND_ASSOC] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SUB_LIST_APPEND_LEFT THEN
  REWRITE_TAC[LENGTH_APPEND] THEN
  (ARITH_TAC ORELSE
   (FIRST_ASSUM(fun th -> if (is_binary "<=" (concl th) ||
                              is_binary "<" (concl th)) &&
                             lhand(concl th) = `m:num`
                          then MP_TAC th else NO_TAC) THEN
    MP_TAC(ASSUME `LENGTH(p:byte list) = val(owc:int32) - val(orc:int32)`)
    THEN REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC));;

(* one iteration of the loop, from the header, and the lemma *)
let S2N_IOMHL_BODY_TAC =
  S2N_IOMHL_PREP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN s2n_rwh_view_ghost_tac THEN
  ARM_STEPS_TAC S2N_HMS_EX (1--7) THEN
  S2N_HMS_WVARGS_TAC THEN S2N_IOMHL_WVCALL_TAC THEN
  TRY s2n_rwh_view_back_tac THENL
   [ARM_STEPS_TAC S2N_HMS_EX (9--12) THEN
    S2N_IOMHL_FINAL_TAC THEN DISJ2_TAC THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL];
    ALL_TAC] THEN
  S2N_HMS_AFTER_WV_TAC THEN S2N_HMS_FLUSH_FACTS_TAC THEN
  S2N_IOMHL_HWM_FACTS_TAC THEN S2N_IOMHL_FLUSH_TAC 20 THENL
   [ARM_STEPS_TAC S2N_HMS_EX (21--23) THEN S2N_HMS_TEST_TAC THENL
     [S2N_IOMHL_IH_TAC THENL
       [S2N_IOMHL_IHOK_TAC; S2N_IOMHL_IHERR_TAC 24];
      S2N_IOMHL_EXIT_TAC];
    S2N_IOMHL_FLERR_TAC];;

let S2N_IOMH_LOOP = prove
 (S2N_IOMH_LOOP_STMT,
  S2N_IOMHL_INTRO_TAC THEN S2N_IOMHL_SETUP_TAC THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THENL
   [REWRITE_TAC[ASSUME `cfg:int64 = word 0`] THEN S2N_IOMHL_BODY_TAC;
    REWRITE_TAC[ASSUME `~(cfg:int64 = word 0)`] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(cfg:int64 = word 0)`)) THEN
    REWRITE_TAC[ASSUME `~(cfg:int64 = word 0)`] THEN STRIP_TAC THEN
    MAP_EVERY (fun x -> s2n_rwh_field_fact_gen `cpar:int64` x
                          `(cfg:int64),s2n_config_size`)
     [`(sa:int64),8`; `(ivp:int64),12`;
      `(word_add (keyp:int64) (word 8):int64),8`] THEN
    S2N_IOMHL_BODY_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Frames with the windows of the stack: the window of K3 (sk bytes of the   *)
(* allocator and the 4272 of the callees below the frame of the function) is *)
(* inside the region of the lemma, which has the n bytes of the callback in  *)
(* addition; ALLOC_CONTAINED_TAC of alloc_call.ml does not have that case of *)
(* two windows word_sub x (word s') and word_sub x (word s), so that the     *)
(* tactics that use it are copied with the case added.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_IOMH_CONTAINED_SUB = prove
 (`!(x:int64) s s' m k.
     s' <= s /\ s < 2 EXP 64 /\ (s - s') + m <= k
     ==> contained (word_sub x (word s'),m) (word_sub x (word s),k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub x (word s')) (word_sub x (word s)):int64 =
                word(s - s')` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_SUB] THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(s - s') MOD 2 EXP 64 = s - s'` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_IOMH_CONTAINED_SUB2 = prove
 (`!(x:int64) s s' j m k.
     s' <= s /\ k < 2 EXP 64 /\ ((s - s') + j) + m <= k
     ==> contained (word_add (word_sub x (word s')) (word j),m)
                   (word_sub x (word s),k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add (word_sub x (word s')) (word j))
                         (word_sub x (word s)):int64 = word((s - s') + j)`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_SUB] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `((s - s') + j) MOD 2 EXP 64 = (s - s') + j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_IOMH_ALLOC_CONTAINED_TAC =
  FIRST
   [ALLOC_CONTAINED_TAC;
    W(fun (asl,w) ->
      match w with
        Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
             Comb(Comb(Const(",",_),b),n)) ->
          (match a,b with
             Comb(Comb(Const("word_sub",_),x),Comb(Const("word",_),s')),
             Comb(Comb(Const("word_sub",_),x'),Comb(Const("word",_),s))
               when x = x' ->
               MATCH_MP_TAC S2N_IOMH_CONTAINED_SUB THEN
               REPEAT CONJ_TAC THEN FIRST [ARITH_TAC; ASM_ARITH_TAC]
           | Comb(Comb(Const("word_add",_),
                       Comb(Comb(Const("word_sub",_),x),
                            Comb(Const("word",_),s'))),
                  Comb(Const("word",_),j)),
             Comb(Comb(Const("word_sub",_),x'),Comb(Const("word",_),s))
               when x = x' ->
               MATCH_MP_TAC S2N_IOMH_CONTAINED_SUB2 THEN
               REPEAT CONJ_TAC THEN FIRST [ARITH_TAC; ASM_ARITH_TAC]
           | _ -> NO_TAC)
      | _ -> NO_TAC)];;

let S2N_IOMH_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_IOMH_ALLOC_CONTAINED_TAC in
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

let S2N_IOMH_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_IOMH_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_IOMH_FINAL_STATE_TAC sv =
  S2N_HMS_IDEMPOT_TAC THEN
  S2N_HMS_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (fun (_,th) -> is_frame_between sb sv th) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_IOMH_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_IOMH_FINAL_TAC =
  W(fun (asl,w) -> S2N_IOMH_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[];;

(* ALLOC_REBASE_TAC with the frames subsumed by S2N_IOMH_SUBSUMED_TAC *)

let S2N_IOMH_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_IOMH_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

(* word_add x (word_sub (word k) (word(y + k))) = word_sub x (word y): the *)
(* form that NORMALIZE_RELATIVE_ADDRESS_CONV gives to the window of the     *)
(* lemma at the stack pointer of the call, for the same numeral k           *)

let S2N_IOMH_STACK_NORM2_CONV =
  let lemma = prove
   (`!x:int64 y k. word_add x (word_sub (word k) (word(y + k))) =
                   word_sub x (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_add",_),x),
           Comb(Comb(Const("word_sub",_),Comb(Const("word",_),k)),
                Comb(Const("word",_),
                     Comb(Comb(Const("+",_),y),k'))))
        when k = k' && is_numeral k && type_of x = `:int64` ->
          ISPECL [x; y; k] lemma
    | _ -> failwith "S2N_IOMH_STACK_NORM2_CONV";;

let S2N_IOMH_SUB_TAC (execth,subth) =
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
    let th0 = CONV_RULE(DEPTH_CONV S2N_IOMH_STACK_NORM2_CONV)
                (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                  (SPECL ilist subth)) in
    S2N_HMS_IDEMPOT_TAC THEN
    S2N_HMS_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (fun th -> not(is_contract th) && not(is_eq(concl th)
                   && is_var(lhand(concl th)))) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL; PAIRWISE;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_HMS_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_HMS_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_IOMH_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_HMS_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* The first iteration of the loop, from its header (at loop1, with the      *)
(* register and memory facts of the loop lemma for the offset 0), with out   *)
(* empty: the call of the contract of s2n_record_writev for the empty out,   *)
(* s2n_stuffer_skip_read and the fair flush, then the loop lemma             *)
(* S2N_IOMH_LOOP for the other records. The hypotheses are those of the      *)
(* statement of s2n_iow_message_send_alloc_hwm_spec.ml for ~(conn = word 0), *)
(* the message is not empty, and its precondition (no cursors, no QUIC). The *)
(* post gives the exits of the loop (loop1_exit1 and loop1_exit2) with the   *)
(* outcomes of the statement.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_IOMH_FIRST_STMT =
 `!conn ct blocked cfl cfg fflags sendf ctx cv1 ob h1 ohwm idata irc iwc xl
   mx rcd nxt sa sl io iol outp intr ovr mfl htype mode spv ip cp spp cpar cs
   ra c flg cty fiv riv tag ivp ivb keyp actx encf a kv ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   h cont wbo sv st ma regions align (heap_repr:H->armstate->bool) live alloc
   free fm ff msf sk pc sp tga errf eloc mmf slf tlsb ea el ev
   (inp:num->byte list) (fair:bool) (n:num).
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\ (sk + n) + 4272 <= val sp /\ 48 <= n /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(sendf = word 0)
      ==> s2n_send_contract_of1 fair sendf n pc tga tlsb ea el ev eloc ctx
           io iol inp outp intr) /\
     s2n_record_write_writev_contract3_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn ct cfg ovr mfl htype mode spv ip cp spp cpar
      cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a kv cv1 mx rcd nxt
      sa sl /\
     s2n_iow_writev_contract3_aead_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf msf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL regions align heap_repr live alloc free fm ff
      sk conn ct cfg ovr mfl htype mode spv ip cp spp cpar cs ra c flg cty
      fiv riv tag ivp ivb keyp actx encf a kv cv1 mx rcd nxt sa sl /\
     alloc h (s2n_iow_bufsize_gcc13_O2 mfl ovr htype) = (ob,h1) /\
     ~(conn = word 0) /\ ~(blocked = word 0) /\ ~(ct = word 20) /\
     ~(ct = word 23) /\ ~bit 17 cfl /\ ~bit 2 cfl /\
     ~(~(cfg = word 0) /\ bit 1 fflags) /\
     c = word(pc + data_s2n_null_cipher) /\
     ~(idata = word 0) /\ 0 < LENGTH xl /\ val idata + LENGTH xl <= 2 EXP 64 /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val(irc:int32) + LENGTH xl = val(iwc:int32) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       word_sub sp (word((sk + n) + 4272)),(sk + n) + 4368;
       tlsb,libs2n_tls_size]
      regions /\
     ALL (nonoverlapping
           (word_sub sp (word((sk + n) + 4272)),(sk + n) + 4368))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     PAIRWISE nonoverlapping
      [word_sub sp (word((sk + n) + 4272)),(sk + n) + 4368;
       tlsb,libs2n_tls_size; conn,s2n_connection_size;
       cpar,s2n_crypto_parameters_size; io,iol;
       eloc,4; blocked,4; ka,kl; cs,s2n_cipher_suite_size;
       ra,s2n_record_algorithm_size; c,s2n_cipher_size;
       idata,LENGTH xl] /\
     ALLPAIRS nonoverlapping
      [conn,s2n_connection_size;
       cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
       ka,kl; idata,LENGTH xl]
      (CONS (word 0,1)
       (CONS (word pc,libs2n_size)
        (CONS (word(pc + libs2n_data),libs2n_data_size)
         (CONS (ea,el) regions)))) /\
     ALLPAIRS nonoverlapping
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size]
      (CONS (word 0,1)
       (CONS (word pc,libs2n_size) (CONS (ea,el) regions))) /\
     (~(cfg = word 0)
      ==> ALL (nonoverlapping (cfg,s2n_config_size))
           (CONS (word_sub sp (word((sk + n) + 4272)),(sk + n) + 4368)
            (CONS (tlsb,libs2n_tls_size)
             (CONS (conn,s2n_connection_size)
              (CONS (cpar,s2n_crypto_parameters_size)
               (CONS (io,iol)
                (CONS (eloc,4)
                 (CONS (blocked,4)
                  (CONS (ka,kl)
                   (CONS (cs,s2n_cipher_suite_size)
                    (CONS (ra,s2n_record_algorithm_size)
                     (CONS (c,s2n_cipher_size)
                      (CONS (idata,LENGTH xl)
                       regions)))))))))))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_message_send_loop1) /\
               read SP s = sp /\
               read X19 s = conn /\ read X20 s = word(LENGTH xl) /\
               read X21 s = word 0 /\
               read X22 s = word_add conn (word 1872) /\
               read X23 s = blocked /\ read X24 s = word(val ct) /\
               read X25 s = word_add sp (word 80) /\
               read (memory :> bytes64(word_add sp (word 80))) s = idata /\
               read (memory :> bytes64(word_add sp (word 88))) s =
               word(LENGTH xl) /\
               read (memory :> bytelist(idata,LENGTH xl)) s = xl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               irc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               iwc /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes8 cfg) s = fflags /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__send_buffer_size_override))) s =
                    ovr) /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_warning_out))) s =
               word 0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send))) s = sendf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send_io_context))) s = ctx /\
               read (memory :> bytes(word_add conn (word 4),1748)) s = cv1 /\
               read (memory :> bytes16(word_add conn
                 (word s2n_connection__max_outgoing_fragment_length))) s =
               mfl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               spv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               word 34 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__high_water_mark))) s =
               ohwm /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_out))) s = wbo /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64 cpar) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__hmac_alg))) s = word 0 /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__stream__encrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               read (memory :> bytes64
                      (word(pc + got_s2n_unknown_protocol_version))) s =
               word(pc + data_s2n_unknown_protocol_version) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_unknown_protocol_version))) s =
               word 0 /\
               read (memory :> bytes32 c) s = cty /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__fixed_iv_size))) s = fiv /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__record_iv_size))) s = riv /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__tag_size))) s = tag /\
               read (memory :> bytes64(word_add c
                      (word s2n_cipher__io__aead__encrypt))) s = encf /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytes64(word_add keyp
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = ma /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (read PC s = word(pc + s2n_handshake_message_send_loop1_exit1)
                 /\
                read (memory :> bytes32 blocked) s = word 0 /\
                ~(ob = word 0) /\ heap_repr h1 s /\
                live h1 = CONS (ob,s2n_iow_bufsize_gcc13_O2 mfl ovr htype)
                  (live h) /\
                read (memory :> bytes64(word_add conn
                       (word s2n_connection__out))) s = ob /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__blob__size))) s =
                         word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__blob__allocated))) s =
                         word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                bit 0 (read (memory :> bytes8(word_add conn
                       (word s2n_connection__out__blob__growable))) s) /\
                read (memory :> bytes8(word_add conn
                       (word s2n_connection__out__alloced))) s = word 3 /\
                inp(read (memory :> bytes(io,iol)) s) = inp st /\
                outp(read (memory :> bytes(io,iol)) s) =
                APPEND (outp st)
                (s2n_records_gcc13_O2 rcd nxt sv
                (s2n_handshake_fragments_gcc13_O2 ct F (word 0)
                (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl) 0))) /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__read_cursor))) s = word 0 /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__write_cursor))) s = word 0 /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__high_water_mark))) s =
                word(s2n_records_hwm_gcc13_O2 rcd nxt sv 0 0
                  (s2n_handshake_fragments_gcc13_O2 ct F (word 0)
                    (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl) 0))) /\
                s2n_records_hwm_gcc13_O2 rcd nxt sv 0 0
                  (s2n_handshake_fragments_gcc13_O2 ct F (word 0)
                    (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl) 0)) <=
                s2n_iow_bufsize_gcc13_O2 mfl ovr htype /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__handshake__io__read_cursor))) s =
                         iwc /\
                read (memory :> bytes8(word_add conn
                       (word s2n_connection__reader_warning_out))) s = word 0
                         /\
                read (memory :> bytes32 conn) s = cfl /\
                read (memory :> bytes64(word_add conn
                       (word s2n_connection__wire_bytes_out))) s =
                word_add wbo
                 (word(LENGTH(s2n_records_gcc13_O2 rcd nxt sv
                                  (s2n_handshake_fragments_gcc13_O2 ct F (word
                                    0)
                                    (s2n_handshake_chunks_gcc13_O2 mx xl
                                      (LENGTH xl) 0))))) /\
                read (memory :> bytes(sa,sl)) s =
                s2n_record_state_gcc13_O2 nxt sv
                 (s2n_handshake_fragments_gcc13_O2 ct F (word 0)
                   (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl) 0)) /\
                read (memory :> bytes(word_add conn (word 4),1748)) s = cv1 /\
                (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      aead_frame aeadv blkv cipv ko ma {actx} {} {} m' /\
                      (c = word(pc + data_s2n_null_cipher)
                       ==> aeadv m' actx = aeadv ma actx)) \/
                read PC s = word(pc + s2n_handshake_message_send_loop1_exit2)
                  /\
                (read (memory :> bytes(io,iol)) s = st /\
                inp(read (memory :> bytes(io,iol)) s) = inp st /\
                ((heap_repr h s /\
                   read (memory :> bytes64(word_add conn (word
                     s2n_connection__out))) s =
                   word 0 /\
                   (read (memory :> bytes32(word_add tlsb (word
                     tls_s2n_errno))) s = word S2N_ERR_NULL \/
                    read (memory :> bytes32(word_add tlsb (word
                      tls_s2n_errno))) s = word
                      S2N_ERR_FRAGMENT_LENGTH_TOO_SMALL \/
                    read (memory :> bytes32(word_add tlsb (word
                      tls_s2n_errno))) s = word S2N_ERR_SAFETY)) \/
                  (heap_repr h1 s /\ live h1 = live h /\
                   read (memory :> bytes64(word_add conn (word
                     s2n_connection__out))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                     s = word S2N_ERR_ALLOC) \/
                  (heap_repr h1 s /\ ~(ob = word 0) /\
                   live h1 = CONS (ob,s2n_iow_bufsize_gcc13_O2 mfl ovr htype)
                     (live h) /\
                   read (memory :> bytes64(word_add conn
                          (word s2n_connection__out))) s = ob /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__blob__size))) s =
                            word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__blob__allocated))) s =
                            word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                   bit 0 (read (memory :> bytes8(word_add conn
                          (word s2n_connection__out__blob__growable))) s) /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__out__alloced))) s = word 3 /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__read_cursor))) s = word 0
                            /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__write_cursor))) s = word 0
                            /\
                   read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                     s = word S2N_ERR_RECORD_LIMIT)) \/
                 (heap_repr h1 s /\ ~(ob = word 0) /\
                  live h1 = CONS (ob,s2n_iow_bufsize_gcc13_O2 mfl ovr htype)
                    (live h) /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__out))) s = ob /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__out__blob__size))) s =
                           word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__out__blob__allocated))) s =
                           word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                  bit 0 (read (memory :> bytes8(word_add conn
                         (word s2n_connection__out__blob__growable))) s) /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__out__alloced))) s = word 3 /\
                  read (memory :> bytes32 blocked) s = word 2 /\
                  read (memory :> bytes(word_add conn (word 4),1748)) s = cv1
                    /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__read_cursor))) s
                           =
                  word(val irc + MIN (LENGTH xl) mx) /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s =
                  (if read (memory :> bytes32 eloc) s = word 11
                  then word S2N_ERR_IO_BLOCKED else word S2N_ERR_IO) /\
                  read (memory :> bytes32 conn) s =
                  (if read (memory :> bytes32 eloc) s = word 32
                  then word_or cfl (word 64) else cfl) /\
                  (fair ==> ~(read (memory :> bytes32 eloc) s = word 11)) /\
                  inp(read (memory :> bytes(io,iol)) s) = inp st /\
                  LENGTH(rcd sv ct (SUB_LIST(0,MIN (LENGTH xl) mx) xl)) <=
                  s2n_iow_bufsize_gcc13_O2 mfl ovr htype /\
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        aead_frame aeadv blkv cipv ko ma {actx} {} {} m' /\
                        (c = word(pc + data_s2n_null_cipher)
                         ==> aeadv m' actx = aeadv ma actx)) /\
                  ?m. m < LENGTH(rcd sv ct (SUB_LIST(0,MIN (LENGTH xl) mx) xl))
                    /\
                      outp(read (memory :> bytes(io,iol)) s) =
                      APPEND (outp st) (SUB_LIST(0,m) (rcd sv ct
                        (SUB_LIST(0,MIN (LENGTH xl) mx) xl))) /\
                      read (memory :> bytelist(ob,LENGTH(rcd sv ct
                        (SUB_LIST(0,MIN (LENGTH xl) mx) xl)))) s =
                      rcd sv ct (SUB_LIST(0,MIN (LENGTH xl) mx) xl) /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__out__read_cursor))) s = word
                               m /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__out__write_cursor))) s =
                      word(LENGTH(rcd sv ct (SUB_LIST(0,MIN (LENGTH xl) mx)
                        xl))) /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__out__high_water_mark))) s =
                      word(LENGTH(rcd sv ct (SUB_LIST(0,MIN (LENGTH xl) mx)
                        xl))) /\
                      read (memory :> bytes64(word_add conn
                             (word s2n_connection__wire_bytes_out))) s =
                      word_add wbo (word m) /\
                      read (memory :> bytes8(word_add conn
                             (word s2n_connection__reader_warning_out))) s
                               = word 0) \/
                 (mx < LENGTH xl /\
                  heap_repr h1 s /\ ~(ob = word 0) /\
                  live h1 = CONS (ob,s2n_iow_bufsize_gcc13_O2 mfl ovr htype)
                    (live h) /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__out))) s = ob /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__out__blob__size))) s =
                           word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__out__blob__allocated))) s =
                           word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                  bit 0 (read (memory :> bytes8(word_add conn
                         (word s2n_connection__out__blob__growable))) s) /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__out__alloced))) s = word 3 /\
                  inp(read (memory :> bytes(io,iol)) s) = inp st /\
                  ?m. outp(read (memory :> bytes(io,iol)) s) =
                  APPEND (outp st)
                  (SUB_LIST(0,m)
                         (s2n_records_gcc13_O2 rcd nxt sv
                          (s2n_handshake_fragments_gcc13_O2 ct F (word 0)
                            (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl)
                              0))))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X21; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub sp (word((sk + n) + 4272)),
                                      (sk + n) + 4272);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(blocked,4);
                      memory :> bytes(conn,4);
                      memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                      memory :> bytes(word_add conn (word s2n_connection__out),
                                      40);
                      memory :> bytes(word_add conn
                                  (word s2n_connection__reader_warning_out),1);
                      memory :> bytes(word_add conn
                             (word s2n_connection__handshake__io__read_cursor),
                                      4);
                      memory :> bytes(word_add conn
                                  (word s2n_connection__wire_bytes_out),8);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(sa,sl);
                      memory :> bytes(ka,kl)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* Tactics of the proof of the lemma: the introduction of the hypotheses,    *)
(* the facts about the fields of the crypto parameters, the preparation of   *)
(* the simulation, the call of the contract (whose five failing outcomes end *)
(* the proof at once), the success path (the facts about the new block,      *)
(* skip_read, the flush, the test of the loop, the rest of the message by    *)
(* the loop lemma, or the end of the message).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_IOMH_FIRST_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `ct:byte`; `blocked:int64`; `cfl:int32`; `cfg:int64`;
    `fflags:byte`; `sendf:int64`; `ctx:int64`; `cv1:num`; `ob:int64`;
    `h1:H`; `ohwm:int32`; `idata:int64`; `irc:int32`; `iwc:int32`;
    `xl:byte list`; `mx:num`; `rcd:num->byte->byte list->byte list`;
    `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`; `io:int64`;
    `iol:num`; `outp:num->byte list`; `intr:num->num`; `ovr:int32`;
    `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
    `cp:int64`; `spp:int64`; `cpar:int64`; `cs:int64`; `ra:int64`;
    `c:int64`; `flg:int32`; `cty:int32`; `fiv:byte`; `riv:byte`;
    `tag:byte`; `ivp:int64`; `ivb:byte list`; `keyp:int64`; `actx:int64`;
    `encf:int64`; `a:num`; `kv:byte list`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `h:H`; `cont:int64#num->num`; `wbo:int64`; `sv:num`; `st:num`;
    `ma:num`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `msf:int64`; `sk:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4272 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `errf:int64`; `eloc:int64`;
    `mmf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `inp:num->byte list`; `fair:bool`; `n:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; PAIRWISE; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spbig,rest = CONJ_PAIR rest in
    let n48,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let mc,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let sc,rest = CONJ_PAIR rest in
    let wvc,rest = CONJ_PAIR rest in
    let k3c,rest = CONJ_PAIR rest in
    let alc,rest = CONJ_PAIR rest in
    let facts,sl8,_ = s2n_iomh_assume_all wvc in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spbig THEN ASSUME_TAC n48 THEN ASSUME_TAC model THEN
    ASSUME_TAC mc THEN
    ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC errc THEN ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    ASSUME_TAC sc THEN ASSUME_TAC wvc THEN
    ASSUME_TAC k3c THEN ASSUME_TAC alc THEN facts THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest) THEN sl8);;

let S2N_IOMH_FIELDS_TAC =
  S2N_HMS_FIELDS_TAC
   [`(word pc:int64),libs2n_size`;
    `(word(pc + libs2n_data):int64),libs2n_data_size`;
    `(tlsb:int64),libs2n_tls_size`; `(ea:int64),(el:num)`;
    `(ka:int64),(kl:num)`; `(conn:int64),s2n_connection_size`;
    `(io:int64),(iol:num)`; `(eloc:int64),4`; `(blocked:int64),4`;
    `(cs:int64),s2n_cipher_suite_size`;
    `(ra:int64),s2n_record_algorithm_size`; `(c:int64),s2n_cipher_size`;
    `(idata:int64),LENGTH(xl:byte list)`;
    `(word_sub (stackpointer:int64) (word(sk + n)):int64),(sk + n) + 4368`];;

let S2N_IOMH_FIRST_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4272):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + n) + 4368 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HMS_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_HMS_SNAPSHOT_TAC `s0:armstate`;;

let S2N_IOMH_WVARGS_TAC =
  SUBGOAL_THEN `read (W1 :> bottom_16 :> bottom_8) s7 = ct /\
                read W3 s7 = word 1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    ASM_REWRITE_TAC[S2N_HMS_CT_SUBWORD] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if lhand(concl th) = `read X5 s7`
    then ASSUME_TAC(REWRITE_RULE[WORD_SUB_0;
           MATCH_MP S2N_HMS_ZX2 (ASSUME `LENGTH(xl:byte list) < 2 EXP 32`)] th)
    else NO_TAC);;

let S2N_IOMH_K3CALL_TAC =
  fun (asl,w as g) ->
    let th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("s2n_iow_writev_contract3_aead_gcc13_O2",_),_ -> true
      | _ -> false) asl) in
    let th' = CONJUNCT2(CONJUNCT2
      (REWRITE_RULE[s2n_iow_writev_contract3_aead_gcc13_O2] th)) in
    S2N_IOMH_SUB_TAC (S2N_HMS_EX,th')
     [`word_add stackpointer (word 4352):int64`; `idata:int64`;
      `xl:byte list`; `0`; `LENGTH(xl:byte list)`; `cfl:int32`;
      `ohwm:int32`; `sv:num`; `ma:num`; `h:H`; `cont:int64#num->num`;
      `ob:int64`; `h1:H`; `read X30 s`; `read SP s`] 8 g;;

let S2N_IOMH_FAIL_TAC =
  ARM_STEPS_TAC S2N_HMS_EX (9--12) THEN S2N_IOMH_FINAL_TAC;;

let S2N_IOMH_OBNOV_TAC =
  SUBGOAL_THEN `EX (contained (ob:int64,s2n_iow_bufsize_gcc13_O2 mfl ovr
    htype))
                   (regions:(int64#num)list) /\
                ALL (nonoverlapping (ob:int64,s2n_iow_bufsize_gcc13_O2 mfl ovr
                  htype))
                    ((live:H->(int64#num)list) h)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `h1:H`;
                  `s8:armstate`] ALLOCATOR_MODEL_LIVE) THEN
    ASM_REWRITE_TAC[ALL] THEN
    SUBGOAL_THEN `PAIRWISE nonoverlapping ((live:H->(int64#num)list) h1)`
    MP_TAC THENL
     [FIRST_ASSUM(fun th ->
        if (try fst(dest_const(fst(strip_comb(concl th)))) = "allocator_model"
            with Failure _ -> false)
        then MP_TAC(REWRITE_RULE[allocator_model] th) else NO_TAC) THEN
      DISCH_THEN(MP_TAC o SPECL [`h1:H`; `s8:armstate`] o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[PAIRWISE; ALL] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (ob:int64,s2n_iow_bufsize_gcc13_O2 mfl ovr htype))
       (regions:(int64#num)list)`;;

let S2N_IOMH_ARITH_TAC =
  ABBREV_TAC `k = MIN (LENGTH(xl:byte list)) mx` THEN
  SUBGOAL_THEN `0 < k /\ k <= LENGTH(xl:byte list) /\ k <= mx /\
                k < 2 EXP 16` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    MAP_EVERY UNDISCH_TAC [`0 < mx`; `mx < 2 EXP 16`;
                           `0 < LENGTH(xl:byte list)`] THEN
    REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(xl:byte list) < 2 EXP 32 /\ k < 2 EXP 32 /\
                val(irc:int32) + k <= val(iwc:int32)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `iwc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(irc:int32) + LENGTH(xl:byte list) = val(iwc:int32)`;
      `k <= LENGTH(xl:byte list)`; `k < 2 EXP 16`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word k:int32) = k` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let S2N_IOMH_SKIP_FACTS_TAC =
  SUBGOAL_THEN `~(word_add conn (word 1872):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HMS_NONZERO_OFFSET THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `val(irc:int32) <= val(iwc:int32) /\
                ~(val(iwc:int32) < val(irc:int32) + k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `val(irc:int32) + k <= val(iwc:int32)` THEN ARITH_TAC;
    ALL_TAC];;

let S2N_IOMH_SKIP_TAC k =
  SUBGOAL_THEN (S2N_HMS_AT `read W1 s = word k:int32` (k - 1)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HMS_ZX32 THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_HMS_EX,
    S2N_STUFFER_SKIP_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`word_add conn (word 1872):int64`; `word k:int32`; `irc:int32`;
    `iwc:int32`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_IOMH_AFTER_WV_TAC =
  ARM_STEPS_TAC S2N_HMS_EX (9--11) THEN
  S2N_HMS_FIXREG_TAC `X1` 11
   (MATCH_MP S2N_HMS_ZX2 (ASSUME `k < 2 EXP 32`)) THEN
  S2N_HMS_FIXREG_TAC `X21` 11
   (MATCH_MP S2N_HMS_ZX2 (ASSUME `k < 2 EXP 32`)) THEN
  S2N_IOMH_SKIP_FACTS_TAC THEN
  ARM_STEPS_TAC S2N_HMS_EX [12] THEN
  S2N_PC_TAC[MATCH_MP S2N_HMS_BIT31 (ASSUME `k < 2 EXP 16`)] THEN
  ARM_STEPS_TAC S2N_HMS_EX [13] THEN
  S2N_IOMH_SKIP_TAC 14 THEN
  ARM_STEPS_TAC S2N_HMS_EX (15--18) THEN
  S2N_PC_TAC[] THEN
  ARM_STEPS_TAC S2N_HMS_EX [19];;

let S2N_IOMH_FLUSH_FACTS_TAC =
  let rc1 = `rcd (sv:num) (ct:byte) (SUB_LIST(0,k) (xl:byte list)):byte list`
    in
  let l = mk_comb(`LENGTH:byte list->num`,rc1) in
  SUBGOAL_THEN
    (mk_eq(mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,l)),l))
   ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPECL [`mfl:int16`; `ovr:int32`; `htype:int32`]
                  S2N_IOW_BUFSIZE_BOUND) THEN
    UNDISCH_TAC (mk_binop `(<=):num->num->bool` l
                  `s2n_iow_bufsize_gcc13_O2 mfl ovr htype`) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [l,`L:num`]
    `read (memory :> bytelist(word_add ob (word(val(word 0:int32))),
                              val(word L:int32) - val(word 0:int32))) s19 =
     rcd (sv:num) (ct:byte) (SUB_LIST(0,k) (xl:byte list))`)
   ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_0; WORD_ADD_0; SUB_0]; ALL_TAC];;

(* ---- more tactics ---- *)
let S2N_IOMH_FLUSH_PRE_TAC =
  SUBGOAL_THEN `val(ob:int64) + s2n_iow_bufsize_gcc13_O2 mfl ovr htype <=
                2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IOMH_NOWRAP THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype):int32) =
                s2n_iow_bufsize_gcc13_O2 mfl ovr htype` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MATCH_ACCEPT_TAC(ISPECL [`mfl:int16`; `ovr:int32`; `htype:int32`]
                            S2N_IOW_BUFSIZE_BOUND);
    ALL_TAC] THEN
  ASSUME_TAC(INST_TYPE [`:32`,`:N`] VAL_WORD_0) THEN
  S2N_IOMH_FLUSH_FACTS_TAC THEN
  ASSUME_TAC(ARITH_RULE `n <= (sk + n) + 4144`) THEN
  ASSUME_TAC(SPEC `LENGTH(rcd (sv:num) (ct:byte) (SUB_LIST(0,k) (xl:byte
    list)):byte list)` LE_0);;

let S2N_IOMH_FLUSH_TAC k =
  let rc1 = `rcd (sv:num) (ct:byte) (SUB_LIST(0,k) (xl:byte list)):byte list`
    in
  let l = mk_comb(`LENGTH:byte list->num`,rc1) in
  let wl = mk_comb(`word:num->int32`,l) in
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_HMS_EX,
    S2N_IOMH_FLUSH_WIDE)
   [`conn:int64`; `blocked:int64`; `cfl:int32`; `ob:int64`;
    `word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype):int32`; `word 0:int32`;
    wl; wl; rc1; `wbo:int64`; `sendf:int64`; `ctx:int64`; `st:num`;
    `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`;
    `errf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `io:int64`; `iol:num`; `outp:num->byte list`;
    `intr:num->num`; `inp:num->byte list`; `fair:bool`; `n:num`;
    `sk + n:num`] k THENL
   [REWRITE_TAC[WORD_ADD_0; SUB_0] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC;
     ALL_TAC];;

let S2N_IOMH_AEAD_TAC =
  W(fun (asl,w) ->
    let _,bod = dest_exists w in
    let n = lhand(lhand bod) in
    EXISTS_TAC n THEN CONJ_TAC THENL
     [REFL_TAC;
      CONJ_TAC THENL [s2n_rwh_aead_chain_tac; S2N_IOMHL_NULL_EQS_TAC]]);;

let S2N_IOMH_FLERR_TAC =
  ARM_STEPS_TAC S2N_HMS_EX [21] THEN S2N_IOMH_FINAL_TAC THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  CONJ_TAC THENL
   [MATCH_ACCEPT_TAC S2N_IOMH_WORD_ADD_VAL;
    CONJ_TAC THENL
     [S2N_IOMH_AEAD_TAC;
      EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[ADD_CLAUSES]]];;

let S2N_IOMH_TEST_TAC =
  SUBGOAL_THEN `LENGTH(xl:byte list) MOD 2 EXP 32 = LENGTH xl /\
                k MOD 2 EXP 32 = k` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
     THEN
  S2N_HMS_FIXMEM_TAC
   `read (memory :> bytes32 (word_add conn (word 1896))) s23`
   (SPEC_ALL S2N_IOMH_WORD_ADD_VAL) THEN
  ASM_CASES_TAC `k < LENGTH(xl:byte list)` THEN
  S2N_PC_TAC[MATCH_MP S2N_HMS_ZX32
              (ASSUME `LENGTH(xl:byte list) < 2 EXP 32`);
             MATCH_MP S2N_HMS_ZX32 (ASSUME `k < 2 EXP 32`);
             S2N_WORD_HI_LEMMA; VAL_WORD; DIMINDEX_32];;

(* the record equation of the contract, the length of the first record and
   the room for the next record, and then the two facts are removed (they
   would rewrite the instance of the loop lemma) *)
let S2N_IOMH_RCD_EQ_TAC =
  FIRST_ASSUM(fun th ->
    match strip_comb(concl th) with
      Const("s2n_record_write_writev_contract3_gcc13_O2",_),args
        when el 17 args = `ct:byte` ->
        let ctxth = CONJUNCT1(REWRITE_RULE
          [s2n_record_write_writev_contract3_gcc13_O2] th) in
        let parts = CONJUNCTS(REWRITE_RULE
          [s2n_record_write_writev_ctx2_gcc13_O2] ctxth) in
        let eqth = find (fun th -> is_forall(concl th) &&
                      (try let _,b = strip_forall(concl th) in
                           is_eq b &&
                           lhand b = `rcd (sv:num) (ct:byte) (d:byte list):byte
                             list`
                       with Failure _ -> false)) parts in
        ASSUME_TAC eqth
    | _ -> NO_TAC);;

let S2N_IOMH_REC1_LENGTH_TAC =
  FIRST_ASSUM(fun th ->
   if (try let _,b = strip_forall(concl th) in
           is_eq b && lhand b = `rcd (sv:num) (ct:byte) (d:byte list):byte
             list`
       with Failure _ -> false)
   then
     SUBGOAL_THEN `LENGTH(rcd (sv:num) (ct:byte) (SUB_LIST(0,k) (xl:byte
       list)):byte list) = k + 5` ASSUME_TAC THENL
      [MP_TAC(SPECL [`sv:num`; `SUB_LIST(0,k) (xl:byte list)`] th) THEN
       REWRITE_TAC[s2n_record_writev_record_gcc13_O2] THEN ASM_REWRITE_TAC[]
         THEN
       DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC S2N_IOMH_LENGTH_RECORD_N THEN
       REWRITE_TAC[LENGTH_SUB_LIST; SUB_0] THEN
       ASM_SIMP_TAC[ARITH_RULE `k <= n ==> MIN k n = k`];
       ALL_TAC]
   else NO_TAC);;

let S2N_IOMH_ROOM_TAC =
  S2N_IOMH_RCD_EQ_TAC THEN S2N_IOMH_REC1_LENGTH_TAC THEN
  SUBGOAL_THEN `MIN (LENGTH(xl:byte list) - k) mx + 5 <=
                s2n_iow_bufsize_gcc13_O2 mfl ovr htype` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`MIN (LENGTH(xl:byte list)) mx = k`; `k < LENGTH(xl:byte list)`;
      `LENGTH(rcd (sv:num) (ct:byte) (SUB_LIST(0,k) (xl:byte list)):byte list)
       = k + 5`;
      `LENGTH(rcd (sv:num) (ct:byte) (SUB_LIST(0,k) (xl:byte list)):byte list)
       <= s2n_iow_bufsize_gcc13_O2 mfl ovr htype`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try let _,bd = strip_forall(concl th) in
        is_eq bd && lhand bd = `rcd (sv:num) (ct:byte) (d:byte list):byte list`
    with Failure _ -> false)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `LENGTH(rcd (sv:num) (ct:byte) (SUB_LIST(0,k) (xl:byte
      list)):byte list) = k + 5`));;

let S2N_IOMH_IH_TAC =
  SUBGOAL_THEN `read (memory :> bytelist(word_add ob (word 0),0)) s23 = [] /\
                read (memory :> bytelist(ob,0)) s23 = []`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]; ALL_TAC] THEN
  SUBGOAL_THEN
   `EX (contained (ob:int64,val(word(s2n_iow_bufsize_gcc13_O2 mfl ovr
     htype):int32)))
       ((live:H->(int64#num)list) h1) /\
    ALL (nonoverlapping (ob:int64,val(word(s2n_iow_bufsize_gcc13_O2 mfl ovr
      htype):int32)))
        ((live:H->(int64#num)list) h)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EX; CONTAINED_REFL]; ALL_TAC] THEN
  W(fun (asl,w) ->
    let rhs_of l = rhs(concl(snd(find (fun (_,th) ->
      is_eq(concl th) && lhand(concl th) = l) asl))) in
    let wbo1 = rhs_of
      `read (memory :> bytes64 (word_add conn (word 2104))) s23`
    and sv2 = rhs_of `read (memory :> bytes(sa:int64,8)) s23` in
    MP_TAC(SPECL
     [`conn:int64`; `ct:byte`; `blocked:int64`; `cfl:int32`; `cfg:int64`;
      `fflags:byte`; `sendf:int64`; `ctx:int64`; `cv1:num`; `ob:int64`;
      `word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype):int32`; `idata:int64`;
      `irc:int32`; `iwc:int32`; `xl:byte list`; `mx:num`;
      `rcd:num->byte->byte list->byte list`;
      `nxt:num->byte->byte list->num`; `sa:int64`; `8`; `io:int64`;
      `iol:num`; `outp:num->byte list`; `intr:num->num`; `ovr:int32`;
      `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
      `cp:int64`; `spp:int64`; `cpar:int64`; `cs:int64`; `ra:int64`;
      `c:int64`; `flg:int32`; `cty:int32`; `fiv:byte`; `riv:byte`;
      `tag:byte`; `ivp:int64`; `ivb:byte list`; `keyp:int64`;
      `actx:int64`; `encf:int64`; `a:num`; `kv:byte list`; `ka:int64`;
      `kl:num`; `aeadv:num->int64->(num#byte list)option`;
      `blkv:num->int64->num option`; `cipv:num->int64->C option`;
      `ko:num->K`;
      `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
      `pc:num`; `word_add stackpointer (word 4272):int64`; `tga:int64`;
      `errf:int64`; `eloc:int64`; `mmf:int64`; `slf:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `sk + n:num`;
      `inp:num->byte list`; `fair:bool`; `n:num`] S2N_IOMH_LOOP) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV S2N_IOMH_STACK_NORM2_CONV)) THEN
    REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w) then
        ANTS_TAC THENL
         [ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
          TRY(DISCH_TAC THEN REPEAT CONJ_TAC) THEN NONOVERLAPPING_TAC;
          ALL_TAC]
      else ALL_TAC) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`LENGTH(xl:byte list) - 1`; `k:num`; `word 0:int32`;
      `word 0:int32`;
      `word(LENGTH(rcd (sv:num) (ct:byte) (SUB_LIST(0,k) (xl:byte list))
         :byte list)):int32`;
      `[]:byte list`; wbo1; sv2;
      `read (memory :> bytes(io,iol)) s23`;
      `read (memory :> bytes(ka,kl)) s23`])) THEN
  ASM_REWRITE_TAC[LE_0; LE_REFL; SUB_REFL; LENGTH; ADD_CLAUSES] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `0 < k` THEN UNDISCH_TAC `k <= LENGTH(xl:byte list)` THEN
    ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LE_REFL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_HMS_EX "s24";;

let S2N_IOMH_CFACT_TAC =
  W(fun (asl,w) ->
    let rv = rand w in
    let ceq = ASSUME `c:int64 = word(pc + 1017784)` in
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = rv &&
         can (find_term ((=) `c:int64`)) (lhand(concl th))
      then
        let th' = REWRITE_RULE[ceq] th in
        FIRST [ACCEPT_TAC th'; MP_TAC th' THEN ASM_REWRITE_TAC[]]
      else NO_TAC));;

let S2N_IOMH_PRE_TAC =
  W(fun (asl,w) ->
    let th t = snd(find (fun (_,th) -> concl th = t) asl) in
    let vp = snd(find (fun (_,th) ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_rwh_view_pointers"
      with Failure _ -> false) asl) in
    let view = th `read (memory :> bytes(word_add conn (word 4),1748)) s23 =
      cv1` in
    STRIP_ASSUME_TAC(MATCH_MP S2N_RWH_VIEW_BACK (CONJ vp view))) THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE S2N_IOMH_CFACT_TAC);;
let S2N_IOMH_UNFOLD_TAC =
  REWRITE_TAC[MATCH_MP S2N_IOMH_CHUNKS_FIRST
               (ASSUME `0 < LENGTH(xl:byte list)`)] THEN
  REWRITE_TAC[ASSUME `MIN (LENGTH(xl:byte list)) mx = k`] THEN
  REWRITE_TAC[S2N_HMS_FRAGS_W0; MAP; s2n_records_gcc13_O2;
              s2n_record_state_gcc13_O2; S2N_HMS_RECORDS_APPEND;
              S2N_HMS_STATE_APPEND; s2n_records_hwm_gcc13_O2;
              S2N_IOMH_MAX_0_ADD];;


(* the exits of the loop lemma and the single record exit *)
let S2N_IOMH_LOOPOK_TAC =
  S2N_IOMH_FINAL_TAC THEN DISJ1_TAC THEN S2N_IOMHL_NORM_TAC THEN
  S2N_IOMH_UNFOLD_TAC THEN
  REWRITE_TAC[APPEND; GSYM APPEND_ASSOC; LENGTH_APPEND; ADD_CLAUSES;
              GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; S2N_IOMH_AEAD_TAC];;

let S2N_IOMH_LOOPERR_TAC =
  S2N_IOMH_FINAL_TAC THEN REPEAT DISJ2_TAC THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`MIN (LENGTH(xl:byte list)) mx = k`;
      `k < LENGTH(xl:byte list)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `LENGTH(rcd (sv:num) (ct:byte) (SUB_LIST(0,k) (xl:byte list)):byte
    list) + m` THEN
  S2N_IOMH_UNFOLD_TAC THEN
  REWRITE_TAC[S2N_HMS_FRAGS_W0; APPEND] THEN
  REWRITE_TAC[APPEND_ASSOC] THEN
  REWRITE_TAC[S2N_HMS_SUB_LIST_APPEND_RIGHT] THEN
  REWRITE_TAC[APPEND_ASSOC];;

let S2N_IOMH_SINGLE_TAC =
  S2N_IOMH_FINAL_TAC THEN
  DISJ1_TAC THEN
  SUBGOAL_THEN `LENGTH(xl:byte list) <= k` ASSUME_TAC THENL
   [UNDISCH_TAC `~(k < LENGTH(xl:byte list))` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(irc:int32) + k = val(iwc:int32)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`LENGTH(xl:byte list) <= k`;
      `k <= LENGTH(xl:byte list)`;
      `val(irc:int32) + LENGTH(xl:byte list) = val(iwc:int32)`] THEN
    ARITH_TAC; ALL_TAC] THEN
  S2N_IOMH_UNFOLD_TAC THEN
  REWRITE_TAC[MATCH_MP S2N_HMS_CHUNKS_NIL (ASSUME `LENGTH(xl:byte list) <= k`)]
    THEN
  REWRITE_TAC[MAP; APPEND_NIL; s2n_records_gcc13_O2;
              s2n_record_state_gcc13_O2; s2n_records_hwm_gcc13_O2;
              LENGTH_APPEND; LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[WORD_VAL] THEN
  EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[];;

let S2N_IOMH_FIRST_SUCCESS_TAC =
  S2N_IOMH_OBNOV_TAC THEN S2N_IOMH_ARITH_TAC THEN S2N_IOMH_AFTER_WV_TAC THEN
  S2N_IOMH_FLUSH_PRE_TAC THEN S2N_IOMH_FLUSH_TAC 20 THENL
   [ARM_STEPS_TAC S2N_HMS_EX (21--23) THEN S2N_IOMH_TEST_TAC THENL
     [S2N_IOMH_ROOM_TAC THEN S2N_IOMH_IH_TAC THENL
       [S2N_IOMH_PRE_TAC; S2N_IOMH_LOOPOK_TAC; S2N_IOMH_LOOPERR_TAC];
      S2N_IOMH_SINGLE_TAC];
    S2N_IOMH_FLERR_TAC];;

let S2N_IOMH_FIRST_BODY_TAC =
  S2N_IOMH_FIRST_PREP_TAC THEN s2n_rwh_view_ghost_tac THEN
  ARM_STEPS_TAC S2N_HMS_EX (1--7) THEN
  SUBGOAL_THEN `LENGTH(xl:byte list) < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(ISPEC `iwc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `val(irc:int32) + LENGTH(xl:byte list) = val(iwc:int32)` THEN
    ARITH_TAC; ALL_TAC] THEN
  S2N_IOMH_WVARGS_TAC THEN
  SUBGOAL_THEN `~(word_add stackpointer (word 4352):int64 = word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RWH_NONZERO THEN EXISTS_TAC `16` THEN
    CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `0 + LENGTH(xl:byte list) <= LENGTH xl` ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  S2N_IOMH_K3CALL_TAC THENL
   [S2N_IOMH_FAIL_TAC; S2N_IOMH_FAIL_TAC; S2N_IOMH_FAIL_TAC;
    S2N_IOMH_FAIL_TAC; S2N_IOMH_FAIL_TAC; S2N_IOMH_FIRST_SUCCESS_TAC];;

let S2N_IOMH_FIRST_TAC =
  S2N_IOMH_FIRST_INTRO_TAC THEN S2N_IOMH_FIELDS_TAC THEN
  S2N_HMS_REGIONS_TAC THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THENL
   [REWRITE_TAC[ASSUME `cfg:int64 = word 0`] THEN S2N_IOMH_FIRST_BODY_TAC;
    REWRITE_TAC[ASSUME `~(cfg:int64 = word 0)`] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(cfg:int64 = word 0)`)) THEN
    REWRITE_TAC[ASSUME `~(cfg:int64 = word 0)`] THEN STRIP_TAC THEN
    MAP_EVERY (fun x -> s2n_rwh_field_fact_gen `cpar:int64` x
                          `(cfg:int64),s2n_config_size`)
     [`(sa:int64),8`; `(ivp:int64),12`;
      `(word_add (keyp:int64) (word 8):int64),8`] THEN
    S2N_IOMH_FIRST_BODY_TAC];;

let S2N_IOMH_FIRST = prove
 (S2N_IOMH_FIRST_STMT, S2N_IOMH_FIRST_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main proof of the statement of s2n_iow_message_send_alloc_hwm_spec.ml *)
(* ------------------------------------------------------------------------- *)

(* The preparation of a path (S2N_HMS_PREP_TAC of the committed proof) with  *)
(* the stack region of the statement, (sk + n) + 4368 bytes: the bound on    *)
(* the stack pointer gives the one that the lemma about the offset needs.    *)

let S2N_IOMH_SP_LEMMA = prove
 (`!(sp:int64) m. m + 4368 <= val(word_add sp (word 4368))
                  ==> m + 4272 <= val(word_add sp (word 4272))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  SPEC_TAC(`val(sp:int64)`,`v:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `4368 MOD 2 EXP 64 = 4368 /\ 4272 MOD 2 EXP 64 = 4272`
   (fun th -> REWRITE_TAC[th]) THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_CASES_TAC `v + 4368 < 2 EXP 64` THENL
   [SUBGOAL_THEN `v + 4272 < 2 EXP 64` ASSUME_TAC THENL
     [UNDISCH_TAC `v + 4368 < 2 EXP 64` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC;
    MP_TAC(SPECL [`v:num`; `4368`; `2 EXP 64`] MOD_ADD_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `v < 2 EXP 64` THEN ARITH_TAC]);;

(* The ghosts of the registers that the function preserves do not use the   *)
(* assumptions, which slow them down (about 80 s each with the 280 facts of  *)
(* the statement, 0.4 s without): they are put back afterwards.              *)

let S2N_IOMH_NOASM_TAC tac =
  fun (asl,w as g) ->
    (POP_ASSUM_LIST (K ALL_TAC) THEN tac THEN
     MAP_EVERY (fun (n,th) -> if n = "" then ASSUME_TAC th
                              else LABEL_TAC n th) (rev asl)) g;;

let S2N_IOMH_MAIN_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4368):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + n) + 4368 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HMS_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP S2N_IOMH_SP_LEMMA
   (ASSUME `(sk + n) + 4368 <= val(word_add stackpointer (word 4368):int64)`))
  THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  S2N_IOMH_NOASM_TAC
   (ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
    ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
    ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
    ALLOC_PRESERVED_TAC "x24_init" `X24` THEN
    ALLOC_PRESERVED_TAC "x25_init" `X25` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29`) THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_HMS_SNAPSHOT_TAC `s0:armstate`;;

let S2N_IOMH_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `ct:byte`; `blocked:int64`; `cfl:int32`; `cfg:int64`;
    `fflags:byte`; `sendf:int64`; `ctx:int64`; `cv1:num`; `ob:int64`;
    `h1:H`; `ohwm:int32`; `wbo:int64`; `iodata:int64`; `irc:int32`;
    `iwc:int32`; `iofl:byte`; `xl:byte list`; `mx:num`;
    `rcd:num->byte->byte list->byte list`;
    `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`; `sv:num`;
    `io:int64`; `iol:num`; `st:num`; `outp:num->byte list`;
    `intr:num->num`; `h:H`; `cont:int64#num->num`; `ovr:int32`;
    `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
    `cp:int64`; `spp:int64`; `cpar:int64`; `cs:int64`; `ra:int64`;
    `c:int64`; `flg:int32`; `cty:int32`; `fiv:byte`; `riv:byte`;
    `tag:byte`; `ivp:int64`; `ivb:byte list`; `keyp:int64`; `actx:int64`;
    `encf:int64`; `a:num`; `k:byte list`; `mst:num`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 4368 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `errf:int64`; `eloc:int64`; `mmf:int64`;
    `msf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `inp:num->byte list`; `fair:bool`; `n:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; PAIRWISE; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spbig,rest = CONJ_PAIR rest in
    let n48,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let mc,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let sc,rest = CONJ_PAIR rest in
    let wvc,rest = CONJ_PAIR rest in
    let k3c,rest = CONJ_PAIR rest in
    let alc,rest = CONJ_PAIR rest in
    let facts,sl8,_ = s2n_iomh_assume_all wvc in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spbig THEN ASSUME_TAC n48 THEN ASSUME_TAC model THEN
    ASSUME_TAC mc THEN
    ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC errc THEN ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    ASSUME_TAC sc THEN ASSUME_TAC wvc THEN
    ASSUME_TAC k3c THEN ASSUME_TAC alc THEN facts THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest) THEN sl8);;

(* Facts at s0 for the paths with bytes to send: the low byte of the flags,  *)
(* the length of the message and its contents as a number                    *)

let S2N_IOMH_S0_FACTS_TAC iod =
  let bl = vsubst [iod,`iodata:int64`]
   `read (memory :> bytelist(word_add iodata (word(val(irc:int32))),
                             val(word_sub (iwc:int32) irc))) s0` in
  SUBGOAL_THEN `word_subword (word_subword (word_zx (x1:int64):int32) (0,16)
                  :int16) (0,8):byte = ct` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = `read (W1 :> bottom_16 :> bottom_8) s0`
      then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = `read (memory :> bytes32 conn) s0`
    then ASSUME_TAC(REWRITE_RULE[th]
           (SPECL [`conn:int64`; `s0:armstate`] S2N_HMS_BYTES8_32))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = bl
    then let th' = REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th in
         ASSUME_TAC(CONJUNCT2 th') THEN
         STRIP_ASSUME_TAC(MATCH_MP
           (ARITH_RULE `a:num = b ==> a <= b /\ b <= a`) (CONJUNCT1 th'))
    else NO_TAC);;

(* The first iteration of the loop, at its header in the state before step   *)
(* k: the facts about the registers and the memory in the forms of           *)
(* S2N_IOMH_FIRST, then the lemma as a call of a function that uses the      *)
(* allocator *)

let S2N_IOMH_FIRSTCALL_GEN_TAC callt k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let at tm = vsubst [s,`s:armstate`] tm in
  let lth_tm = `LENGTH(xl:byte list) = val(word_sub (iwc:int32) irc)` in
  SUBGOAL_THEN lth_tm MP_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun lth ->
    let wl = REWRITE_RULE[GSYM lth] (ISPEC `word_sub (iwc:int32) irc`
               (INST_TYPE [`:32`,`:M`; `:64`,`:N`] word_zx)) in
    S2N_HMS_FIXMEM_TAC (at `read X20 s`)
     (CONJ WORD_ZX_ZX_32_64 wl) THEN
    S2N_HMS_FIXMEM_TAC
     (at `read (memory :> bytes64 (word_add stackpointer (word 4360))) s`)
     (CONJ WORD_ZX_ZX_32_64 wl) THEN
    S2N_HMS_FIXMEM_TAC
     (at `read (memory :> bytelist(word_add iodata (word(val(irc:int32))),
                                   val(word_sub (iwc:int32) irc))) s`)
     (GSYM lth) THEN
    S2N_HMS_FIXMEM_TAC (at `read X24 s`)
     (CONJ S2N_HMS_AND255
       (CONJ (ASSUME `word_subword (word_subword (word_zx (x1:int64):int32)
                        (0,16):int16) (0,8):byte = ct`)
             (ISPEC `ct:byte` (INST_TYPE [`:8`,`:M`; `:64`,`:N`] word_zx))))
    THEN
    S2N_HMS_FIXMEM_TAC
     (at `read (memory :> bytes32 (word_add conn (word 1896))) s`)
     S2N_HMS_SUB_SUB THEN
    SUBGOAL_THEN `val(irc:int32) + LENGTH(xl:byte list) = val(iwc:int32) /\
                  0 < LENGTH xl` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[lth; VAL_WORD_SUB_CASES] THEN
      REWRITE_TAC[ASSUME `val(irc:int32) <= val(iwc:int32)`] THEN
      MP_TAC(ASSUME `~(iwc:int32 = irc)`) THEN REWRITE_TAC[GSYM VAL_EQ] THEN
      UNDISCH_TAC `val(irc:int32) <= val(iwc:int32)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(word_add iodata (word(val(irc:int32))):int64) +
                  LENGTH(xl:byte list) <= 2 EXP 64` ASSUME_TAC THENL
     [SUBGOAL_THEN `val(word_add iodata (word(val(irc:int32))):int64) =
                    val iodata + val irc` SUBST1_TAC THENL
       [MATCH_MP_TAC S2N_HMS_VAL_ADD THEN
        MAP_EVERY UNDISCH_TAC
         [`val(irc:int32) + LENGTH(xl:byte list) = val(iwc:int32)`;
          `0 < LENGTH(xl:byte list)`;
          `val(iodata:int64) + val(iwc:int32) <= 2 EXP 64`] THEN
        ARITH_TAC;
        MAP_EVERY UNDISCH_TAC
         [`val(irc:int32) + LENGTH(xl:byte list) = val(iwc:int32)`;
          `val(iodata:int64) + val(iwc:int32) <= 2 EXP 64`] THEN
        ARITH_TAC];
      ALL_TAC] THEN
    callt k);;

(* the arguments of the lemma *)

let S2N_IOMH_FIRST_ARGS =
  [`conn:int64`; `ct:byte`; `blocked:int64`; `cfl:int32`; `cfg:int64`;
      `fflags:byte`; `sendf:int64`; `ctx:int64`; `cv1:num`; `ob:int64`;
      `h1:H`; `ohwm:int32`;
      `word_add iodata (word(val(irc:int32))):int64`; `irc:int32`;
      `iwc:int32`; `xl:byte list`; `mx:num`;
      `rcd:num->byte->byte list->byte list`;
      `nxt:num->byte->byte list->num`; `sa:int64`; `8`; `io:int64`;
      `iol:num`; `outp:num->byte list`; `intr:num->num`; `ovr:int32`;
      `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
      `cp:int64`; `spp:int64`; `cpar:int64`; `cs:int64`; `ra:int64`;
      `c:int64`; `flg:int32`; `cty:int32`; `fiv:byte`; `riv:byte`;
      `tag:byte`; `ivp:int64`; `ivb:byte list`; `keyp:int64`;
      `actx:int64`; `encf:int64`; `a:num`; `k:byte list`; `ka:int64`;
      `kl:num`; `aeadv:num->int64->(num#byte list)option`;
      `blkv:num->int64->num option`; `cipv:num->int64->C option`;
      `ko:num->K`;
      `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
      `h:H`; `cont:int64#num->num`; `wbo:int64`; `sv:num`; `st:num`;
      `mst:num`; `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
      `msf:int64`; `sk:num`; `pc:num`;
      `word_add stackpointer (word 4272):int64`; `tga:int64`; `errf:int64`;
      `eloc:int64`; `mmf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`; `inp:num->byte list`; `fair:bool`; `n:num`];;

let S2N_IOMH_FIRSTCALL_TAC =
  S2N_IOMH_FIRSTCALL_GEN_TAC (fun k ->
    S2N_IOMH_SUB_TAC (S2N_HMS_EX,S2N_IOMH_FIRST) S2N_IOMH_FIRST_ARGS k);;

(* The simulation of a path, with the calls keyed by their entry addresses   *)
(* and the loop by its header (the first iteration of the loop)              *)

let S2N_IOMH_DRIVE_TAC iod loopth =
  let ex = S2N_HMS_EX in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let qe = S2N_SUBROUTINE_SIM_TAC (lth, ex,
             S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and rr = S2N_SUBROUTINE_SIM_TAC (lth, ex,
             S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and rw = S2N_SUBROUTINE_SIM_TAC (lth, ex,
             S2N_STUFFER_REWIND_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_is_quic_enabled",
    (fun k -> qe [`conn:int64`; `word_zx(cfl:int32):byte`; `cfg:int64`;
                  `fflags:byte`; `pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_raw_read",
    (fun k -> S2N_HMS_WREG_TAC `read W1 s = word_sub iwc irc:int32` k THEN
              rr [`word_add conn (word 1872):int64`;
                  `word_sub iwc irc:int32`; iod; `irc:int32`;
                  `iwc:int32`; `iofl:byte`; `pc:num`; `read X30 s`;
                  `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`] k);
    layout "s2n_stuffer_rewind_read",
    (fun k -> S2N_HMS_WREG_TAC `read W1 s = word_sub iwc irc:int32` k THEN
              S2N_HMS_FIXMEM_TAC (S2N_HMS_AT
               `read (memory :> bytes32 (word_add conn (word 1896))) s`
               (k - 1)) S2N_HMS_ADD_SUB THEN
              rw [`word_add conn (word 1872):int64`;
                  `word_sub iwc irc:int32`; `iwc:int32`; `pc:num`;
                  `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
                  `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_handshake_message_send_loop1", loopth]) in
  let rec loop k =
    if k = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_HMS_MAIN_PC_TAC THEN loop (k - 1)) in
  loop 8;;

(* The end of a path: the postcondition of the statement after the final     *)
(* state tactic is a disjunction of the outcomes (the lemma's outcome is one *)
(* of them, with its witnesses among the variables of the goal) *)

let S2N_IOMH_WITNESSES (asl,w) =
  let numty = `:num` in
  let vs = filter (fun v -> type_of v = numty) (frees w) in
  let lens =
    let rec subl t =
      match t with
        Comb(Comb(Const("SUB_LIST",_),Comb(Comb(Const(",",_),_),_)),l) ->
          [mk_comb(`LENGTH:byte list->num`,l)] @ subl l
      | Comb(a,b) -> subl a @ subl b
      | Abs(_,b) -> subl b
      | _ -> [] in
    setify(subl w) in
  vs @ lens @ [`0`];;

let rec S2N_IOMH_CLOSE_TAC (asl,w as g) =
  if w = `T` then ACCEPT_TAC TRUTH g
  else if is_conj w then (CONJ_TAC THEN S2N_IOMH_CLOSE_TAC) g
  else if is_disj w then
    (FIRST [DISJ1_TAC THEN S2N_IOMH_CLOSE_TAC;
            DISJ2_TAC THEN S2N_IOMH_CLOSE_TAC]) g
  else if is_exists w then
    (FIRST (map (fun t -> EXISTS_TAC t THEN S2N_IOMH_CLOSE_TAC)
                (S2N_IOMH_WITNESSES g))) g
  else
    (FIRST [REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
            ASM_REWRITE_TAC[] THEN NO_TAC;
            S2N_IOMHL_NULL_EQS_TAC THEN NO_TAC;
            S2N_HMS_AEAD_TAC THEN NO_TAC;
            CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
            NO_TAC]) g;;

let S2N_IOMH_END_TAC =
  S2N_IOMH_FINAL_TAC THEN TRY S2N_IOMH_CLOSE_TAC;;

let S2N_IOMH_PATH_TAC iod =
  S2N_IOMH_MAIN_PREP_TAC THEN S2N_IOMH_S0_FACTS_TAC iod THEN
  ASSUME_TAC(ISPEC `cfl:int32` S2N_HMS_BIT2_ZX) THEN
  S2N_IOMH_DRIVE_TAC iod S2N_IOMH_FIRSTCALL_TAC THEN S2N_IOMH_END_TAC;;

(* The paths with bytes to send (QUIC off): a NULL message, or the records  *)

let S2N_IOMH_SEND_TAC =
  ASM_CASES_TAC `iodata:int64 = word 0` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `iodata:int64 = word 0`)) THEN
    S2N_IOMH_PATH_TAC `word 0:int64`;
    SUBGOAL_THEN `~(word_add iodata (word(val(irc:int32))):int64 = word 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HMS_NONZERO_OFFSET THEN
      EXISTS_TAC `val(iwc:int32)` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `val(irc:int32) <= val(iwc:int32)` THEN
      UNDISCH_TAC `~(iwc:int32 = irc)` THEN
      REWRITE_TAC[GSYM VAL_EQ] THEN ARITH_TAC;
      S2N_IOMH_PATH_TAC `iodata:int64`]];;

let S2N_IOMH_MAIN_TAC =
  S2N_IOMH_INTRO_TAC THEN
  (* A NULL connection: the error report *)
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    S2N_IOMH_MAIN_PREP_TAC THEN
    S2N_IOMH_DRIVE_TAC `iodata:int64` S2N_IOMH_FIRSTCALL_TAC THEN
    S2N_IOMH_END_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(conn:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  REWRITE_TAC[ASSUME `~(conn:int64 = word 0)`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_HMS_FIELDS_TAC
   [`(word pc:int64),libs2n_size`;
    `(word(pc + libs2n_data):int64),libs2n_data_size`;
    `(tlsb:int64),libs2n_tls_size`; `(ea:int64),(el:num)`;
    `(ka:int64),(kl:num)`; `(conn:int64),s2n_connection_size`;
    `(io:int64),(iol:num)`;
    `(eloc:int64),4`; `(blocked:int64),4`;
    `(cs:int64),s2n_cipher_suite_size`;
    `(ra:int64),s2n_record_algorithm_size`; `(c:int64),s2n_cipher_size`;
    `(word_add iodata (word(val(irc:int32))):int64),
      val(word_sub (iwc:int32) irc)`;
    `(word_sub (stackpointer:int64) (word(sk + n)):int64),
     (sk + n) + 4368`] THEN
  S2N_HMS_REGIONS_TAC THEN
  (* Nothing to send *)
  ASM_CASES_TAC `iwc:int32 = irc` THENL
   [REWRITE_TAC[EQT_INTRO(ASSUME `iwc:int32 = irc`)] THEN
    S2N_IOMH_MAIN_PREP_TAC THEN
    S2N_IOMH_DRIVE_TAC `iodata:int64` S2N_IOMH_FIRSTCALL_TAC THEN
    S2N_IOMH_END_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(iwc:int32 = irc)`] THEN
  SUBGOAL_THEN `~(word_sub (iwc:int32) irc = word 0) /\
                ~(word_add conn (word 1872):int64 = word 0) /\
                ~(val(iwc:int32) < val(irc:int32) + val(word_sub iwc irc)) /\
                ~(val(iwc:int32) < val(word_sub iwc irc))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[WORD_SUB_EQ_0];
      MATCH_MP_TAC S2N_HMS_NONZERO_OFFSET THEN EXISTS_TAC `4280` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
      UNDISCH_TAC `val(irc:int32) <= val(iwc:int32)` THEN ARITH_TAC;
      ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
      UNDISCH_TAC `val(irc:int32) <= val(iwc:int32)` THEN ARITH_TAC];
    ALL_TAC] THEN
  (* The configuration NULL or not (QUIC is off in both cases) *)
  ASM_CASES_TAC `cfg:int64 = word 0` THENL
   [REWRITE_TAC[ASSUME `cfg:int64 = word 0`] THEN S2N_IOMH_SEND_TAC;
    REWRITE_TAC[ASSUME `~(cfg:int64 = word 0)`] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(cfg:int64 = word 0)`)) THEN
    REWRITE_TAC[ASSUME `~(cfg:int64 = word 0)`] THEN STRIP_TAC THEN
    MAP_EVERY (fun x -> s2n_rwh_field_fact_gen `cpar:int64` x
                          `(cfg:int64),s2n_config_size`)
     [`(sa:int64),8`; `(ivp:int64),12`;
      `(word_add (keyp:int64) (word 8):int64),8`] THEN
    S2N_IOMH_SEND_TAC];;

let S2N_IOW_HANDSHAKE_MESSAGE_SEND_ALLOC_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
   (S2N_IOW_HANDSHAKE_MESSAGE_SEND_ALLOC_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
    S2N_IOMH_MAIN_TAC);;
