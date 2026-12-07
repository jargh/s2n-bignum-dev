(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract s2n_record_write_writev_contract2_gcc13_O2 of                *)
(* s2n_record_write_spec.ml, which the callers of s2n_record_writev take as  *)
(* a hypothesis, from the theorem of s2n_record_writev (s2n_record_writev_   *)
(* spec.ml: TLS 1.3, kernel TLS off, the null cipher or an AEAD cipher).     *)
(*                                                                           *)
(* The lemma S2N_RECORD_WRITEV_CONTRACT2_DISCHARGED has as hypothesis the    *)
(* context s2n_record_write_writev_ctx2_gcc13_O2 (what the contract takes as *)
(* given about the connection and the functions rcd and nxt, which are tied  *)
(* to the record function of the theorem, and the encrypt contract of the    *)
(* AEAD cipher), and no other: the hypotheses of the theorem that are about  *)
(* a call (kernel TLS off, the AEAD context of the key in AWS-LC's state,    *)
(* room in the output stuffer, the regions apart) are hypotheses of the      *)
(* contract. From the theorem, the contract differs in four ways:            *)
(*                                                                           *)
(*  - the theorem says which error is reported (a function of the connection *)
(*    and the stuffer), the contract only that the result is -1 or the       *)
(*    number of bytes written;                                               *)
(*  - on success the pointers client and server, which the function swaps    *)
(*    for change_cipher_spec and puts back, make the bytes of the record     *)
(*    view of the connection (those from 4 to 1752) the same as before (the  *)
(*    pieces before and after the two pointers are outside the frame);       *)
(*  - the record layer is the 8-byte sequence number at sa, with the         *)
(*    abstract functions rcd and nxt (the theorem has its bytes seq and      *)
(*    gives its successor), whose ties to the record function are in the     *)
(*    context;                                                               *)
(*  - the high water mark and the flags byte of out are not facts of the     *)
(*    precondition (the theorem has them as ghosts that the postcondition    *)
(*    of the contract does not mention), and the stack window may be the one *)
(*    of the theorem only (4096 bytes).                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_writev_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* ------------------------------------------------------------------------- *)
(* The result of the function, as the theorem gives it: either -1, or the    *)
(* number of bytes of the record and what is written.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_RWD_RESULT = prove
 (`!conn tlsb ct null cfl cfg mfl ovr htype kk ip cp spp spv odata osize orc
    owc ohwm x offs seqp seq ivb actx a k m
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list)
    ka kl r M.
     s2n_record_writev_result_gcc13_O2 conn tlsb ct null cfl cfg mfl ovr
       htype kk ip cp spp spv odata osize orc owc ohwm x offs seqp seq ivb
       actx a k m aeadv blkv cipv ko SEAL ka kl r M
     ==> r = word 0xffffffff \/
         r = word kk /\
         val owc +
         LENGTH(s2n_record_writev_record_gcc13_O2 null SEAL a k ivb seq spv
                 ct (SUB_LIST(offs,kk) x)) <= val osize /\
         read (bytes32(word_add conn
                (word s2n_connection__out__write_cursor))) M =
         word(val owc +
              LENGTH(s2n_record_writev_record_gcc13_O2 null SEAL a k ivb seq
                      spv ct (SUB_LIST(offs,kk) x))) /\
         read (bytelist(word_add odata (word(val owc)),
                LENGTH(s2n_record_writev_record_gcc13_O2 null SEAL a k ivb
                        seq spv ct (SUB_LIST(offs,kk) x)))) M =
         s2n_record_writev_record_gcc13_O2 null SEAL a k ivb seq spv ct
          (SUB_LIST(offs,kk) x) /\
         read (bytes64(word_add conn (word s2n_connection__client))) M =
         cp /\
         read (bytes64(word_add conn (word s2n_connection__server))) M =
         spp /\
         read (bytelist(seqp,8)) M = tls_uint 8 (tls_num seq + 1) /\
         (?m'. read (bytes(ka,kl)) M = m' /\
               aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
               (~null ==> aeadv m' actx = SOME(a,k)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_record_writev_result_gcc13_O2] THEN
  REPEAT(COND_CASES_TAC THENL
   [REWRITE_TAC[s2n_record_writev_failed_gcc13_O2] THEN
    DISCH_THEN(fun th -> DISJ1_TAC THEN ACCEPT_TAC(CONJUNCT1(CONJUNCT1 th)));
    ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[s2n_record_writev_written_gcc13_O2] THEN
    STRIP_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[AEAD_FRAME_REFL];
    DISCH_THEN(X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC) THENL
     [DISJ1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term
        (fun t -> t = `s2n_record_writev_failed_gcc13_O2`)) (concl th))) THEN
      REWRITE_TAC[s2n_record_writev_failed_gcc13_O2] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term
        (fun t -> t = `s2n_record_writev_written_gcc13_O2`)) (concl th))) THEN
      REWRITE_TAC[s2n_record_writev_written_gcc13_O2] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The sequence number: the 8 bytes of memory as a list and as a number.     *)
(* ------------------------------------------------------------------------- *)

let S2N_RWD_SEQ_LIST = prove
 (`!(a:int64) (s:armstate) sv.
     read (memory :> bytes(a,8)) s = sv
     ==> read (memory :> bytelist(a,8)) s = bytelist_of_num 8 sv`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_BYTELIST_OF_NUM;
              NUM_OF_BYTELIST_OF_NUM] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(GSYM MOD_LT) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`a:int64`; `8`; `read memory (s:armstate)`]
              READ_BYTES_BOUND) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_RWD_SEQ_NXT = prove
 (`!(a:int64) (s:armstate) l.
     read (memory :> bytelist(a,8)) s = l
     ==> read (memory :> bytes(a,8)) s = num_of_bytelist l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The view of the connection from 4 to 1752 in pieces: the 16 bytes at 576  *)
(* (the pointers client and server) and what is before and after them.       *)
(* ------------------------------------------------------------------------- *)

let S2N_RWD_BYTES64_VAL = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes(a,8)) s = val(read (memory :> bytes64 a) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bytes64; asword; through; read;
    READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`a:int64`; `8`; `read memory (s:armstate)`]
              READ_BYTES_BOUND) THEN
  REWRITE_TAC[read; READ_COMPONENT_COMPOSE] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_RWD_VIEW_SPLIT = prove
 (`!(conn:int64) (t:armstate).
      read (memory :> bytes(word_add conn (word 4),1748)) t =
      read (memory :> bytes(word_add conn (word 4),572)) t +
      2 EXP (8 * 572) *
      (val(read (memory :> bytes64(word_add conn (word 576))) t) +
       2 EXP 64 *
       (val(read (memory :> bytes64(word_add conn (word 584))) t) +
        2 EXP 64 *
        read (memory :> bytes(word_add conn (word 592),1160)) t))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM S2N_RWD_BYTES64_VAL; READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN `1748 = 572 + (8 + (8 + 1160))` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  SUBGOAL_THEN
   `word_add (word_add conn (word 4)) (word 572):int64 =
      word_add conn (word 576) /\
    word_add (word_add conn (word 576)) (word 8):int64 =
      word_add conn (word 584) /\
    word_add (word_add conn (word 584)) (word 8):int64 =
      word_add conn (word 592)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `8 * 8 = 64`]);;

let S2N_RWD_VIEW_KEPT = prove
 (`!(conn:int64) (s:armstate) s'.
     read (memory :> bytes(word_add conn (word 4),572)) s' =
     read (memory :> bytes(word_add conn (word 4),572)) s /\
     read (memory :> bytes64(word_add conn (word 576))) s' =
     read (memory :> bytes64(word_add conn (word 576))) s /\
     read (memory :> bytes64(word_add conn (word 584))) s' =
     read (memory :> bytes64(word_add conn (word 584))) s /\
     read (memory :> bytes(word_add conn (word 592),1160)) s' =
     read (memory :> bytes(word_add conn (word 592),1160)) s
     ==> read (memory :> bytes(word_add conn (word 4),1748)) s' =
         read (memory :> bytes(word_add conn (word 4),1748)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[S2N_RWD_VIEW_SPLIT] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A region apart from the frame of s2n_record_writev is kept, and the frame *)
(* of the theorem is inside that of the contract (which also has X30).       *)
(* ------------------------------------------------------------------------- *)

let S2N_RWD_KEPT = prove
 (`!(a:int64) l (s:armstate) s' (stackpointer:int64) (tlsb:int64)
    (conn:int64) (odata:int64) (owc:int32) (osize:int32) (sa:int64)
    (ka:int64) (kl:num).
     nonoverlapping (a,l) (word_sub stackpointer (word 4096),4096) /\
     nonoverlapping (a,l) (tlsb,libs2n_tls_size) /\
     nonoverlapping (a,l) (word_add conn (word s2n_connection__client),16) /\
     nonoverlapping (a,l)
       (word_add conn (word s2n_connection__out__write_cursor),8) /\
     nonoverlapping (a,l)
       (word_add odata (word(val owc)),val osize - val owc) /\
     nonoverlapping (a,l) (sa,8) /\ nonoverlapping (a,l) (ka,kl) /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
      MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4096),4096);
                 memory :> bytes(tlsb,libs2n_tls_size);
                 memory :> bytes(word_add conn
                                  (word s2n_connection__client),16);
                 memory :> bytes(word_add conn
                            (word s2n_connection__out__write_cursor),8);
                 memory :> bytes(word_add odata (word(val owc)),
                                 val osize - val owc);
                 memory :> bytes(sa,8);
                 memory :> bytes(ka,kl)]) s s'
     ==> read (memory :> bytes(a,l)) s' = read (memory :> bytes(a,l)) s`,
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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    let hd,_ = strip_comb(concl th) in
    if is_const hd && fst(dest_const hd) = ",," then MP_TAC th
    else failwith "no") THEN
  SPEC_TAC(`s':armstate`,`s':armstate`) THEN
  SPEC_TAC(`s:armstate`,`s:armstate`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

let S2N_RWD_FRAME_SUBSUMED = prove
 (`!(stackpointer:int64) (tlsb:int64) (conn:int64) (odata:int64) (owc:int32)
    (osize:int32) (sa:int64) (ka:int64) (kl:num).
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4096),4096);
                 memory :> bytes(tlsb,libs2n_tls_size);
                 memory :> bytes(word_add conn
                                  (word s2n_connection__client),16);
                 memory :> bytes(word_add conn
                            (word s2n_connection__out__write_cursor),8);
                 memory :> bytes(word_add odata (word(val owc)),
                                 val osize - val owc);
                 memory :> bytes(sa,8);
                 memory :> bytes(ka,kl)]) subsumed
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
      MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4096),4096);
                 memory :> bytes(tlsb,libs2n_tls_size);
                 memory :> bytes(word_add conn
                                  (word s2n_connection__client),16);
                 memory :> bytes(word_add conn
                            (word s2n_connection__out__write_cursor),8);
                 memory :> bytes(word_add odata (word(val owc)),
                                 val osize - val owc);
                 memory :> bytes(sa,8);
                 memory :> bytes(ka,kl)])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sequence number is inside the crypto parameters p: a region apart     *)
(* from p is apart from it.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RWD_CONTAINED_FIELD = prove
 (`!(p:int64) j l n. j + l <= n /\ n < 2 EXP 64
     ==> contained (word_add p (word j):int64,l) (p,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add p x) p = x`; VAL_WORD;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `j MOD 2 EXP 64 = j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_RWD_SA_NOV = prove
 (`!(sa:int64) (mode:int32) (p:int64) (r:int64) k.
     s2n_record_writev_own_gcc13_O2 mode p
       s2n_crypto_parameters__client_sequence_number
       s2n_crypto_parameters__server_sequence_number = sa /\
     nonoverlapping (r,k) (p,s2n_crypto_parameters_size)
     ==> nonoverlapping (sa,8) (r,k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_record_writev_own_gcc13_O2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(p:int64),s2n_crypto_parameters_size` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_RWD_CONTAINED_FIELD THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The lemma. The instance of the theorem of s2n_record_writev has the       *)
(* sequence number as the bytes of sv, and the high water mark and the flags *)
(* byte of out as the contents of the state (the theorem has them as         *)
(* ghosts); the tactics below prove its hypotheses and precondition from     *)
(* those of the contract, and the postcondition of the contract from its     *)
(* postcondition.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RWD_DISCHARGE_STMT =
 `!pc tga mmf slf tlsb ea el ev ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   conn ct cfg ovr mfl htype mode spv ip cp spp p cs ra c flg cty fiv riv
   tag ivp ivb keyp actx encf a k cv1 mx
   (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
   sa sl.
     s2n_record_write_writev_ctx2_gcc13_O2 pc tga slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL ct ovr mfl htype mode spv ip cp spp p cs ra c
      flg cty fiv riv tag ivp ivb keyp encf a k mx rcd nxt sa sl
     ==> s2n_record_write_writev_contract2_gcc13_O2
          (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
          aeadv blkv cipv ko SEAL conn ct cfg ovr mfl htype mode spv ip cp
          spp p cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k cv1 mx
          rcd nxt sa sl`;;

(* Whether a theorem mentions the constant of that name *)
let s2n_rwd_has_const name th =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name))
      (concl th);;

(* The instance of the theorem for the variables of the goal *)
let s2n_rwd_ct =
  SPECL
   [`conn:int64`; `ct:byte`; `iov:int64`; `idata:int64`; `x:byte list`;
    `offs:num`; `len:num`; `cfl:int32`; `cfg:int64`; `ovr:int32`;
    `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
    `cp:int64`; `spp:int64`; `p:int64`; `odata:int64`; `osize:int32`;
    `orc:int32`; `owc:int32`;
    `read (memory :> bytes32(word_add conn
                (word s2n_connection__out__high_water_mark))) s`;
    `read (memory :> bytes8(word_add conn
                (word s2n_connection__out__alloced))) s`;
    `cs:int64`; `ra:int64`; `c:int64`; `flg:int32`; `sa:int64`;
    `bytelist_of_num 8 sv`; `ivp:int64`; `ivb:byte list`; `keyp:int64`;
    `actx:int64`; `encf:int64`; `a:num`; `k:byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `slf:int64`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_RECORD_WRITEV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* Unfold the context into assumptions, and start the ensures *)
let s2n_rwd_unfold_tac =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[s2n_record_write_writev_ctx2_gcc13_O2] o
    check (s2n_rwd_has_const "s2n_record_write_writev_ctx2_gcc13_O2")) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(BETA_RULE th));;

(* Use the assumptions that hold for a cipher that is not the null cipher *)
let s2n_rwd_unguard_tac =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) &&
       lhand(concl th) = `~((c:int64) = word(pc + data_s2n_null_cipher))`
    then STRIP_ASSUME_TAC(UNDISCH th) else failwith "no"));;

(* The hypotheses of the theorem *)
let s2n_rwd_hyps_tac =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(DISCH_TAC THEN s2n_rwd_unguard_tac THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
  TRY(FIRST_ASSUM(fun th ->
        let l,r = dest_eq(concl th) in
        if is_var l && fst(dest_var l) = "mx"
        then REWRITE_TAC[GSYM th] THEN FIRST_ASSUM ACCEPT_TAC
        else failwith "no") THEN NO_TAC);;

(* The precondition of the theorem at the state s *)
let s2n_rwd_pre_tac =
  REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY(REFL_TAC) THEN
  TRY(MATCH_MP_TAC S2N_RWD_SEQ_LIST THEN FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(DISCH_TAC THEN s2n_rwd_unguard_tac THEN
      REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC);;

(* The disjunction that the result of the theorem gives *)
let s2n_rwd_result_tac =
  FIRST_ASSUM(fun th0 ->
    if s2n_rwd_has_const "s2n_record_writev_result_gcc13_O2" th0 then
      MP_TAC(REWRITE_RULE[GSYM READ_COMPONENT_COMPOSE]
               (MATCH_MP S2N_RWD_RESULT th0))
    else failwith "no");;

let s2n_rwd_is_eq_var v th =
  match concl th with
    Comb(Comb(Const("=",_),l),_) -> (try fst(dest_var l) = v with _ -> false)
  | _ -> false;;

(* Either -1, or the facts about the written record, in terms of mx, rcd *)
let s2n_rwd_cases_tac =
  DISCH_THEN(DISJ_CASES_THEN2
    (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
    (fun th -> DISJ2_TAC THEN STRIP_ASSUME_TAC th)) THEN
  FIRST_ASSUM(fun eqth ->
    if s2n_rwd_is_eq_var "mx" eqth then
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM eqth])
    else failwith "no") THEN
  FIRST_ASSUM(fun tie ->
    if is_forall(concl tie) &&
       (let _,b = dest_forall(concl tie) in
        is_forall b &&
        (let _,b2 = dest_forall b in
         is_eq b2 &&
         (try fst(dest_var(fst(strip_comb(lhs b2)))) = "rcd"
          with _ -> false)))
    then RULE_ASSUM_TAC(REWRITE_RULE[GSYM (SPEC `sv:num` tie)])
    else failwith "no");;

(* The view of the connection from 4 to 1752 is as before *)
let s2n_rwd_kept_tac a l =
  MP_TAC(ISPECL [a; l; `s:armstate`; `s':armstate`; `stackpointer:int64`;
                 `tlsb:int64`; `conn:int64`; `odata:int64`; `owc:int32`;
                 `osize:int32`; `sa:int64`; `ka:int64`; `kl:num`]
         S2N_RWD_KEPT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC];
    DISCH_THEN ACCEPT_TAC];;

let s2n_rwd_view_tac =
  SUBGOAL_THEN `nonoverlapping (sa:int64,8) (conn:int64,s2n_connection_size)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RWD_SA_NOV THEN
    MAP_EVERY EXISTS_TAC [`mode:int32`; `p:int64`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun cv1th ->
    if (try concl cv1th =
            `read (memory :> bytes(word_add conn (word 4),1748)) s = cv1`
        with _ -> false)
    then
      MP_TAC(ISPECL [`conn:int64`; `s:armstate`; `s':armstate`]
             S2N_RWD_VIEW_KEPT) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [s2n_rwd_kept_tac `word_add conn (word 4):int64` `572`;
          ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
          s2n_rwd_kept_tac `word_add conn (word 592):int64` `1160`];
        DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])]
    else failwith "no");;

(* The conjuncts of the postcondition of the contract on success *)
let s2n_rwd_post_tac =
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    s2n_rwd_view_tac;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun th ->
      if (try rand(rator(concl th)) =
              `read (memory :> bytelist(sa:int64,8)) s'`
          with _ -> false)
      then MP_TAC(MATCH_MP S2N_RWD_SEQ_NXT th) else failwith "no") THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]];;

let s2n_rwd_main_tac =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `sl = 8`)) THEN
  MP_TAC s2n_rwd_ct THEN ANTS_TAC THENL [s2n_rwd_hyps_tac; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP ENSURES_FRAME_SUBSUMED
    (CONJ (ISPECL [`stackpointer:int64`; `tlsb:int64`; `conn:int64`;
                   `odata:int64`; `owc:int32`; `osize:int32`; `sa:int64`;
                   `ka:int64`; `kl:num`] S2N_RWD_FRAME_SUBSUMED) th))) THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ANTS_TAC THENL [s2n_rwd_pre_tac; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s':armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  s2n_rwd_result_tac THEN s2n_rwd_cases_tac THEN s2n_rwd_post_tac;;

(* The fields of the crypto parameters, from the ties of the context *)
let s2n_rwd_fields_tac =
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[s2n_record_write_writev_ctx2_gcc13_O2] o
    check (s2n_rwd_has_const "s2n_record_write_writev_ctx2_gcc13_O2")) THEN
  REWRITE_TAC[s2n_record_write_writev_fields2_gcc13_O2] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) &&
       s2n_rwd_has_const "s2n_record_writev_own_gcc13_O2" th
    then SUBST_ALL_TAC(SYM th) else failwith "no")) THEN
  REWRITE_TAC[s2n_record_writev_own_gcc13_O2] THEN
  ASM_CASES_TAC `mode:int32 = word 1` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_RWD_CONTAINED_FIELD THEN CONV_TAC NUM_REDUCE_CONV;
         NONOVERLAPPING_TAC];;

let S2N_RECORD_WRITEV_CONTRACT2_DISCHARGED = prove
 (S2N_RWD_DISCHARGE_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_record_write_writev_contract2_gcc13_O2] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [s2n_rwd_fields_tac; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`iov:int64`; `idata:int64`; `x:byte list`; `offs:num`; `len:num`;
    `cfl:int32`; `odata:int64`; `osize:int32`; `orc:int32`; `owc:int32`;
    `sv:num`; `m:num`; `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  s2n_rwd_unfold_tac THEN s2n_rwd_main_tac);;
