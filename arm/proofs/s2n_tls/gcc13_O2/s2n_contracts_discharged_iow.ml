(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract s2n_iow_writev_contract3_gcc13_O2 of s2n_iow_writev_alloc_   *)
(* spec.ml, which the callers of s2n_record_writev take as a hypothesis for  *)
(* a connection whose output stuffer has no buffer yet (the first record of  *)
(* a handshake, under the initial parameters, with the null cipher), from    *)
(* the theorem S2N_IOW_WRITEV_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT of     *)
(* that file.                                                                *)
(*                                                                           *)
(* The lemma S2N_IOW_WRITEV_CONTRACT3_DISCHARGED has as hypothesis the       *)
(* context s2n_record_write_writev_ctx2_gcc13_O2 (what the contract takes as *)
(* given about the connection and the functions rcd and nxt, which are tied  *)
(* to the record function of the theorem), and no other: the hypotheses of   *)
(* the theorem that are about a call (the allocator and its callbacks, the   *)
(* regions apart, the null cipher of the image) are hypotheses of the        *)
(* contract. From the theorem, the contract differs in these ways:           *)
(*                                                                           *)
(*  - the theorem says through the result predicate of s2n_record_writev     *)
(*    which error is reported, the contract lists the outcomes: one of the   *)
(*    three errors before the allocation (a NULL configuration, a zero       *)
(*    maximum fragment length, an override that leaves no room for the       *)
(*    overhead) with the allocator in the state h and out still empty; the   *)
(*    failure of the allocator; or the new block (ob,n) in out and either    *)
(*    the error of the sequence number or the record that was written;       *)
(*  - on success the pointers client and server, which the function swaps    *)
(*    for change_cipher_spec and puts back, make the bytes of the record     *)
(*    view of the connection (those from 4 to 1752) the same as before (the  *)
(*    pieces before and after the two pointers are outside the frame);       *)
(*  - the record layer is the 8-byte sequence number at sa, with the         *)
(*    abstract functions rcd and nxt (the theorem has its bytes seq and      *)
(*    gives its successor), whose ties to the record function are in the     *)
(*    context;                                                               *)
(*  - the high water mark of out is not a fact of the postcondition on the   *)
(*    early errors (the theorem keeps it as a ghost), and the stack window   *)
(*    of the contract is the one of the theorem.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_writev_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_writev.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(* ------------------------------------------------------------------------- *)
(* A region apart from the frame of the contract is kept.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWD_KEPT = prove
 (`!(a:int64) l (s:armstate) s' (stackpointer:int64) sk (tlsb:int64)
    (conn:int64) (sa:int64) (ka:int64) (kl:num)
    (regions:(int64#num)list).
     nonoverlapping (a,l)
       (word_sub stackpointer (word(sk + 4096)),sk + 4096) /\
     nonoverlapping (a,l) (tlsb,libs2n_tls_size) /\
     nonoverlapping (a,l) (word_add conn (word s2n_connection__client),16) /\
     nonoverlapping (a,l) (word_add conn (word s2n_connection__out),40) /\
     nonoverlapping (a,l) (sa,8) /\ nonoverlapping (a,l) (ka,kl) /\
     ALL (nonoverlapping (a,l)) regions /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
      MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 4096)),
                                 sk + 4096);
                 memory :> bytes(tlsb,libs2n_tls_size);
                 memory :> bytes(word_add conn
                                  (word s2n_connection__client),16);
                 memory :> bytes(word_add conn (word s2n_connection__out),40);
                 memory :> bytes(sa,8);
                 memory :> bytes(ka,kl)] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) regions)) s s'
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
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST [MP_TAC(SPECL [`a:int64`; `l:num`; `regions:(int64#num)list`;
                       `s:armstate`; `s':armstate`]
                 (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
         ANTS_TAC THENL
          [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
         keep_tac]);;

(* ------------------------------------------------------------------------- *)
(* The frame of the theorem is inside that of the contract (which also has   *)
(* X30).                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWD_FRAME_SUBSUMED = prove
 (`!(stackpointer:int64) sk (tlsb:int64) (conn:int64) (sa:int64) (ka:int64)
    (kl:num) (regions:(int64#num)list).
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 4096)),
                                 sk + 4096);
                 memory :> bytes(tlsb,libs2n_tls_size);
                 memory :> bytes(word_add conn
                                  (word s2n_connection__client),16);
                 memory :> bytes(word_add conn (word s2n_connection__out),40);
                 memory :> bytes(sa,8);
                 memory :> bytes(ka,kl)] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) regions)) subsumed
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
      MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 4096)),
                                 sk + 4096);
                 memory :> bytes(tlsb,libs2n_tls_size);
                 memory :> bytes(word_add conn
                                  (word s2n_connection__client),16);
                 memory :> bytes(word_add conn (word s2n_connection__out),40);
                 memory :> bytes(sa,8);
                 memory :> bytes(ka,kl)] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL] THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL] THEN
  SUBSUMED_MAYCHANGE_TAC);;

(* ------------------------------------------------------------------------- *)
(* A region contained in one that is apart from the others is apart from     *)
(* them (the pieces of the connection against the allocator's regions).      *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWD_NOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_IOWD_ALL_CONTAINED = prove
 (`!(x:int64#num) (y:int64#num) l.
     contained x y /\ ALL (nonoverlapping y) l ==> ALL (nonoverlapping x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `y:int64#num` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_IOWD_NOV_SYM] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* What the result predicate of s2n_record_writev says for the null cipher   *)
(* and an output stuffer with the cursors 0 (and no data pointer, or the new *)
(* block): after one of the three early errors the function fails with the   *)
(* error code of that error.                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWD_EARLY_RESULT = prove
 (`!conn tlsb ct cfl cfg mfl ovr htype kk ip cp spp spv ohwm x offs seqp seq
    ivb actx a k m
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list)
    ka kl r (M:int64->byte).
     ~(ct = word 23) /\
     (cfg = word 0 \/ mfl = word 0 \/
      ~(ovr = word 0) /\
      val ovr <= s2n_record_max_write_extra_gcc13_O2 htype (word 34)) /\
     s2n_record_writev_result_gcc13_O2 conn tlsb ct T cfl cfg mfl ovr htype
      kk ip cp spp spv (word 0) (word 0) (word 0) (word 0) ohwm x offs seqp
      seq ivb actx a k m aeadv blkv cipv ko SEAL ka kl r M
     ==> r = word 0xffffffff /\
         (read (bytes32(word_add tlsb (word tls_s2n_errno))) M =
          word S2N_ERR_NULL \/
          read (bytes32(word_add tlsb (word tls_s2n_errno))) M =
          word S2N_ERR_FRAGMENT_LENGTH_TOO_SMALL \/
          read (bytes32(word_add tlsb (word tls_s2n_errno))) M =
          word S2N_ERR_SAFETY)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_record_writev_result_gcc13_O2;
              s2n_record_writev_failed_gcc13_O2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
              (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `mfl:int16 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The outcomes after the early errors, for the null cipher and an output    *)
(* stuffer with the cursors 0: the sequence number was the last one (an      *)
(* error, with the cursor still 0), or the record is written at the data     *)
(* pointer of out.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWD_LATE_RESULT = prove
 (`!conn tlsb ct cfl cfg mfl ovr htype kk ip cp spp spv odata osize x offs
    seqp seq ivb actx a k m
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list)
    ka kl r (M:int64->byte).
     ~(ct = word 23) /\ ~(cfg = word 0) /\ ~(mfl = word 0) /\
     ~(~(ovr = word 0) /\
       val ovr <= s2n_record_max_write_extra_gcc13_O2 htype (word 34)) /\
     s2n_record_writev_result_gcc13_O2 conn tlsb ct T cfl cfg mfl ovr htype
      kk ip cp spp spv odata osize (word 0) (word 0) (word 0) x offs seqp
      seq ivb actx a k m aeadv blkv cipv ko SEAL ka kl r M
     ==> r = word 0xffffffff /\
         read (bytes32(word_add tlsb (word tls_s2n_errno))) M =
         word S2N_ERR_RECORD_LIMIT /\
         read (bytes32(word_add conn
                (word s2n_connection__out__write_cursor))) M = word 0 \/
         r = word kk /\
         LENGTH(s2n_record_writev_record_gcc13_O2 T SEAL a k ivb seq spv ct
                 (SUB_LIST(offs,kk) x)) <= val osize /\
         read (bytes32(word_add conn
                (word s2n_connection__out__write_cursor))) M =
         word(LENGTH(s2n_record_writev_record_gcc13_O2 T SEAL a k ivb seq spv
                      ct (SUB_LIST(offs,kk) x))) /\
         read (bytes32(word_add conn
                (word s2n_connection__out__high_water_mark))) M =
         word(LENGTH(s2n_record_writev_record_gcc13_O2 T SEAL a k ivb seq spv
                      ct (SUB_LIST(offs,kk) x))) /\
         read (bytelist(odata,
                LENGTH(s2n_record_writev_record_gcc13_O2 T SEAL a k ivb seq
                        spv ct (SUB_LIST(offs,kk) x)))) M =
         s2n_record_writev_record_gcc13_O2 T SEAL a k ivb seq spv ct
          (SUB_LIST(offs,kk) x) /\
         read (bytes64(word_add conn (word s2n_connection__client))) M = cp /\
         read (bytes64(word_add conn (word s2n_connection__server))) M =
         spp /\
         read (bytelist(seqp,8)) M = tls_uint 8 (tls_num seq + 1) /\
         read (bytes(ka,kl)) M = m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_record_writev_result_gcc13_O2;
              s2n_record_writev_failed_gcc13_O2;
              s2n_record_writev_written_gcc13_O2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[VAL_WORD_0; WORD_ADD_0; ADD_CLAUSES;
                ARITH_RULE `MAX 0 n = n`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The case of the early errors in the form of the theorem, and the number   *)
(* of the size of the buffer as the value of its 32-bit word.                *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWD_NOT_EARLY = prove
 (`!cfg mfl ovr htype.
     ~(s2n_iow_early_gcc13_O2 cfg mfl ovr htype) <=>
     ~(cfg = word 0) /\ ~(mfl = word 0) /\
     ~(~(ovr = word 0) /\
       val ovr <= s2n_record_max_write_extra_gcc13_O2 htype (word 34))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_iow_early_gcc13_O2] THEN
  CONV_TAC TAUT);;

let S2N_IOWD_VAL_BUFSIZE = prove
 (`!mfl ovr htype.
     val(word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype):int32) =
     s2n_iow_bufsize_gcc13_O2 mfl ovr htype`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MATCH_ACCEPT_TAC S2N_IOW_BUFSIZE_BOUND);;

(* ------------------------------------------------------------------------- *)
(* The lemma. The instance of the theorem has the sequence number as the     *)
(* bytes of sv and the high water mark of out as the contents of the state;  *)
(* the tactics below prove its hypotheses and precondition from those of the *)
(* contract, and the postcondition of the contract from its postcondition.   *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWD_DISCHARGE_STMT =
 `!pc tga mmf msf slf tlsb ea el ev ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   fm ff sk
   conn ct cfg ovr mfl htype mode spv ip cp spp p cs ra c flg cty fiv riv
   tag ivp ivb keyp actx encf a k cv1 mx
   (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
   sa sl.
     s2n_record_write_writev_ctx2_gcc13_O2 pc tga slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL ct ovr mfl htype mode spv ip cp spp p cs ra c
      flg cty fiv riv tag ivp ivb keyp encf a k mx rcd nxt sa sl
     ==> s2n_iow_writev_contract3_gcc13_O2
          (word(pc + s2n_record_writev)) pc tga mmf msf slf tlsb ea el ev ka
          kl aeadv blkv cipv ko SEAL regions align heap_repr live alloc free
          fm ff sk conn ct cfg ovr mfl htype mode spv ip cp spp p cs ra c flg
          cty fiv riv tag ivp ivb keyp actx encf a k cv1 mx rcd nxt sa sl`;;

let () =
  if frees S2N_IOWD_DISCHARGE_STMT <> []
  then failwith "S2N_IOWD_DISCHARGE_STMT: free variables";;

(* The instance of the theorem for the variables of the goal *)
let s2n_iowd_k2 =
  SPECL
   [`conn:int64`; `ct:byte`; `iov:int64`; `idata:int64`; `x:byte list`;
    `offs:num`; `len:num`; `cfl:int32`; `cfg:int64`; `ovr:int32`;
    `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
    `cp:int64`; `spp:int64`; `p:int64`; `ohwm:int32`; `cs:int64`; `ra:int64`;
    `c:int64`; `flg:int32`; `sa:int64`; `bytelist_of_num 8 sv`;
    `ivb:byte list`; `actx:int64`; `a:num`; `k:byte list`; `m:num`;
    `ka:int64`; `kl:num`; `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `h:H`; `cont:int64#num->num`; `ob:int64`; `h1:H`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `fm:int64`; `ff:int64`; `msf:int64`; `mmf:int64`; `sk:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_IOW_WRITEV_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* The hypotheses of the theorem, from those of the contract *)
let s2n_iowd_hyps_tac =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(FIRST_ASSUM(fun th ->
        MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC) THEN NO_TAC) THEN
  TRY(ASM_REWRITE_TAC[] THEN NO_TAC);;

(* The precondition of the theorem at the state s *)
let s2n_iowd_pre_tac =
  REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(MATCH_MP_TAC S2N_RWD_SEQ_LIST THEN FIRST_ASSUM ACCEPT_TAC);;

(* The instance of the theorem with the frame of the contract, applied at s  *)
let s2n_iowd_start_tac =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `sl = 8`)) THEN
  MP_TAC s2n_iowd_k2 THEN ANTS_TAC THENL [s2n_iowd_hyps_tac; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP ENSURES_FRAME_SUBSUMED
    (CONJ (ISPECL [`stackpointer:int64`; `sk:num`; `tlsb:int64`;
                   `conn:int64`; `sa:int64`; `ka:int64`; `kl:num`;
                   `regions:(int64#num)list`] S2N_IOWD_FRAME_SUBSUMED)
          th))) THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ANTS_TAC THENL [s2n_iowd_pre_tac; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s':armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC];;

let s2n_iowd_hasc name tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name)) tm;;

let s2n_iowd_find pat (asl,w) =
  snd(find (fun (_,th) -> pat (concl th)) asl);;

(* A conjunct of the postcondition that is an assumption (or true) *)
let s2n_iowd_acc =
  FIRST [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[] THEN NO_TAC];;

(* A region of the contract apart from the frame is kept *)
let s2n_iowd_kept_tac a l =
  MP_TAC(ISPECL [a; l; `s:armstate`; `s':armstate`; `stackpointer:int64`;
                 `sk:num`; `tlsb:int64`; `conn:int64`; `sa:int64`;
                 `ka:int64`; `kl:num`; `regions:(int64#num)list`]
         S2N_IOWD_KEPT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC;
           MATCH_MP_TAC S2N_IOWD_ALL_CONTAINED THEN
           EXISTS_TAC `(conn:int64),s2n_connection_size` THEN
           CONJ_TAC THENL
            [MATCH_MP_TAC S2N_RWD_CONTAINED_FIELD THEN
             CONV_TAC NUM_REDUCE_CONV;
             FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN ACCEPT_TAC];;

(* The view of the connection from 4 to 1752 is as before *)
let s2n_iowd_view_tac =
  SUBGOAL_THEN `nonoverlapping (sa:int64,8) (conn:int64,s2n_connection_size)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RWD_SA_NOV THEN
    MAP_EVERY EXISTS_TAC [`mode:int32`; `p:int64`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (nonoverlapping (conn:int64,s2n_connection_size)) regions`
    ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[ALLPAIRS] o
      check (fun th -> s2n_iowd_hasc "ALLPAIRS" (concl th) &&
                       can (find_term (fun t -> t = `conn:int64`))
                           (concl th))) THEN
    STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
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
         [s2n_iowd_kept_tac `word_add conn (word 4):int64` `572`;
          ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
          s2n_iowd_kept_tac `word_add conn (word 592):int64` `1160`];
        DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])]
    else failwith "no");;

(* One of the early errors: the failure of the theorem *)
let s2n_iowd_early_tac =
  STRIP_TAC THEN
  (fun g ->
    let resth = s2n_iowd_find
      (s2n_iowd_hasc "s2n_record_writev_result_gcc13_O2") g in
    let earlyth = REWRITE_RULE[s2n_iow_early_gcc13_O2]
      (s2n_iowd_find (fun t -> s2n_iowd_hasc "s2n_iow_early_gcc13_O2" t &&
                               not (is_neg t)) g) in
    let ct23 = s2n_iowd_find (fun t -> t = `~((ct:byte) = word 23)`) g in
    MP_TAC(REWRITE_RULE[GSYM READ_COMPONENT_COMPOSE]
      (MATCH_MP S2N_IOWD_EARLY_RESULT
         (end_itlist CONJ [ct23; earlyth; resth]))) g) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISJ1_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* The allocation fails *)
let s2n_iowd_allocfail_tac =
  STRIP_TAC THEN
  (fun g ->
    let failth = s2n_iowd_find
      (s2n_iowd_hasc "s2n_record_writev_failed_gcc13_O2") g in
    MP_TAC(REWRITE_RULE[s2n_record_writev_failed_gcc13_O2;
                        GSYM READ_COMPONENT_COMPOSE] failth) g) THEN
  STRIP_TAC THEN
  DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* The allocation succeeds: the sequence number limit, or the record *)
let s2n_iowd_late_tac =
  STRIP_TAC THEN
  (fun g ->
    let resth = s2n_iowd_find
      (s2n_iowd_hasc "s2n_record_writev_result_gcc13_O2") g in
    let neth = REWRITE_RULE[S2N_IOWD_NOT_EARLY]
      (s2n_iowd_find (fun t -> is_neg t &&
                               s2n_iowd_hasc "s2n_iow_early_gcc13_O2" t) g) in
    let ct23 = s2n_iowd_find (fun t -> t = `~((ct:byte) = word 23)`) g in
    let tie = s2n_iowd_find (fun t ->
      is_forall t && (let _,b = dest_forall t in is_forall b &&
        (let _,b2 = dest_forall b in is_eq b2 &&
         (try fst(dest_var(fst(strip_comb(lhs b2)))) = "rcd"
          with _ -> false)))) g in
    let mxeq = s2n_iowd_find (fun t ->
      t = `(mx:num) = s2n_record_writev_payload_gcc13_O2 mfl ovr htype`) g in
    let ceq = s2n_iowd_find (fun t ->
      t = `(c:int64) = word(pc + data_s2n_null_cipher)`) g in
    let tie' = SPEC `sv:num` (REWRITE_RULE[ceq] tie) in
    let ith = REWRITE_RULE[GSYM READ_COMPONENT_COMPOSE; S2N_IOWD_VAL_BUFSIZE;
                           GSYM mxeq; GSYM tie']
      (MATCH_MP S2N_IOWD_LATE_RESULT
         (end_itlist CONJ
           [ct23; CONJUNCT1 neth; CONJUNCT1(CONJUNCT2 neth);
            CONJUNCT2(CONJUNCT2 neth); resth])) in
    MP_TAC ith g) THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN REPEAT CONJ_TAC THEN s2n_iowd_acc;
    DISJ2_TAC THEN REPEAT CONJ_TAC THEN
    TRY s2n_iowd_acc THENL
     [s2n_iowd_view_tac;
      FIRST_ASSUM(fun th ->
        if (try rand(rator(concl th)) =
                `read (memory :> bytelist(sa:int64,8)) s'`
            with _ -> false)
        then MP_TAC(MATCH_MP S2N_RWD_SEQ_NXT th) else failwith "no") THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[AEAD_FRAME_REFL]]];;

(* The postcondition: the cases of the theorem *)
let s2n_iowd_post_tac =
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THENL
   [s2n_iowd_early_tac;
    COND_CASES_TAC THENL [s2n_iowd_allocfail_tac; s2n_iowd_late_tac]];;

let S2N_IOW_WRITEV_CONTRACT3_DISCHARGED = prove
 (S2N_IOWD_DISCHARGE_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_iow_writev_contract3_gcc13_O2] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [s2n_rwd_fields_tac; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`iov:int64`; `idata:int64`; `x:byte list`; `offs:num`; `len:num`;
    `cfl:int32`; `ohwm:int32`; `sv:num`; `m:num`; `h:H`;
    `cont:int64#num->num`; `ob:int64`; `h1:H`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  s2n_rwd_unfold_tac THEN s2n_iowd_start_tac THEN s2n_iowd_post_tac);;
