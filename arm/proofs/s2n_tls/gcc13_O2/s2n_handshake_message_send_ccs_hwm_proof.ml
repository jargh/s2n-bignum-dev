(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_message_send_ccs_hwm_spec.ml: the   *)
(* theorem of s2n_handshake_message_send_ccs_spec.ml with the contract       *)
(* s2n_record_write_writev_contract3_gcc13_O2 of s2n_record_writev           *)
(* (s2n_record_write_hwm_spec.ml: contract2 with the high water mark of out) *)
(* and the high water mark of out in the postcondition. The proof of the     *)
(* committed theorem (s2n_handshake_message_send_ccs_proof.ml) is copied     *)
(* with the changes for the mark (helper names S2N_HMH_ for S2N_HMH_ there): *)
(*                                                                           *)
(*  - the loop lemma S2N_HMH_LOOP has the mark of out as a ghost ohwm (a     *)
(*     fact of the state and ohwm <= the size, as premises), and says at its *)
(*     normal exit that the mark is s2n_records_hwm_gcc13_O2 of the records  *)
(*     of the chunks (the first record is written at the write cursor owc,   *)
(*     the others at the cursor 0, s2n_flush having emptied out) and at most *)
(*     the size. An iteration takes the mark after the record from the       *)
(*     contract (the larger of the old mark and the end of the record), the  *)
(*     fair flush keeps it, and the induction hypothesis is used for the     *)
(*     remaining chunks with that mark;                                      *)
(*                                                                           *)
(*  - the copies of the helpers of s2n_record_write_helpers.ml that rewrite  *)
(*     with the definition of contract2 (S2N_HMH_PARTS and                   *)
(*     S2N_HMH_ASSUME_ALL) are for contract3, which has the same parts;      *)
(*                                                                           *)
(*  - for QUIC the mark is the one that s2n_quic_write_handshake_message     *)
(*     leaves (an if on the new write cursor, S2N_HMH_QUIC_HWM turns it into *)
(*     the maximum), which the flush keeps; it is given to the flush as its  *)
(*     ghost.                                                                *)
(*                                                                           *)
(* As in the committed proof, the main proof is for the stack region of sk + *)
(* 4368 bytes, the allocator contracts for the window sk and 128 + n <= sk + *)
(* 4272 (S2N_HMH_INNER_STMT), and the theorem of the statement, whose stack  *)
(* region is (sk + n) + 4368 bytes and whose allocator contracts are for the *)
(* window sk, is that theorem for sk + n in place of sk, with the contracts  *)
(* widened to sk + n (s2n_alloc_wide.ml).                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_ccs_hwm_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_flush_fair_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alloc_wide.ml";;

let S2N_HANDSHAKE_MESSAGE_SEND_CCS_HWM_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_message_send"; "plt_tls_get_addr"];;

(* The facts that the proof takes from the hypothesis th of the form        *)
(* s2n_record_write_writev_contract3_gcc13_O2 ...: the conjuncts of the      *)
(* context (the first two are 0 < mx and mx < 2 EXP 16, and sl = 8), those   *)
(* of the fields (the first three are the contained facts), and the call     *)
(* (as s2n_rwh_assume_all of s2n_record_write_helpers.ml, which is for       *)
(* contract2, whose text is the same up to the high water mark).             *)

let S2N_HMH_PARTS th =
  let ctxth,rest2 = CONJ_PAIR
    (REWRITE_RULE[s2n_record_write_writev_contract3_gcc13_O2] th) in
  let fieldsth,call = CONJ_PAIR rest2 in
  CONJUNCTS(REWRITE_RULE[s2n_record_write_writev_ctx2_gcc13_O2] ctxth),
  CONJUNCTS(REWRITE_RULE[s2n_record_write_writev_fields2_gcc13_O2] fieldsth),
  call;;

let S2N_HMH_ASSUME_ALL th =
  let ctxparts,fparts,call = S2N_HMH_PARTS th in
  let sl8 = find (fun th -> concl th = `sl = 8`) ctxparts in
  MAP_EVERY ASSUME_TAC ([el 0 ctxparts; el 1 ctxparts] @ fparts),
  SUBST_ALL_TAC sl8,
  call;;

(* ------------------------------------------------------------------------- *)
(* Lemmas about the chunks, the fragments and the records.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_CHUNKS_NIL = prove
 (`!mx (x:byte list) f wr.
     LENGTH x <= wr ==> s2n_handshake_chunks_gcc13_O2 mx x f wr = []`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[s2n_handshake_chunks_gcc13_O2]);;

let S2N_HMH_CHUNKS_CONS = prove
 (`!mx (x:byte list) f wr.
     wr < LENGTH x
     ==> s2n_handshake_chunks_gcc13_O2 mx x (SUC f) wr =
         CONS (SUB_LIST(wr,MIN (LENGTH x - wr) mx) x)
              (s2n_handshake_chunks_gcc13_O2 mx x f
                (wr + MIN (LENGTH x - wr) mx))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN
  SIMP_TAC[s2n_handshake_chunks_gcc13_O2]);;

let S2N_HMH_FRAGS_W0 = prove
 (`!(ct:byte) q cs.
     s2n_handshake_fragments_gcc13_O2 ct q (word 0) cs = MAP (\d. ct,d) cs`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_handshake_fragments_gcc13_O2; s2n_flush_alerts_gcc13_O2;
              MAP; APPEND]);;

let S2N_HMH_RECORDS_APPEND = prove
 (`!(rcd:num->byte->byte list->byte list) nxt l1 l2 sv.
     s2n_records_gcc13_O2 rcd nxt sv (APPEND l1 l2) =
     APPEND (s2n_records_gcc13_O2 rcd nxt sv l1)
            (s2n_records_gcc13_O2 rcd nxt
              (s2n_record_state_gcc13_O2 nxt sv l1) l2)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; s2n_records_gcc13_O2; s2n_record_state_gcc13_O2] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  SPEC_TAC(`h:byte#byte list`,`h:byte#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_REWRITE_TAC[s2n_records_gcc13_O2; s2n_record_state_gcc13_O2;
                  APPEND_ASSOC]);;

let S2N_HMH_STATE_APPEND = prove
 (`!(nxt:num->byte->byte list->num) l1 l2 sv.
     s2n_record_state_gcc13_O2 nxt sv (APPEND l1 l2) =
     s2n_record_state_gcc13_O2 nxt (s2n_record_state_gcc13_O2 nxt sv l1) l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; s2n_record_state_gcc13_O2] THEN
  SPEC_TAC(`h:byte#byte list`,`h:byte#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_REWRITE_TAC[s2n_record_state_gcc13_O2]);;

let S2N_HMH_BYTELIST_APPEND = prove
 (`!(a:int64) p r s.
     read (memory :> bytelist(a,LENGTH p)) s = p /\
     read (memory :> bytelist(word_add a (word(LENGTH p)),LENGTH r)) s = r
     ==> read (memory :> bytelist(a,LENGTH p + LENGTH r)) s = APPEND p r`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND;
              read_bytelist_append]);;

(* ------------------------------------------------------------------------- *)
(* Zero extensions and subtractions of the arguments in the loop.            *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_CT_SUBWORD = prove
 (`!ct:byte.
     word_subword (word_subword (word_zx(word_zx(word_zx(word(val ct):int64)
       :int32):int64):int32) (0,16):int16) (0,8):byte = ct`,
  GEN_TAC THEN REWRITE_TAC[GSYM word_zx] THEN CONV_TAC WORD_BLAST);;

let S2N_HMH_ZX2 = prove
 (`!n. n < 2 EXP 32 ==> word_zx(word_zx(word n:int64):int32):int64 = word n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `n < 2 EXP 32` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_HMH_ZX_SUB = prove
 (`!a b. b <= a /\ a < 2 EXP 32
         ==> word_zx(word_sub (word_zx(word a:int64):int32)
                              (word_zx(word b:int64):int32)):int64 =
             word(a - b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `a < 2 EXP 64 /\ b < 2 EXP 64 /\ a - b < 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`b <= a`; `a < 2 EXP 32`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  MP_TAC(ISPECL [`a:num`; `b:num`] (INST_TYPE [`:32`,`:N`] WORD_SUB)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_HMH_ADD_ZX = prove
 (`!a b. a + b < 2 EXP 32
         ==> word_zx(word_add (word_zx(word a:int64):int32)
                (word_zx(word_zx(word_zx(word b:int64):int32):int64):int32))
             :int64 = word(a + b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `a < 2 EXP 64 /\ b < 2 EXP 64 /\ b < 2 EXP 32 /\
                a + b < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `a + b < 2 EXP 32` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_HMH_BIT31 = prove
 (`!n. n < 2 EXP 16 ==> ~bit 31 (word_zx (word n:int64):int32)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_64; BIT_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n /\ n DIV 2 EXP 31 = 0`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC MOD_LT; MATCH_MP_TAC DIV_LT] THEN
    UNDISCH_TAC `n < 2 EXP 16` THEN ARITH_TAC;
    ASM_REWRITE_TAC[ODD]]);;

let S2N_HMH_ZX32 = prove
 (`!n. n < 2 EXP 32 ==> word_zx(word n:int64):int32 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_64] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `n < 2 EXP 32` THEN ARITH_TAC);;

let S2N_HMH_NONZERO_OFFSET = prove
 (`!(a:int64) k n. ~(a = word 0) /\ val a + n <= 2 EXP 64 /\ k < n
                   ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(a:int64) + k) MOD 2 EXP 64 = val a + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(a:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a region inside a region that is apart from all of a list is      *)
(* apart from them, and the value of an address with an offset.              *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_NOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_HMH_ALL_CONTAINED = prove
 (`!(x:int64#num) (y:int64#num) l.
     contained x y /\ ALL (nonoverlapping y) l ==> ALL (nonoverlapping x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `y:int64#num` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_HMH_NOV_SYM] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HMH_VAL_ADD = prove
 (`!(a:int64) n.
     val a + n < 2 EXP 64 ==> val(word_add a (word n)) = val a + n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_HMH_ABOVE0 = prove
 (`!(z:int64) k m w. k + m + w <= 2 EXP 64
   ==> nonoverlapping (word_add z (word(w + k)),m) (z,w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nonoverlapping] THEN
  MP_TAC(ISPECL [`z:int64`; `w + k:num`; `m:num`; `0`; `w:num`]
    NONOVERLAPPING_MODULO_64_OFFSET_BOTH) THEN
  ANTS_TAC THENL [DISJ2_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD_0; DIMINDEX_64]);;

let S2N_HMH_ABOVE = prove
 (`!(sp:int64) k m w. k + m + w <= 2 EXP 64
   ==> nonoverlapping (word_add sp (word k),m) (word_sub sp (word w),w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_sub sp (word w):int64`; `k:num`; `m:num`; `w:num`]
                S2N_HMH_ABOVE0) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `word_add (word_sub sp (word w)) (word(w + k)):int64 =
                word_add sp (word k)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fair flush with a wider stack window: the statement of                *)
(* s2n_iow_flush_fair_spec.ml with the window of 128 + n bytes replaced by a *)
(* window of W >= 128 + n bytes (in the bound, the nonoverlapping facts and  *)
(* the frame), so that the windows of the callees of the function are all of *)
(* the form of the frame of its loop and no window of symbolic size has to   *)
(* be compared with another.                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_STACK_CONTAINED = prove
 (`!(sp:int64) a b. a <= b /\ b <= val sp
   ==> contained (word_sub sp (word a),a) (word_sub sp (word b),b)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word a)) (word_sub sp (word b)):int64 =
                word(b - a)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`b:num`; `a:num`] (INST_TYPE [`:64`,`:N`] WORD_SUB)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(b - a) MOD 2 EXP 64 = b - a` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(b - a) MOD 2 EXP 64 = b - a` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_HMH_STACK_HEAD_SUBSUMED = prove
 (`!(sp:int64) a b (l:((armstate,num)component)list).
     a <= b /\ b <= val sp
     ==> MAYCHANGE (CONS (memory :> bytes(word_sub sp (word a),a)) l)
         subsumed
         MAYCHANGE (CONS (memory :> bytes(word_sub sp (word b),b)) l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MAYCHANGE] THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    MATCH_MP_TAC S2N_HMH_STACK_CONTAINED THEN ASM_REWRITE_TAC[];
    MATCH_ACCEPT_TAC SUBSUMED_REFL]);;

let S2N_HMH_FLUSH_WIDE_STMT =
  let vs,bod =
    strip_forall S2N_IOW_FLUSH_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let w = `W:num` in
  let hyp,ens = dest_imp bod in
  let hyp' = subst [w,`128 + n`] hyp and ens' = subst [w,`128 + n`] ens in
  list_mk_forall(vs @ [w], mk_imp(mk_conj(`128 + n <= W`,hyp'),ens'));;

let S2N_HMH_WIDE_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `contained (word_sub (stackpointer:int64) (word(128 + n)),128 + n)
              (word_sub (stackpointer:int64) (word W),W)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HMH_STACK_CONTAINED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. nonoverlapping (word_sub (stackpointer:int64) (word W),W) x
                    ==> nonoverlapping (word_sub stackpointer
                          (word(128 + n)),128 + n) x` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word_sub (stackpointer:int64) (word W),W)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ONCE_REWRITE_TAC[S2N_HMH_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL S2N_IOW_FLUSH_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN ANTS_TAC;;

let S2N_HMH_FLUSH_WIDE = prove
 (S2N_HMH_FLUSH_WIDE_STMT,
  S2N_HMH_WIDE_TAC THENL
   [(REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
     TRY(FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                               FIRST_ASSUM ACCEPT_TAC))) THENL
     [ASM_ARITH_TAC;
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) =
        `~(conn:int64 = word 0) /\ ~(blocked:int64 = word 0)`)) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                FIRST_ASSUM ACCEPT_TAC))];
    DISCH_THEN(fun th ->
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC (rand(concl th)) THEN
      CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
                [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC]) THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC S2N_HMH_STACK_HEAD_SUBSUMED THEN ASM_REWRITE_TAC[];
        ACCEPT_TAC th])]);;

(* The fields of the crypto parameters (the sequence number at sa, the IV    *)
(* and the AEAD context pointer of the key) apart from the regions that the  *)
(* callees and the stores of the function change                             *)

let S2N_HMH_FIELDS_TAC regions =
  MAP_EVERY (fun x -> MAP_EVERY (s2n_rwh_field_fact_gen `ip:int64` x)
   regions)
   [`(sa:int64),8`; `(ivp:int64),12`;
    `(word_add (keyp:int64) (word 8):int64),8`];;

(* ------------------------------------------------------------------------- *)
(* The loop of the records, from its header (at loop1, where x19 is conn,    *)
(* w20 the length of the message xl at idata, x21 the offset wr of the next  *)
(* chunk, x22 handshake.io, x23 blocked, x24 the content type ct and x25 the *)
(* struct iovec at sp + 80), to its normal exit (at loop1_exit1) when all    *)
(* the chunks from wr (at most f) are written and sent after the bytes p     *)
(* pending in out, or to its error exit (at loop1_exit2) when a callee       *)
(* fails, some prefix of those bytes having been sent.                       *)
(*                                                                           *)
(* The cipher suite cs, the record algorithm ra and the cipher c of the      *)
(* record layer may be static objects of the image, inside its data segment: *)
(* the lemma states them apart from the stack, the regions of the function,  *)
(* the code of the image, address 0 and (ea,el), but not from the data       *)
(* segment, as the statement does.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_LOOP_STMT =
 `!conn ct blocked cfl cfg fflags sendf ctx cv1 odata osize idata
   irc iwc xl mx rcd nxt sa sl io iol outp intr ovr mfl htype mode spv ip cp
   spp cs ra flg fiv riv tag ivp ivb keyp actx encf a kv ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   pc sp tga errf eloc mmf slf tlsb ea el ev (inp:num->byte list)
   (fair:bool) n sk.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\ sk + 4272 <= val sp /\ 128 + n <= sk + 4272 /\
     sk + 4368 <= 2 EXP 64 /\
     48 <= n /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\
     (~(sendf = word 0)
      ==> s2n_send_contract_of1 fair sendf n pc tga tlsb ea el ev eloc ctx
           io iol inp outp intr) /\
     s2n_record_write_writev_contract3_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn ct cfg ovr mfl
      htype mode spv ip cp spp ip cs ra (word(pc + data_s2n_null_cipher)) flg
      (word 0) fiv riv tag ivp ivb keyp actx encf a kv cv1 mx rcd nxt sa
      sl /\
     ~(conn = word 0) /\ ~(blocked = word 0) /\ ~(odata = word 0) /\
     ~bit 17 cfl /\ ~(idata = word 0) /\ val idata + LENGTH xl <= 2 EXP 64 /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val odata + val osize <= 2 EXP 64 /\
     val(irc:int32) + LENGTH xl = val(iwc:int32) /\
     PAIRWISE nonoverlapping
      [word_sub sp (word(sk + 4272)),sk + 4368; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; odata,val osize;
       ip,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4; ka,kl;
       cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       word(pc + data_s2n_null_cipher),s2n_cipher_size; idata,LENGTH xl] /\
     ALLPAIRS nonoverlapping
      [word_sub sp (word(sk + 4272)),sk + 4368; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; odata,val osize;
       ip,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4; ka,kl;
       idata,LENGTH xl]
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALLPAIRS nonoverlapping
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       word(pc + data_s2n_null_cipher),s2n_cipher_size]
      [word 0,1; word pc,libs2n_size; ea,el] /\
     (~(cfg = word 0)
      ==> ALL (nonoverlapping (cfg,s2n_config_size))
           [word_sub sp (word(sk + 4272)),sk + 4368; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize;
            ip,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
            ka,kl; cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            word(pc + data_s2n_null_cipher),s2n_cipher_size; idata,LENGTH xl])
     ==> !f wr orc owc ohwm p wbo sv st ma.
           wr < LENGTH xl /\ LENGTH xl - wr <= f /\
           val orc <= val owc /\ val owc <= val osize /\
           val ohwm <= val osize /\
           LENGTH p = val owc - val orc /\
           val owc + MIN (LENGTH xl - wr) mx + 5 <= val osize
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
                     read (memory :> bytes64 ip) s = cs /\
                     read (memory :> bytes64(word_add cs
                       (word s2n_cipher_suite__record_alg))) s = ra /\
                     read (memory :> bytes64 ra) s =
                     word(pc + data_s2n_null_cipher) /\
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
                     read (memory :> bytes8(word_add
                       (word(pc + data_s2n_null_cipher))
                       (word s2n_cipher__io__aead__fixed_iv_size))) s = fiv /\
                     read (memory :> bytes8(word_add
                       (word(pc + data_s2n_null_cipher))
                       (word s2n_cipher__io__aead__record_iv_size))) s = riv /\
                     read (memory :> bytes8(word_add
                       (word(pc + data_s2n_null_cipher))
                       (word s2n_cipher__io__aead__tag_size))) s = tag /\
                     read (memory :> bytes64(word_add
                       (word(pc + data_s2n_null_cipher))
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
                (\s. (read PC s =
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
                               (word 0)
                               (s2n_handshake_chunks_gcc13_O2 mx xl f
                                 wr))))) /\
                     read (memory :> bytes(sa,sl)) s =
                     s2n_record_state_gcc13_O2 nxt sv
                      (s2n_handshake_fragments_gcc13_O2 ct
                        (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags)
                        (word 0)
                        (s2n_handshake_chunks_gcc13_O2 mx xl f wr)) /\
                     read (memory :> bytes(word_add conn (word 4),1748)) s =
                     cv1 /\
                     (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                           aead_frame aeadv blkv cipv ko ma {actx} {} {} m' /\
                           aeadv m' actx = aeadv ma actx) \/
                     read PC s =
                     word(pc + s2n_handshake_message_send_loop1_exit2) /\
                     ?m. outp(read (memory :> bytes(io,iol)) s) =
                         APPEND (outp st)
                          (SUB_LIST(0,m)
                            (APPEND p
                              (s2n_records_gcc13_O2 rcd nxt sv
                                (s2n_handshake_fragments_gcc13_O2 ct
                                  (bit 2 cfl \/
                                   ~(cfg = word 0) /\ bit 1 fflags)
                                  (word 0)
                                  (s2n_handshake_chunks_gcc13_O2 mx xl f
                                    wr)))))) /\
                     inp(read (memory :> bytes(io,iol)) s) = inp st)
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X21; X30] ,,
                 MAYCHANGE [memory :> bytes(word_sub sp (word(sk + 4272)),
                                            sk + 4272);
                            memory :> bytes(word_sub sp (word 4272),4272);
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


(* ------------------------------------------------------------------------- *)
(* Tactics for the loop: the facts of a state at step k, the arguments of    *)
(* s2n_record_writev at s7 and its call by the contract (whose frame is      *)
(* widened to the whole buffer of out).                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_EX = S2N_HANDSHAKE_MESSAGE_SEND_CCS_HWM_GCC13_O2_EXEC;;

let S2N_HMH_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

let S2N_HMH_WIDEN_ASM_TAC =
  let old_rg = `memory :> bytes(word_add odata (word(val(owc:int32))),
                                val(osize:int32) - val owc)`
  and new_rg = `memory :> bytes(odata:int64,val(osize:int32))` in
  let leaf_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a:int64 = b`] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    MP_TAC(ISPEC `owc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `val(owc:int32) MOD 2 EXP 64 = val owc` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(owc:int32) < 2 EXP 32` THEN
      ARITH_TAC;
      UNDISCH_TAC `val(owc:int32) <= val(osize:int32)` THEN ARITH_TAC] in
  let seq_tac =
    REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THEN
           TRY(MATCH_ACCEPT_TAC SUBSUMED_REFL)) in
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if maychange_term c && free_in old_rg c then
      let f = rator(rator c) and s = rand(rator c) and s' = rand c in
      let f' = subst [new_rg,old_rg] f in
      SUBGOAL_THEN (list_mk_icomb "subsumed" [f; f'])
       (fun sth -> ASSUME_TAC(MP (SPECL [s; s'] (REWRITE_RULE[subsumed] sth))
                                 th)) THENL
       [seq_tac THEN REWRITE_TAC[MAYCHANGE] THEN seq_tac THEN leaf_tac;
        ALL_TAC]
    else NO_TAC);;

let S2N_HMH_WVARGS_TAC =
  SUBGOAL_THEN `read (W1 :> bottom_16 :> bottom_8) s7 = ct /\
                read W3 s7 = word 1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    ASM_REWRITE_TAC[S2N_HMH_CT_SUBWORD] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if lhand(concl th) = `read X4 s7`
    then ASSUME_TAC(REWRITE_RULE[MATCH_MP S2N_HMH_ZX2
           (ASSUME `wr < 2 EXP 32`)] th)
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if lhand(concl th) = `read X5 s7`
    then ASSUME_TAC(REWRITE_RULE[MATCH_MP S2N_HMH_ZX_SUB
           (CONJ (MATCH_MP LT_IMP_LE (ASSUME `wr < LENGTH(xl:byte list)`))
                 (ASSUME `LENGTH(xl:byte list) < 2 EXP 32`))] th)
    else NO_TAC);;

let S2N_HMH_WVCALL_TAC =
  FIRST_ASSUM(fun th ->
    match strip_comb(concl th) with
      Const("s2n_record_write_writev_contract3_gcc13_O2",_),args
        when el 17 args = `ct:byte` ->
        let th' = CONJUNCT2(CONJUNCT2
          (REWRITE_RULE[s2n_record_write_writev_contract3_gcc13_O2] th)) in
        MP_TAC(SPECL [`word_add sp (word 80):int64`; `idata:int64`;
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
  ARM_BIGSTEP_TAC S2N_HMH_EX "s8" THEN S2N_HMH_WIDEN_ASM_TAC;;

let S2N_HMH_LOOP_INTRO_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spbig,rest = CONJ_PAIR rest in
    let spwin,rest = CONJ_PAIR rest in
    let spwin2,rest = CONJ_PAIR rest in
    let n48,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let sc,rest = CONJ_PAIR rest in
    let wvc,rest = CONJ_PAIR rest in
    let facts,sl8,_ = S2N_HMH_ASSUME_ALL wvc in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spbig THEN ASSUME_TAC spwin THEN ASSUME_TAC spwin2 THEN
    ASSUME_TAC n48 THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC errc THEN ASSUME_TAC mmc THEN
    ASSUME_TAC sc THEN ASSUME_TAC wvc THEN facts THEN
    STRIP_ASSUME_TAC rest THEN sl8) THEN
  SUBGOAL_THEN `128 + n <= val(sp:int64)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`128 + n <= sk + 4272`;
                           `sk + 4272 <= val(sp:int64)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun k ->
    SUBGOAL_THEN
     (vsubst [k,`k:num`]
       `nonoverlapping (word_add (sp:int64) (word k),8)
                       (word_sub sp (word(sk + 4272)),sk + 4272)`)
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HMH_ABOVE THEN
      UNDISCH_TAC `sk + 4368 <= 2 EXP 64` THEN ARITH_TAC;
      ALL_TAC])
   [`80`; `88`] THEN
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `wr < LENGTH(xl:byte list)` THEN
    UNDISCH_TAC `LENGTH(xl:byte list) - wr <= 0` THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`wr:num`; `orc:int32`; `owc:int32`; `ohwm:int32`;
    `p:byte list`; `wbo:int64`; `sv:num`; `st:num`; `ma:num`] THEN
  STRIP_TAC THEN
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
   [MAP_EVERY UNDISCH_TAC
     [`val(owc:int32) + k + 5 <= val(osize:int32)`;
      `val(odata:int64) + val(osize:int32) <= 2 EXP 64`; `0 < k`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add idata (word 0):int64) + LENGTH(xl:byte list) <=
                2 EXP 64` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_HMH_FIELDS_TAC
   [`(word pc:int64),libs2n_size`;
    `(word(pc + libs2n_data):int64),libs2n_data_size`;
    `(tlsb:int64),libs2n_tls_size`; `(ea:int64),(el:num)`;
    `(ka:int64),(kl:num)`; `(conn:int64),s2n_connection_size`;
    `(odata:int64),val(osize:int32)`; `(io:int64),(iol:num)`;
    `(eloc:int64),4`; `(blocked:int64),4`;
    `(cs:int64),s2n_cipher_suite_size`;
    `(ra:int64),s2n_record_algorithm_size`;
    `(word(pc + data_s2n_null_cipher):int64),s2n_cipher_size`;
    `(idata:int64),LENGTH(xl:byte list)`;
    `(word_sub (sp:int64) (word(sk + 4272)):int64),sk + 4368`];;

let S2N_HMH_FIXREG_TAC r k th =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  let rd = `read:(armstate,int64)component->armstate->int64` in
  let lhs_tm = mk_comb(mk_comb(rd,r),s) in
  FIRST_X_ASSUM(fun ath ->
    if is_eq(concl ath) && lhand(concl ath) = lhs_tm
    then ASSUME_TAC(REWRITE_RULE[th] ath) else NO_TAC);;

let S2N_HMH_SKIP_FACTS_TAC =
  SUBGOAL_THEN `~(word_add conn (word 1872):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HMH_NONZERO_OFFSET THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `val(irc:int32) + wr <= val(iwc:int32) /\
                ~(val(iwc:int32) < (val(irc:int32) + wr) + k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `val(irc:int32) + wr + k <= val(iwc:int32)` THEN ARITH_TAC;
    ALL_TAC];;

let S2N_HMH_SKIP_TAC k =
  SUBGOAL_THEN (S2N_HMH_AT `read W1 s = word k:int32` (k - 1)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HMH_ZX32 THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_HMH_EX,
    S2N_STUFFER_SKIP_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`word_add conn (word 1872):int64`; `word k:int32`;
    `word(val(irc:int32) + wr):int32`; `iwc:int32`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] k;;

(* The success of s2n_record_writev: the bytes written, the check, then      *)
(* s2n_stuffer_skip_read, up to the call of s2n_flush at s19                 *)

let S2N_HMH_AFTER_WV_TAC =
  ARM_STEPS_TAC S2N_HMH_EX (9--11) THEN
  S2N_HMH_FIXREG_TAC `X1` 11
   (MATCH_MP S2N_HMH_ZX2 (ASSUME `k < 2 EXP 32`)) THEN
  S2N_HMH_FIXREG_TAC `X21` 11
   (MATCH_MP S2N_HMH_ADD_ZX
     (MP (ARITH_RULE `wr + k <= LENGTH(xl:byte list) /\
                      LENGTH xl < 2 EXP 32 ==> wr + k < 2 EXP 32`)
         (CONJ (ASSUME `wr + k <= LENGTH(xl:byte list)`)
               (ASSUME `LENGTH(xl:byte list) < 2 EXP 32`)))) THEN
  S2N_HMH_SKIP_FACTS_TAC THEN
  ARM_STEPS_TAC S2N_HMH_EX [12] THEN
  S2N_PC_TAC[MATCH_MP S2N_HMH_BIT31 (ASSUME `k < 2 EXP 16`)] THEN
  ARM_STEPS_TAC S2N_HMH_EX [13] THEN
  S2N_HMH_SKIP_TAC 14 THEN
  ARM_STEPS_TAC S2N_HMH_EX (15--18) THEN
  S2N_PC_TAC[] THEN
  ARM_STEPS_TAC S2N_HMH_EX [19];;

(* The arguments of s2n_flush at s19: the bytes pending in out are p and     *)
(* then the record rc1 of the chunk, ending at the write cursor val owc + L  *)

let S2N_HMH_RC1 = `rcd (sv:num) (ct:byte) (SUB_LIST(wr,k) (xl:byte list))
                   :byte list`;;

let S2N_HMH_FLUSH_FACTS_TAC =
  let rc1 = S2N_HMH_RC1 in
  let l = mk_comb(`LENGTH:byte list->num`,rc1) in
  let owcl = mk_binop `(+):num->num->num` `val(owc:int32)` l in
  let wowcl = mk_comb(`word:num->int32`,owcl) in
  let hw = mk_binop `MAX:num->num->num` `val(ohwm:int32)` owcl in
  SUBGOAL_THEN (mk_binop `(<=):num->num->bool` hw `val(osize:int32)`)
  ASSUME_TAC THENL
   [REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [mk_binop `(<=):num->num->bool` owcl `val(osize:int32)`;
      `val(ohwm:int32) <= val(osize:int32)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,hw)),
                      hw)) ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC (mk_binop `(<=):num->num->bool` hw `val(osize:int32)`) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_conj(mk_eq(mk_comb(`val:int32->num`,wowcl),owcl),
                        mk_binop `(<=):num->num->bool` `val(orc:int32)` owcl))
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      UNDISCH_TAC (mk_binop `(<=):num->num->bool` owcl `val(osize:int32)`) THEN
      ARITH_TAC;
      UNDISCH_TAC `val(orc:int32) <= val(owc:int32)` THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`word_add odata (word(val(orc:int32))):int64`; `p:byte list`;
                 rc1; `s19:armstate`] S2N_HMH_BYTELIST_APPEND) THEN
  SUBGOAL_THEN
   `word_add (word_add odata (word(val(orc:int32))))
             (word(LENGTH(p:byte list)))
    :int64 = word_add odata (word(val(owc:int32)))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `val(orc:int32) <= val(owc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN (mk_eq(mk_binop `(+):num->num->num`
                        `val(owc:int32) - val(orc:int32)` l,
                      mk_binop `(-):num->num->num` owcl `val(orc:int32)`))
  SUBST1_TAC THENL
   [UNDISCH_TAC `val(orc:int32) <= val(owc:int32)` THEN ARITH_TAC;
    DISCH_TAC];;

let S2N_HMH_FLUSH_TAC k =
  let rc1 = S2N_HMH_RC1 in
  let l = mk_comb(`LENGTH:byte list->num`,rc1) in
  let owcl = mk_binop `(+):num->num->num` `val(owc:int32)` l in
  let wowcl = mk_comb(`word:num->int32`,owcl) in
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_HMH_EX,
    S2N_HMH_FLUSH_WIDE)
   [`conn:int64`; `blocked:int64`; `cfl:int32`; `odata:int64`;
    `osize:int32`; `orc:int32`; wowcl;
    mk_comb(`word:num->int32`,
            mk_binop `MAX:num->num->num` `val(ohwm:int32)` owcl);
    mk_binop `APPEND:byte list->byte list->byte list` `p:byte list` rc1;
    `wbo:int64`; `sendf:int64`; `ctx:int64`; `st:num`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `errf:int64`; `eloc:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `io:int64`; `iol:num`;
    `outp:num->byte list`; `intr:num->num`; `inp:num->byte list`;
    `fair:bool`; `n:num`; `sk + 4272`] k THEN
  TRY s2n_rwh_view_back_tac;;

let S2N_HMH_SUB_LIST_APPEND_RIGHT = prove
 (`!(l:A list) r m.
     SUB_LIST(0,LENGTH l + m) (APPEND l r) = APPEND l (SUB_LIST(0,m) r)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_HMH_FIXMEM_TAC lhs_tm th =
  FIRST_X_ASSUM(fun ath ->
    if is_eq(concl ath) && lhand(concl ath) = lhs_tm
    then ASSUME_TAC(REWRITE_RULE[th] ath) else NO_TAC);;

(* The test of the loop at s23 after a successful flush: the read cursor of  *)
(* handshake.io normalised, and the branch back to loop1 or to loop1_exit1   *)

let S2N_HMH_TEST_TAC =
  SUBGOAL_THEN `wr + k < 2 EXP 32 /\
                LENGTH(xl:byte list) MOD 2 EXP 32 = LENGTH xl /\
                (wr + k) MOD 2 EXP 32 = wr + k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC MOD_LT) THEN
    MAP_EVERY UNDISCH_TAC [`wr + k <= LENGTH(xl:byte list)`;
                           `LENGTH(xl:byte list) < 2 EXP 32`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  S2N_HMH_FIXMEM_TAC
   `read (memory :> bytes32 (word_add conn (word 1896))) s23`
   (REWRITE_RULE[GSYM ADD_ASSOC] (GSYM(ISPECL
     [`val(irc:int32) + wr`; `k:num`] (INST_TYPE [`:32`,`:N`] WORD_ADD)))) THEN
  ASM_CASES_TAC `wr + k < LENGTH(xl:byte list)` THEN
  S2N_PC_TAC[MATCH_MP S2N_HMH_ZX32
              (ASSUME `LENGTH(xl:byte list) < 2 EXP 32`);
             MATCH_MP S2N_HMH_ZX32 (ASSUME `wr + k < 2 EXP 32`);
             S2N_WORD_HI_LEMMA; VAL_WORD; DIMINDEX_32];;

(* Unfolding the chunks from wr, the fragments and the records in the goal   *)

let S2N_HMH_ALERTS_W0 = prove
 (`!q. s2n_flush_alerts_gcc13_O2 q (word 0) = []`,
  REWRITE_TAC[s2n_flush_alerts_gcc13_O2]);;

let S2N_HMH_UNFOLD_TAC =
  REWRITE_TAC[MATCH_MP S2N_HMH_CHUNKS_CONS
               (ASSUME `wr < LENGTH(xl:byte list)`)] THEN
  REWRITE_TAC[ASSUME `MIN (LENGTH(xl:byte list) - wr) mx = k`] THEN
  REWRITE_TAC[s2n_handshake_fragments_gcc13_O2; s2n_records_gcc13_O2;
              s2n_record_state_gcc13_O2; s2n_records_hwm_gcc13_O2;
              S2N_HMH_RECORDS_APPEND; S2N_HMH_STATE_APPEND;
              S2N_HMH_ALERTS_W0];;

(* The room for the next record (cursors 0): its size k' is at most k       *)

let S2N_HMH_NEXT_ROOM_TAC =
  SUBGOAL_THEN `MIN (LENGTH(xl:byte list) - (wr + k)) mx <= k`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`MIN (LENGTH(xl:byte list) - wr) mx = k`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES] THEN
  MAP_EVERY UNDISCH_TAC
   [`val(owc:int32) + k + 5 <= val(osize:int32)`;
    `MIN (LENGTH(xl:byte list) - (wr + k)) mx <= k`] THEN
  ARITH_TAC;;

(* The back edge at s23: the induction hypothesis, for the offset wr + k,    *)
(* an empty out (cursors 0), no alert and the state after the flush          *)

let S2N_HMH_IH_TAC =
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
    FIRST_X_ASSUM(MP_TAC o PURE_REWRITE_RULE[S2N_HMH_FRAGS_W0] o SPECL
     [`wr + k:num`; `word 0:int32`; `word 0:int32`;
      `word(MAX (val(ohwm:int32))
                (val(owc:int32) + LENGTH(rcd (sv:num) (ct:byte)
                  (SUB_LIST(wr,k) (xl:byte list)):byte list))):int32`;
      `[]:byte list`; wbo1; sv2; `read (memory :> bytes(io,iol)) s23`;
      `read (memory :> bytes(ka,kl)) s23`] o
     check (fun th -> is_forall(concl th) && free_in `f:num` (concl th)))) THEN
  ASM_REWRITE_TAC[VAL_WORD_0; LE_0; LE_REFL; SUB_REFL; LENGTH] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`LENGTH(xl:byte list) - wr <= SUC f`; `0 < k`]
      THEN ARITH_TAC;
      S2N_HMH_NEXT_ROOM_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[LE_REFL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_HMH_EX "s24";;

(* The ends of the paths of the loop body                                    *)

let rec S2N_HMH_AEADV_CHAIN_TAC (asl,w as g) =
  let l,r = dest_eq w in
  if l = r then REFL_TAC g else
  let (_,th) = find (fun (_,th) ->
    is_eq(concl th) && lhand(concl th) = l && rand(concl th) <> l) asl in
  let z = rand(concl th) in
  if z = r then ACCEPT_TAC th g else
  (MATCH_MP_TAC(ISPECL [l; z; r] EQ_TRANS) THEN
   CONJ_TAC THENL [ACCEPT_TAC th; S2N_HMH_AEADV_CHAIN_TAC]) g;;

let S2N_HMH_AEAD_TAC =
  W(fun (asl,w) ->
    let _,bod = dest_exists w in
    let n = lhand(lhand bod) in
    EXISTS_TAC n THEN CONJ_TAC THENL
     [REFL_TAC;
      CONJ_TAC THENL [s2n_rwh_aead_chain_tac; S2N_HMH_AEADV_CHAIN_TAC]]);;

let S2N_HMH_IHOK_TAC =
  S2N_FINAL_TAC THEN DISJ1_TAC THEN S2N_HMH_UNFOLD_TAC THEN
  REWRITE_TAC[S2N_HMH_FRAGS_W0; APPEND; GSYM APPEND_ASSOC; LENGTH_APPEND;
              ADD_CLAUSES; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              CONJUNCT1 LENGTH] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC; S2N_HMH_AEAD_TAC];;

let S2N_HMH_IHERR_TAC k =
  let sv = mk_var("s"^string_of_int k,`:armstate`) in
  let otm = vsubst [sv,`s:armstate`]
    `outp (read (memory :> bytes (io:int64,iol:num)) s):byte list` in
  S2N_FINAL_TAC THEN DISJ2_TAC THEN
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = otm) asl) in
    let r = rhs(concl th) in
    let l = rand(lhand r) in
    let mv = rand(rand(rator(rand r))) in
    EXISTS_TAC (mk_binop `(+):num->num->num`
                  (mk_comb(`LENGTH:byte list->num`,l)) mv)) THEN
  S2N_HMH_UNFOLD_TAC THEN REWRITE_TAC[S2N_HMH_FRAGS_W0; APPEND] THEN
  REWRITE_TAC[APPEND_ASSOC] THEN
  REWRITE_TAC[S2N_HMH_SUB_LIST_APPEND_RIGHT] THEN
  REWRITE_TAC[APPEND_ASSOC];;

let S2N_HMH_EXIT_TAC =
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
  S2N_FINAL_TAC THEN DISJ1_TAC THEN S2N_HMH_UNFOLD_TAC THEN
  REWRITE_TAC[MATCH_MP S2N_HMH_CHUNKS_NIL
               (ASSUME `LENGTH(xl:byte list) <= wr + k`)] THEN
  REWRITE_TAC[MAP; APPEND_NIL; s2n_records_gcc13_O2;
              s2n_record_state_gcc13_O2; s2n_records_hwm_gcc13_O2; APPEND;
              GSYM APPEND_ASSOC; LENGTH_APPEND] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONJUNCT1 LENGTH; ADD_CLAUSES] THEN
  FIRST [S2N_HMH_AEAD_TAC;
         CONJ_TAC THENL
          [AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC; S2N_HMH_AEAD_TAC]];;

let S2N_HMH_FLERR_TAC =
  ARM_STEPS_TAC S2N_HMH_EX [21] THEN
  S2N_FINAL_TAC THEN DISJ2_TAC THEN
  W(fun (asl,w) ->
    let l = lhand(snd(dest_exists w)) in
    EXISTS_TAC(rand(rand(rator(rand l))))) THEN
  S2N_HMH_UNFOLD_TAC THEN REWRITE_TAC[APPEND_NIL; APPEND_ASSOC] THEN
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

(* One iteration of the loop, from s0 at its header                          *)

let S2N_HMH_BODY_TAC =
  ENSURES_INIT_TAC "s0" THEN s2n_rwh_view_ghost_tac THEN
  ARM_STEPS_TAC S2N_HMH_EX (1--7) THEN
  S2N_HMH_WVARGS_TAC THEN S2N_HMH_WVCALL_TAC THEN
  TRY s2n_rwh_view_back_tac THENL
   [ARM_STEPS_TAC S2N_HMH_EX (9--12) THEN
    S2N_FINAL_TAC THEN DISJ2_TAC THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL];
    ALL_TAC] THEN
  S2N_HMH_AFTER_WV_TAC THEN S2N_HMH_FLUSH_FACTS_TAC THEN
  S2N_HMH_FLUSH_TAC 20 THENL
   [ARM_STEPS_TAC S2N_HMH_EX (21--23) THEN S2N_HMH_TEST_TAC THENL
     [S2N_HMH_IH_TAC THENL [S2N_HMH_IHOK_TAC; S2N_HMH_IHERR_TAC 24];
      S2N_HMH_EXIT_TAC];
    S2N_HMH_FLERR_TAC];;

let S2N_HMH_LOOP = prove
 (S2N_HMH_LOOP_STMT,
  S2N_HMH_LOOP_INTRO_TAC THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THENL
   [REWRITE_TAC[ASSUME `cfg:int64 = word 0`] THEN S2N_HMH_BODY_TAC;
    REWRITE_TAC[ASSUME `~(cfg:int64 = word 0)`] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(cfg:int64 = word 0)`)) THEN
    REWRITE_TAC[ASSUME `~(cfg:int64 = word 0)`] THEN STRIP_TAC THEN
    MAP_EVERY (fun x -> s2n_rwh_field_fact_gen `ip:int64` x
                          `(cfg:int64),s2n_config_size`)
     [`(sa:int64),8`; `(ivp:int64),12`;
      `(word_add (keyp:int64) (word 8):int64),8`] THEN
    S2N_HMH_BODY_TAC]);;


(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_collect_client_hello_proof.ml (copies of its helpers, from      *)
(* FRAME_SPLIT_CONV to SUB_TAC, and of its lemmas about the model).          *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_FRAME_SPLIT_CONV =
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

let S2N_HMH_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_HMH_FRAME_SPLIT_CONV tm in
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

let S2N_HMH_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_HMH_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_HMH_STACK_BOUND = prove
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
(* word_add (word_sub x (word y)) (word(c - k)) or word_sub x (word y): an   *)
(* offset from the base of the window of the allocator                       *)

let S2N_HMH_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_add (word_sub x (word y)) (word a)`,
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

(* ------------------------------------------------------------------------- *)
(* Writes inside a live block. ALLOC_SNAPSHOT_ASSIGNS keeps a snapshot over  *)
(* a write of a whole live block, or of a range outside the owned regions;   *)
(* the copy of the bytes of the stuffer into the blob after s2n_realloc      *)
(* writes a part of a live block. ASSIGNS_IN_BLOCK keeps the snapshot over a *)
(* write of a range contained in some live block of its state and disjoint   *)
(* from its blocks, and SNAPSHOT_FRAME_TAC, SNAPSHOT_UPDATE_TAC and          *)
(* FINAL_STATE_TAC are ALLOC_SNAPSHOT_FRAME_TAC, ALLOC_SNAPSHOT_UPDATE_TAC   *)
(* and ALLOC_FINAL_STATE_TAC with that case added; it needs the facts        *)
(* EX (contained (a,k)) (live h) and ALL (nonoverlapping (a,k)) blocks among *)
(* the assumptions, for the range (a,k) of the frame.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_ASSIGNS_IN_BLOCK = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks
     ==> !a k. EX (contained (a,k)) (live h) /\
               ALL (nonoverlapping (a,k)) blocks
               ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                          ASSIGNS (memory :> bytes(a,k)) s s'
                          ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THEN
  ASM_MESON_TAC[EX_CONTAINED_NONOVERLAPPING; NONOVERLAPPING_SYM]);;

let S2N_HMH_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_HMH_ASSIGNS_IN_BLOCK
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let inst = term_match [] pat snap in
    let th1 = INSTANTIATE inst th0 and th1' = INSTANTIATE inst th0' in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let mem_th' = MATCH_MP th1' (CONJ model_th blocks_th) in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let mem_side_tac' =
      CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[EX] THEN NO_TAC) ORELSE
       ALL_NONOVERLAPPING_TAC) in
    let mem_tac =
      (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
      (MATCH_MP_TAC mem_th' THEN mem_side_tac') in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then mem_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL [SUBSUMED_ASSIGNS_TAC; mem_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_HMH_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_HMH_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(* The stack window of the flush called from the function (sp + 4272 is its  *)
(* stack pointer), as the simulation writes it in the frame of a path, is    *)
(* the window of the allocator and the callees of the statement.             *)

let S2N_HMH_WIN_NORM = prove
 (`!(sp:int64) sk.
     word_add sp (word_sub (word 4272) (word(sk + 4272))) =
     word_sub sp (word sk)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_HMH_FINAL_STATE_TAC sv =
  S2N_HMH_IDEMPOT_TAC THEN
  S2N_HMH_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = PURE_REWRITE_RULE[S2N_HMH_WIN_NORM]
                  (snd(find (is_frame_between sb sv o snd) asl)) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_HMH_SNAPSHOT_TAC sv =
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
      else [] in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_HMH_SIDE_TAC =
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
   FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
                         NO_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_HMH_SUB_TAC (execth,subth) =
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
    let th0 = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                (SPECL ilist subth) in
    S2N_HMH_IDEMPOT_TAC THEN
    S2N_HMH_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_HMH_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_HMH_SIDE_TAC; ALL_TAC]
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
    TRY(S2N_HMH_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the main proof: the low byte of the word of flags, the stack   *)
(* pointer of s2n_flush, and the stack of s2n_quic_write_handshake_message   *)
(* inside that of the function.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_BYTES8_32 = prove
 (`!(a:int64) s.
     read (memory :> bytes8 a) s = word_zx (read (memory :> bytes32 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes8; bytes32; READ_COMPONENT_COMPOSE; asword; through;
              read] THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
              ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HMH_BIT2_ZX = prove
 (`!x:int32. bit 2 (word_zx x:byte) <=> bit 2 x`,
  REWRITE_TAC[BIT_WORD_ZX; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HMH_SP_LEMMA = prove
 (`!(sp:int64) k. k + 96 <= val(word_add sp (word 4368))
                  ==> k <= val(word_add sp (word 4272))`,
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
    DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `v + 4272 < 2 EXP 64` THENL
     [ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC;
      MP_TAC(SPECL [`v:num`; `4272`; `2 EXP 64`] MOD_ADD_CASES) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ARITH_TAC]]);;

let S2N_HMH_AND255 = prove
 (`!y:int32. word_zx(word_and y (word 255)):int64 =
             word_zx(word_subword (word_subword y (0,16):int16) (0,8):byte)`,
  CONV_TAC WORD_BLAST);;

let S2N_HMH_ADD_SUB = WORD_RULE `!x y:int32. word_add x (word_sub y x) = y`;;

let S2N_HMH_SUB_SUB = WORD_RULE `!x y:int32. word_sub y (word_sub y x) = x`;;

(* ------------------------------------------------------------------------- *)
(* The start of each path: the variables (the stack pointer offset by 4368,  *)
(* so that the window of the allocator is the sk bytes below it), the        *)
(* hypotheses, and a name for the result of the allocation (which does not   *)
(* happen, out having a buffer).                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_REGIONS_TAC =
  MAP_EVERY (fun x ->
    SUBGOAL_THEN
     (vsubst [x,`x:int64#num`]
        `ALL (nonoverlapping (x:int64#num)) (regions:(int64#num)list)`)
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HMH_ALL_CONTAINED THEN
      EXISTS_TAC `(ip:int64),s2n_crypto_parameters_size` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC])
   [`(sa:int64),8`; `(ivp:int64),12`;
    `(word_add (keyp:int64) (word 8):int64),8`];;

let S2N_HMH_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `blocked:int64`; `cfl:int32`; `cfg:int64`;
    `fflags:byte`; `sendf:int64`; `ctx:int64`; `cv1:num`;
    `odata:int64`; `osize:int32`; `oalloc:int32`;
    `og:byte`; `orc:int32`; `owc:int32`; `ohwm:int32`; `ofl:byte`;
    `p:byte list`; `wbo:int64`; `iodata:int64`; `irc:int32`; `iwc:int32`;
    `iofl:byte`; `xl:byte list`; `mx:num`;
    `rcd:num->byte->byte list->byte list`;
    `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`; `sv:num`;
    `io:int64`; `iol:num`; `st:num`; `outp:num->byte list`;
    `intr:num->num`; `h:H`; `cont:int64#num->num`; `ovr:int32`;
    `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
    `cp:int64`; `spp:int64`; `cs:int64`; `ra:int64`;
    `flg:int32`; `fiv:byte`; `riv:byte`;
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
    let spwin,rest = CONJ_PAIR rest in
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
    let facts,sl8,_ = S2N_HMH_ASSUME_ALL wvc in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spbig THEN ASSUME_TAC spwin THEN ASSUME_TAC n48 THEN
    ASSUME_TAC model THEN
    ASSUME_TAC mc THEN
    ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC errc THEN ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    ASSUME_TAC sc THEN ASSUME_TAC wvc THEN facts THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest) THEN sl8) THEN
  MP_TAC(ISPEC `(alloc:H->num->int64#H) h 8087` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p8:int64`; `h8:H`] THEN DISCH_TAC;;

let S2N_HMH_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4368):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 4368 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HMH_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MAP_EVERY (fun k ->
    SUBGOAL_THEN
     (mk_binop `(<=):num->num->bool` k
        `val(word_add stackpointer (word 4272):int64)`) ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`stackpointer:int64`; k] S2N_HMH_SP_LEMMA) THEN
      MAP_EVERY UNDISCH_TAC
       [`sk + 4368 <= val(word_add stackpointer (word 4368):int64)`;
        `128 + n <= sk + 4272`] THEN ARITH_TAC;
      ALL_TAC])
   [`sk + 4272`; `128 + n`; `4272`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
  ALLOC_PRESERVED_TAC "x24_init" `X24` THEN
  ALLOC_PRESERVED_TAC "x25_init" `X25` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_HMH_SNAPSHOT_TAC `s0:armstate`;;

let S2N_HMH_FINAL_TAC =
  W(fun (asl,w) -> S2N_HMH_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[s2n_message_hwm_gcc13_O2];;

(* The high water mark that s2n_quic_write_handshake_message leaves, as the *)
(* maximum of the old one and the end of the message                         *)

let S2N_HMH_QUIC_HWM = prove
 (`!(owc:int32) (d:int32) (ohwm:int32).
     val owc + val d < 2 EXP 32
     ==> word(MAX (val ohwm) (val owc + val d)):int32 =
         (if val(word_add owc d) <= val ohwm then ohwm else word_add owc d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add owc d:int32) = val owc + val d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `val(owc:int32) + val(d:int32) <= val(ohwm:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `MAX (val(ohwm:int32)) (val(owc:int32) + val(d:int32)) =
                  val ohwm` (fun th -> REWRITE_TAC[th; WORD_VAL]) THEN
    REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `MAX (val(ohwm:int32)) (val(owc:int32) + val(d:int32)) =
                  val owc + val d` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[WORD_ADD; WORD_VAL]]);;

let S2N_HMH_QUIC_HWM_FACTS = prove
 (`!(owc:int32) (iwc:int32) (irc:int32) (ohwm:int32) (osize:int32)
    (xl:byte list).
     val owc + val(word_sub iwc irc) <= val osize /\
     val ohwm <= val osize /\
     LENGTH xl = val(word_sub iwc irc)
     ==> word(MAX (val ohwm) (val owc + LENGTH xl)):int32 =
         (if val owc + val(word_sub iwc irc) <= val ohwm
          then ohwm else word_add owc (word_sub iwc irc)) /\
         MAX (val ohwm) (val owc + LENGTH xl) <= val osize`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(owc:int32) + val(word_sub (iwc:int32) irc) < 2 EXP 32`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `val(owc:int32) + val(word_sub (iwc:int32) irc) <=
                 val(osize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add owc (word_sub iwc irc):int32) =
                val owc + val(word_sub iwc irc)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`owc:int32`; `word_sub (iwc:int32) irc`; `ohwm:int32`]
                  S2N_HMH_QUIC_HWM) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`val(owc:int32) + val(word_sub (iwc:int32) irc) <= val(osize:int32)`;
      `val(ohwm:int32) <= val(osize:int32)`] THEN ARITH_TAC]);;

(* Facts at s0 for the paths with bytes to send: the low byte of the flags,  *)
(* the length of the message and its contents as a number                    *)

let S2N_HMH_S0_FACTS_TAC iod =
  let bl = vsubst [iod,`iodata:int64`]
   `read (memory :> bytelist(word_add iodata (word(val(irc:int32))),
                             val(word_sub (iwc:int32) irc))) s0` in
  SUBGOAL_THEN `word_subword (word_subword (word_zx (x1:int64):int32) (0,16)
                  :int16) (0,8):byte = word TLS_CHANGE_CIPHER_SPEC`
  ASSUME_TAC THENL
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
           (SPECL [`conn:int64`; `s0:armstate`] S2N_HMH_BYTES8_32))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = bl
    then let th' = REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th in
         ASSUME_TAC(CONJUNCT2 th') THEN
         STRIP_ASSUME_TAC(MATCH_MP
           (ARITH_RULE `a:num = b ==> a <= b /\ b <= a`) (CONJUNCT1 th'))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) =
       `read (memory :> bytelist(word_add odata (word(val(orc:int32))),
                                 val(owc:int32) - val orc)) s0`
    then STRIP_ASSUME_TAC(MATCH_MP
           (ARITH_RULE `a:num = b ==> a <= b /\ b <= a`)
           (CONJUNCT1(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th)))
    else NO_TAC);;

(* The bytes pending in out when s2n_flush is called after                   *)
(* s2n_quic_write_handshake_message (in the state before the call at k): p   *)
(* and the message, up to the new write cursor                               *)

let S2N_HMH_QFLUSH_FACTS_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let at tm = vsubst [s,`s:armstate`] tm in
  let lens = `LENGTH(p:byte list) = val(owc:int32) - val(orc:int32) /\
              LENGTH(xl:byte list) = val(word_sub (iwc:int32) irc)` in
  let lens_tac =
    CONJ_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] in
  SUBGOAL_THEN `val(word_add owc (word_sub iwc irc):int32) =
                val(owc:int32) + val(word_sub (iwc:int32) irc) /\
                val(orc:int32) <= val owc + val(word_sub iwc irc) /\
                val(owc:int32) + val(word_sub (iwc:int32) irc) <=
                val(osize:int32)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(val(osize:int32) < val(owc:int32) +
                   val(word_sub (iwc:int32) irc))` THEN
    UNDISCH_TAC `val(orc:int32) <= val(owc:int32)` THEN
    REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      UNDISCH_TAC `~(val(osize:int32) < val(owc:int32) +
                     val(word_sub (iwc:int32) irc))` THEN
      UNDISCH_TAC `val(osize:int32) < 2 EXP 32` THEN ARITH_TAC;
      UNDISCH_TAC `val(orc:int32) <= val(owc:int32)` THEN ARITH_TAC;
      UNDISCH_TAC `~(val(osize:int32) < val(owc:int32) +
                     val(word_sub (iwc:int32) irc))` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(xl:byte list) = val(word_sub (iwc:int32) irc)`
  (fun lth ->
    MP_TAC(SPECL [`owc:int32`; `iwc:int32`; `irc:int32`; `ohwm:int32`;
                  `osize:int32`; `xl:byte list`] S2N_HMH_QUIC_HWM_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[lth]; ALL_TAC] THEN
    STRIP_TAC) THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN (at `read (memory :> bytelist(word_add odata
                      (word(val(owc:int32))),val(word_sub (iwc:int32) irc))) s
                    = xl`) ASSUME_TAC THENL
   [REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN (at `read (memory :> bytelist(word_add odata
                      (word(val(orc:int32))),
                      (val(owc:int32) + val(word_sub (iwc:int32) irc)) -
                      val orc)) s = APPEND p xl`) ASSUME_TAC THENL
   [SUBGOAL_THEN lens STRIP_ASSUME_TAC THENL [lens_tac; ALL_TAC] THEN
    SUBGOAL_THEN
     `(val(owc:int32) + val(word_sub (iwc:int32) irc)) - val(orc:int32) =
      LENGTH(p:byte list) + LENGTH(xl:byte list)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `val(orc:int32) <= val(owc:int32)`
      THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC S2N_HMH_BYTELIST_APPEND THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `word_add (word_add odata (word(val(orc:int32))))
               (word(val(owc:int32) - val orc)):int64 =
      word_add odata (word(val owc))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `val(orc:int32) <= val(owc:int32)` THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

(* The loop, at its header in the state before step k: the facts about the   *)
(* registers and the memory in the forms of S2N_HMH_LOOP, and the lemma for  *)
(* the whole message (f = LENGTH xl, wr = 0)                                 *)

let S2N_HMH_LOOPCALL_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let at tm = vsubst [s,`s:armstate`] tm in
  let lth_tm = `LENGTH(xl:byte list) = val(word_sub (iwc:int32) irc)` in
  SUBGOAL_THEN lth_tm MP_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun lth ->
    let wl = REWRITE_RULE[GSYM lth] (ISPEC `word_sub (iwc:int32) irc`
               (INST_TYPE [`:32`,`:M`; `:64`,`:N`] word_zx)) in
    S2N_HMH_FIXMEM_TAC (at `read X20 s`)
     (CONJ WORD_ZX_ZX_32_64 wl) THEN
    S2N_HMH_FIXMEM_TAC
     (at `read (memory :> bytes64 (word_add stackpointer (word 4360))) s`)
     (CONJ WORD_ZX_ZX_32_64 wl) THEN
    S2N_HMH_FIXMEM_TAC
     (at `read (memory :> bytelist(word_add iodata (word(val(irc:int32))),
                                   val(word_sub (iwc:int32) irc))) s`)
     (GSYM lth) THEN
    S2N_HMH_FIXMEM_TAC (at `read X24 s`)
     (CONJ S2N_HMH_AND255
       (CONJ (ASSUME `word_subword (word_subword (word_zx (x1:int64):int32)
                        (0,16):int16) (0,8):byte =
                        word TLS_CHANGE_CIPHER_SPEC`)
             (ISPEC `word TLS_CHANGE_CIPHER_SPEC:byte`
                (INST_TYPE [`:8`,`:M`; `:64`,`:N`] word_zx))))
    THEN
    S2N_HMH_FIXMEM_TAC
     (at `read (memory :> bytes32 (word_add conn (word 1896))) s`)
     S2N_HMH_SUB_SUB THEN
    SUBGOAL_THEN `val(irc:int32) + LENGTH(xl:byte list) = val(iwc:int32) /\
                  0 < LENGTH xl` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[lth; VAL_WORD_SUB_CASES] THEN
      REWRITE_TAC[ASSUME `val(irc:int32) <= val(iwc:int32)`] THEN
      MP_TAC(ASSUME `~(iwc:int32 = irc)`) THEN REWRITE_TAC[GSYM VAL_EQ] THEN
      UNDISCH_TAC `val(irc:int32) <= val(iwc:int32)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(p:byte list) = val(owc:int32) - val(orc:int32)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `val(word_add iodata (word(val(irc:int32))):int64) +
                  LENGTH(xl:byte list) <= 2 EXP 64` ASSUME_TAC THENL
     [SUBGOAL_THEN `val(word_add iodata (word(val(irc:int32))):int64) =
                    val iodata + val irc` SUBST1_TAC THENL
       [MATCH_MP_TAC S2N_HMH_VAL_ADD THEN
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
    FIRST_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(iwc:int32 = irc)`
      then ASSUME_TAC(REWRITE_RULE[GSYM lth]
             (MP th (ASSUME `~(iwc:int32 = irc)`)))
      else NO_TAC) THEN
    MP_TAC(SPECL
     [`conn:int64`; `word TLS_CHANGE_CIPHER_SPEC:byte`; `blocked:int64`;
      `cfl:int32`; `cfg:int64`;
      `fflags:byte`; `sendf:int64`; `ctx:int64`; `cv1:num`;
      `odata:int64`; `osize:int32`;
      `word_add iodata (word(val(irc:int32))):int64`; `irc:int32`;
      `iwc:int32`; `xl:byte list`; `mx:num`;
      `rcd:num->byte->byte list->byte list`;
      `nxt:num->byte->byte list->num`; `sa:int64`; `8`; `io:int64`;
      `iol:num`; `outp:num->byte list`; `intr:num->num`; `ovr:int32`;
      `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
      `cp:int64`; `spp:int64`; `cs:int64`; `ra:int64`;
      `flg:int32`; `fiv:byte`; `riv:byte`;
      `tag:byte`; `ivp:int64`; `ivb:byte list`; `keyp:int64`;
      `actx:int64`; `encf:int64`; `a:num`; `k:byte list`; `ka:int64`;
      `kl:num`; `aeadv:num->int64->(num#byte list)option`;
      `blkv:num->int64->num option`; `cipv:num->int64->C option`;
      `ko:num->K`;
      `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
      `pc:num`; `word_add stackpointer (word 4272):int64`; `tga:int64`;
      `errf:int64`; `eloc:int64`; `mmf:int64`; `slf:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `inp:num->byte list`;
      `fair:bool`; `n:num`; `sk:num`] S2N_HMH_LOOP) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(DISCH_TAC THEN REPEAT CONJ_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`LENGTH(xl:byte list)`; `0`; `orc:int32`; `owc:int32`; `ohwm:int32`;
      `p:byte list`; `wbo:int64`; `sv:num`; `st:num`; `mst:num`]) THEN
    ASM_REWRITE_TAC[SUB_0; LE_REFL; ADD_CLAUSES; WORD_VAL] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ARM_BIGSTEP_TAC S2N_HMH_EX ("s"^string_of_int k));;

(* ------------------------------------------------------------------------- *)
(* The simulation of a path, with the calls keyed by their entry addresses   *)
(* and the loop by its header, and S2N_PC_TAC for the branches.              *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_PC_THS =
  [BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH; VAL_EQ_0;
   WORD_ZX_ZX_32_64; WORD_SUB_EQ_0];;

let S2N_HMH_MAIN_PC_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC S2N_HMH_PC_THS THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV WORD_RED_CONV)) THEN
    REWRITE_TAC[] THEN DISCH_TAC);;

let S2N_HMH_WREG_TAC tm k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`] tm) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;

let S2N_HMH_DRIVE_TAC iod loopth =
  let ex = S2N_HMH_EX in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let qe = S2N_SUBROUTINE_SIM_TAC (lth, ex,
             S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and qw = S2N_HMH_SUB_TAC (ex,
       S2N_QUIC_WRITE_HANDSHAKE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and fl = S2N_SUBROUTINE_SIM_TAC (lth, ex,
             S2N_HMH_FLUSH_WIDE)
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
    layout "s2n_quic_write_handshake_message",
    (fun k -> qw [`conn:int64`; `odata:int64`; `osize:int32`;
                  `oalloc:int32`; `og:byte`; `owc:int32`; `ohwm:int32`;
                  `ofl:byte`; iod; `irc:int32`; `iwc:int32`;
                  `num_of_bytelist(xl:byte list)`; `h:H`;
                  `cont:int64#num->num`; `p8:int64`; `h8:H`; `pc:num`;
                  `read X30 s`; `read SP s`; `regions:(int64#num)list`;
                  `align:num`; `heap_repr:H->armstate->bool`;
                  `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                  `free:H->int64->H`; `fm:int64`; `ff:int64`; `sk:num`;
                  `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
                  `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_flush",
    (fun k -> S2N_HMH_QFLUSH_FACTS_TAC k THEN
              fl [`conn:int64`; `blocked:int64`; `cfl:int32`; `odata:int64`;
                  `osize:int32`; `orc:int32`;
                  `word_add owc (word_sub iwc irc):int32`;
                  `if val(word_add owc (word_sub iwc irc):int32) <=
                      val(ohwm:int32)
                   then ohwm else word_add owc (word_sub iwc irc)`;
                  `APPEND (p:byte list) xl`; `wbo:int64`; `sendf:int64`;
                  `ctx:int64`; `st:num`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `errf:int64`; `eloc:int64`; `tlsb:int64`;
                  `ea:int64`; `el:num`; `ev:num`; `io:int64`; `iol:num`;
                  `outp:num->byte list`;
                  `intr:num->num`; `inp:num->byte list`; `fair:bool`;
                  `n:num`; `sk + 4272`] k THEN TRY s2n_rwh_view_back_tac);
    layout "s2n_stuffer_raw_read",
    (fun k -> S2N_HMH_WREG_TAC `read W1 s = word_sub iwc irc:int32` k THEN
              rr [`word_add conn (word 1872):int64`;
                  `word_sub iwc irc:int32`; iod; `irc:int32`;
                  `iwc:int32`; `iofl:byte`; `pc:num`; `read X30 s`;
                  `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`] k);
    layout "s2n_stuffer_rewind_read",
    (fun k -> S2N_HMH_WREG_TAC `read W1 s = word_sub iwc irc:int32` k THEN
              S2N_HMH_FIXMEM_TAC (S2N_HMH_AT
               `read (memory :> bytes32 (word_add conn (word 1896))) s`
               (k - 1)) S2N_HMH_ADD_SUB THEN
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
      else S2N_HMH_MAIN_PC_TAC THEN loop (k - 1)) in
  loop 8;;


(* ------------------------------------------------------------------------- *)
(* The ends of the paths: success, an error before anything is sent, or an   *)
(* error with some prefix sent (the witness from the callee's postcondition) *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_END_TAC =
  S2N_HMH_FINAL_TAC THEN
  FIRST
   [DISJ1_TAC THEN
    REWRITE_TAC[s2n_flush_alerts_gcc13_O2; s2n_records_gcc13_O2;
                s2n_record_state_gcc13_O2; APPEND_NIL; LENGTH_APPEND;
                LENGTH; ADD_CLAUSES] THEN
    S2N_HMH_AEAD_TAC THEN NO_TAC;
    DISJ2_TAC THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL] THEN NO_TAC;
    DISJ2_TAC THEN
    W(fun (asl,w) ->
      let l = lhand(snd(dest_exists w)) in
      EXISTS_TAC(rand(rand(rator(rand l))))) THEN
    REWRITE_TAC[s2n_flush_alerts_gcc13_O2; s2n_records_gcc13_O2;
                APPEND_NIL] THEN NO_TAC];;

let S2N_HMH_PATH_TAC iod =
  S2N_HMH_PREP_TAC THEN S2N_HMH_S0_FACTS_TAC iod THEN
  ASSUME_TAC(ISPEC `cfl:int32` S2N_HMH_BIT2_ZX) THEN
  S2N_HMH_DRIVE_TAC iod S2N_HMH_LOOPCALL_TAC THEN S2N_HMH_END_TAC;;

(* The paths with bytes to send, for the QUIC condition q of the branch      *)
(* (cfg NULL or not): out full, a NULL message, the copy and the flush, or   *)
(* the records                                                               *)

let S2N_HMH_SEND_TAC q =
  let fulltm = `val(osize:int32) < val(owc:int32) +
                val(word_sub (iwc:int32) irc)` in
  let null_path =
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `iodata:int64 = word 0`)) THEN
    S2N_HMH_PATH_TAC `word 0:int64` in
  ASM_CASES_TAC q THENL
   [REWRITE_TAC[ASSUME q] THEN
    ASM_CASES_TAC fulltm THENL
     [S2N_HMH_PATH_TAC `iodata:int64`;
      ASM_CASES_TAC `iodata:int64 = word 0` THENL
       [null_path; S2N_HMH_PATH_TAC `iodata:int64`]];
    REWRITE_TAC[ASSUME(mk_neg q)] THEN
    ASM_CASES_TAC `iodata:int64 = word 0` THENL
     [null_path;
      SUBGOAL_THEN `~(word_add iodata (word(val(irc:int32))):int64 = word 0)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC S2N_HMH_NONZERO_OFFSET THEN
        EXISTS_TAC `val(iwc:int32)` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `val(irc:int32) <= val(iwc:int32)` THEN
        UNDISCH_TAC `~(iwc:int32 = irc)` THEN
        REWRITE_TAC[GSYM VAL_EQ] THEN ARITH_TAC;
        S2N_HMH_PATH_TAC `iodata:int64`]]];;

(* ========================================================================= *)
(* The statement that is proved first: that of the theorem with sk in place  *)
(* of the sum of the window sk of the allocator and the window n of the      *)
(* callback, so that the stack region is sk + 4368 bytes below the stack     *)
(* pointer and the window of the callback is inside it (128 + n <= sk +      *)
(* 4272).                                                                    *)
(* ========================================================================= *)

let S2N_HMH_INNER_STMT =
 `!conn blocked cfl cfg fflags sendf ctx cv1 odata osize oalloc
   og orc owc ohwm ofl p wbo iodata irc iwc iofl xl mx rcd nxt sa sl sv io
   iol st outp intr h cont ovr mfl htype mode spv ip cp spp cs ra flg
   fiv riv tag ivp ivb keyp actx encf a k mst ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga errf eloc mmf
   msf slf tlsb ea el ev (inp:num->byte list) (fair:bool) n.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ sk + 4368 <= val stackpointer /\
     128 + n <= sk + 4272 /\
     48 <= n /\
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
      aeadv blkv cipv ko SEAL conn (word TLS_CHANGE_CIPHER_SPEC) cfg ovr mfl
      htype mode spv ip cp spp ip cs ra (word(pc + data_s2n_null_cipher)) flg
      (word 0) fiv riv tag ivp ivb keyp actx encf a k cv1 mx rcd nxt sa sl /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       word_sub stackpointer (word(sk + 4368)),sk + 4368;
       tlsb,libs2n_tls_size]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 4368)),sk + 4368))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALL (nonoverlapping (io,iol))
      [word_sub stackpointer (word(sk + 4368)),sk + 4368;
       tlsb,libs2n_tls_size] /\
     (~(conn = word 0)
      ==> ~(blocked = word 0) /\ ~(odata = word 0) /\ ~bit 17 cfl /\
          val conn + s2n_connection_size <= 2 EXP 64 /\
          val orc <= val owc /\ val owc <= val osize /\
          val ohwm <= val osize /\
          val odata + val osize <= 2 EXP 64 /\
          val irc <= val iwc /\ val iodata + val iwc <= 2 EXP 64 /\
          (~(iwc = irc)
           ==> val owc + MIN (val(word_sub iwc irc)) mx +
               5 <= val osize) /\
          (val osize < val owc + val(word_sub iwc irc) ==> ~bit 1 ofl) /\
          PAIRWISE nonoverlapping
           [word_sub stackpointer (word(sk + 4368)),sk + 4368;
            tlsb,libs2n_tls_size; conn,s2n_connection_size;
            odata,val osize; ip,s2n_crypto_parameters_size; io,iol;
            eloc,4; blocked,4; ka,kl; cs,s2n_cipher_suite_size;
            ra,s2n_record_algorithm_size;
            word(pc + data_s2n_null_cipher),s2n_cipher_size;
            word_add iodata (word(val irc)),val(word_sub iwc irc)] /\
          ALLPAIRS nonoverlapping
           [conn,s2n_connection_size; odata,val osize;
            ip,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
            ka,kl; word_add iodata (word(val irc)),val(word_sub iwc irc)]
           (CONS (word 0,1)
            (CONS (word pc,libs2n_size)
             (CONS (word(pc + libs2n_data),libs2n_data_size)
              (CONS (ea,el) regions)))) /\
          ALLPAIRS nonoverlapping
           [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            word(pc + data_s2n_null_cipher),s2n_cipher_size]
           (CONS (word 0,1)
            (CONS (word pc,libs2n_size) (CONS (ea,el) regions))) /\
          (~(cfg = word 0)
           ==> ALL (nonoverlapping (cfg,s2n_config_size))
                (CONS (word_sub stackpointer (word(sk + 4368)),sk + 4368)
                 (CONS (tlsb,libs2n_tls_size)
                  (CONS (conn,s2n_connection_size)
                   (CONS (odata,val osize)
                    (CONS (ip,s2n_crypto_parameters_size)
                     (CONS (io,iol)
                      (CONS (eloc,4)
                       (CONS (blocked,4)
                        (CONS (ka,kl)
                         (CONS (cs,s2n_cipher_suite_size)
                          (CONS (ra,s2n_record_algorithm_size)
                           (CONS (word(pc + data_s2n_null_cipher),
                                  s2n_cipher_size)
                            (CONS (word_add iodata (word(val irc)),
                                   val(word_sub iwc irc))
                             regions)))))))))))))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_message_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s =
               word TLS_CHANGE_CIPHER_SPEC /\
               read X2 s = blocked /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes8 cfg) s = fflags /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__send_buffer_size_override))) s =
                    ovr) /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_warning_out))) s = word 0 /\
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
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__allocated))) s =
               oalloc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__out__blob__growable))) s = og /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__high_water_mark))) s =
               ohwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__out__alloced))) s = ofl /\
               read (memory :> bytelist(word_add odata (word(val orc)),
                                        val owc - val orc)) s = p /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_out))) s = wbo /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               iodata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               irc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               iwc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__alloced))) s =
               iofl /\
               read (memory :> bytelist(word_add iodata (word(val irc)),
                                        val(word_sub iwc irc))) s = xl /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64 ip) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s =
               word(pc + data_s2n_null_cipher) /\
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
               read (memory :> bytes8(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__aead__fixed_iv_size))) s = fiv /\
               read (memory :> bytes8(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__aead__record_iv_size))) s = riv /\
               read (memory :> bytes8(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__aead__tag_size))) s = tag /\
               read (memory :> bytes64(word_add
                      (word(pc + data_s2n_null_cipher))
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
               read (memory :> bytes(ka,kl)) s = mst /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if iwc = irc then
                  read X0 s = word 0 /\
                  read (memory :> bytes(io,iol)) s = st
                else
                  heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (live h) /\
                  (read X0 s = word 0 /\
                   read (memory :> bytes32 blocked) s = word 0 /\
                   outp(read (memory :> bytes(io,iol)) s) =
                   APPEND (outp st)
                    (APPEND p
                      (if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags
                       then xl
                       else s2n_records_gcc13_O2 rcd nxt sv
                             (s2n_handshake_fragments_gcc13_O2
                               (word TLS_CHANGE_CIPHER_SPEC) F (word 0)
                               (s2n_handshake_chunks_gcc13_O2 mx xl
                                 (LENGTH xl) 0)))) /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__read_cursor))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__write_cursor))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__high_water_mark))) s =
                   word(s2n_message_hwm_gcc13_O2
                         (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags)
                         rcd nxt sv (word TLS_CHANGE_CIPHER_SPEC) mx xl
                         (val owc) (val ohwm)) /\
                   s2n_message_hwm_gcc13_O2
                    (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags)
                    rcd nxt sv (word TLS_CHANGE_CIPHER_SPEC) mx xl
                    (val owc) (val ohwm) <= val osize /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__handshake__io__alloced))) s =
                   (if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags
                    then iofl else word_or iofl (word 4)) /\
                   read (memory :> bytes32(word_add conn
                     (word s2n_connection__handshake__io__read_cursor))) s =
                   iwc /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__reader_warning_out))) s =
                   word 0 /\
                   read (memory :> bytes32 conn) s = cfl /\
                   read (memory :> bytes64(word_add conn
                          (word s2n_connection__wire_bytes_out))) s =
                   word_add wbo
                    (word(LENGTH p +
                          LENGTH(if bit 2 cfl \/
                                    ~(cfg = word 0) /\ bit 1 fflags
                                 then xl
                                 else s2n_records_gcc13_O2 rcd nxt sv
                                       (s2n_handshake_fragments_gcc13_O2
                                         (word TLS_CHANGE_CIPHER_SPEC) F
                                         (word 0)
                                         (s2n_handshake_chunks_gcc13_O2 mx
                                           xl (LENGTH xl) 0))))) /\
                   read (memory :> bytes(sa,sl)) s =
                   (if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags
                    then sv
                    else s2n_record_state_gcc13_O2 nxt sv
                          (s2n_handshake_fragments_gcc13_O2
                            (word TLS_CHANGE_CIPHER_SPEC) F (word 0)
                            (s2n_handshake_chunks_gcc13_O2 mx xl
                              (LENGTH xl) 0))) /\
                   read (memory :> bytes(word_add conn (word 4),1748)) s =
                   cv1 /\
                   (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                         aead_frame aeadv blkv cipv ko mst {actx} {} {} m' /\
                         aeadv m' actx = aeadv mst actx) \/
                   read X0 s = word 0xffffffff /\
                   ?m. outp(read (memory :> bytes(io,iol)) s) =
                       APPEND (outp st)
                        (SUB_LIST(0,m)
                          (APPEND p
                            (if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags
                             then xl
                             else s2n_records_gcc13_O2 rcd nxt sv
                                   (s2n_handshake_fragments_gcc13_O2
                                     (word TLS_CHANGE_CIPHER_SPEC) F (word 0)
                                     (s2n_handshake_chunks_gcc13_O2 mx xl
                                       (LENGTH xl) 0))))))) /\
               inp(read (memory :> bytes(io,iol)) s) = inp st)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 4368)),sk + 4368);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 4368)),sk + 4368);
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
                             (word s2n_connection__handshake__io__alloced),1);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__wire_bytes_out),8);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(odata,val osize);
                            memory :> bytes(word_add odata (word(val owc)),
                                            val(word_sub iwc irc));
                            memory :> bytes(sa,sl);
                            memory :> bytes(ka,kl)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () =
  if frees S2N_HMH_INNER_STMT <> []
  then failwith "S2N_HMH_INNER_STMT: free variables";;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMH_INNER = prove
 (S2N_HMH_INNER_STMT,
  S2N_HMH_INTRO_TAC THEN
  (* A NULL connection: the error report *)
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    S2N_HMH_PREP_TAC THEN
    S2N_HMH_DRIVE_TAC `iodata:int64` S2N_HMH_LOOPCALL_TAC THEN
    S2N_HMH_FINAL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(conn:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  REWRITE_TAC[ASSUME `~(conn:int64 = word 0)`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_HMH_FIELDS_TAC
   [`(word pc:int64),libs2n_size`;
    `(word(pc + libs2n_data):int64),libs2n_data_size`;
    `(tlsb:int64),libs2n_tls_size`; `(ea:int64),(el:num)`;
    `(ka:int64),(kl:num)`; `(conn:int64),s2n_connection_size`;
    `(odata:int64),val(osize:int32)`; `(io:int64),(iol:num)`;
    `(eloc:int64),4`; `(blocked:int64),4`;
    `(cs:int64),s2n_cipher_suite_size`;
    `(ra:int64),s2n_record_algorithm_size`;
    `(word(pc + data_s2n_null_cipher):int64),s2n_cipher_size`;
    `(word_add iodata (word(val(irc:int32))):int64),
      val(word_sub (iwc:int32) irc)`;
    `(word_sub (stackpointer:int64) (word sk):int64),sk + 4368`] THEN
  S2N_HMH_REGIONS_TAC THEN
  (* Nothing to send *)
  ASM_CASES_TAC `iwc:int32 = irc` THENL
   [REWRITE_TAC[EQT_INTRO(ASSUME `iwc:int32 = irc`)] THEN
    S2N_HMH_PREP_TAC THEN
    S2N_HMH_DRIVE_TAC `iodata:int64` S2N_HMH_LOOPCALL_TAC THEN
    S2N_HMH_FINAL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(iwc:int32 = irc)`] THEN
  SUBGOAL_THEN `~(word_sub (iwc:int32) irc = word 0) /\
                ~(word_add conn (word 1872):int64 = word 0) /\
                ~(val(iwc:int32) < val(irc:int32) + val(word_sub iwc irc)) /\
                ~(val(iwc:int32) < val(word_sub iwc irc))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[WORD_SUB_EQ_0];
      MATCH_MP_TAC S2N_HMH_NONZERO_OFFSET THEN EXISTS_TAC `4280` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
      UNDISCH_TAC `val(irc:int32) <= val(iwc:int32)` THEN ARITH_TAC;
      ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
      UNDISCH_TAC `val(irc:int32) <= val(iwc:int32)` THEN ARITH_TAC];
    ALL_TAC] THEN
  (* The configuration NULL or not, then QUIC or not *)
  ASM_CASES_TAC `cfg:int64 = word 0` THENL
   [REWRITE_TAC[ASSUME `cfg:int64 = word 0`] THEN
    S2N_HMH_SEND_TAC `bit 2 (cfl:int32)`;
    REWRITE_TAC[ASSUME `~(cfg:int64 = word 0)`] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(cfg:int64 = word 0)`)) THEN
    REWRITE_TAC[ASSUME `~(cfg:int64 = word 0)`] THEN STRIP_TAC THEN
    MAP_EVERY (fun x -> s2n_rwh_field_fact_gen `ip:int64` x
                          `(cfg:int64),s2n_config_size`)
     [`(sa:int64),8`; `(ivp:int64),12`;
      `(word_add (keyp:int64) (word 8):int64),8`] THEN
    S2N_HMH_SEND_TAC `bit 2 (cfl:int32) \/ bit 1 (fflags:byte)`]);;

(* ========================================================================= *)
(* The theorem of the statement: S2N_HMH_INNER for sk + n in place of sk.    *)
(* The premises of the statement give those of S2N_HMH_INNER (the allocator  *)
(* contracts for the window sk + n by S2N_ALW_MALLOC_WIDE and                *)
(* S2N_ALW_FREE_WIDE, and 128 + n <= (sk + n) + 4272), and its conclusion is *)
(* the conclusion of the statement.                                          *)
(* ========================================================================= *)

let S2N_HMH_DERIVE_TAC inner =
  let vs,_ = strip_forall S2N_HMH_INNER_STMT in
  let args = map (fun v ->
    if fst(dest_var v) = "sk" then `sk + n` else v) vs in
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL args inner) THEN
  MATCH_MP_TAC(TAUT `(a' ==> a) ==> (a ==> c) ==> (a' ==> c)`) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(fun th ->
           ACCEPT_TAC(SPEC `n:num` (MATCH_MP S2N_ALW_MALLOC_WIDE th)));
         FIRST_ASSUM(fun th ->
           ACCEPT_TAC(SPEC `n:num` (MATCH_MP S2N_ALW_FREE_WIDE th)));
         ARITH_TAC];;

let S2N_HANDSHAKE_MESSAGE_SEND_CCS_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HANDSHAKE_MESSAGE_SEND_CCS_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_HMH_DERIVE_TAC S2N_HMH_INNER);;
