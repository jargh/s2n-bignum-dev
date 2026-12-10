(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_shutdown_spec.ml: the error reports for NULL  *)
(* arguments, s2n_shutdown_send (by S2N_SD_SEND, a corollary of its theorem  *)
(* with its failures merged and, on success, the AEAD context of the peer    *)
(* kept in AWS-LC's region), the tests that close the connection without     *)
(* waiting (s2n_atomic_flag_test, the 16-bit load of the pending alerts,     *)
(* s2n_handshake_is_complete, the QUIC flag and the delay) and               *)
(* s2n_connection_set_closed, and the loop, by S2N_SD_LOOP: a lemma from the *)
(* head of the loop, by induction on the list of the whole records still to *)
(* read. Its base case reads the incomplete tail (S2N_SD_READ_TAIL, a        *)
(* corollary of the theorem of s2n_read_full_record whose result is then     *)
(* -1); its step reads the first record (S2N_SD_READ_REC: the result is -1,  *)
(* or 0 with the input left after the record and the state of the           *)
(* connection after it), then for an alert s2n_process_alert_fragment, then  *)
(* s2n_record_wipe, and at the head again the induction hypothesis (or the   *)
(* exit when close_notify_received is set). The fields of the connection     *)
(* that s2n_read_full_record keeps unchanged as parts of its regions cr0 to  *)
(* cr9 are recovered from those regions (S2N_SD_RELS_TAC at the head and     *)
(* S2N_SD_FIELDS_TAC after the read); the hypothesis is applied with the     *)
(* fields that the iteration may change given by their reads at the head.    *)
(* The lemma and the calls of s2n_read_full_record take the contract         *)
(* s2n_blinding_contract_gcc13_O2 of the error blinding, the contracts of    *)
(* the library functions that it calls and the facts that their              *)
(* preconditions need, as the statement of s2n_read_full_record_spec.ml      *)
(* does: the high water mark ihwm of in is one of the fields that the        *)
(* iteration changes (it is 0 at the head of the next one, as                *)
(* s2n_record_wipe clears in), the configuration with its clock callback is  *)
(* kept, and the region (sa,sl), which only the earlier contract needed, is  *)
(* no longer a variable of the lemma.                                        *)
(* For the call of s2n_shutdown_send the facts that the contract of          *)
(* s2n_record_writev gives about the fields of the writing side in the       *)
(* crypto parameters are those of s2n_record_write_helpers.ml, and the       *)
(* region of AWS-LC after the call, with the AEAD context of the peer as it  *)
(* was, is the one at which the loop is started.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_shutdown_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SHUTDOWN_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_shutdown"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the weakening of a postcondition, the records of an appended list *)
(* of fragments, sublists, and the two bytes of the pending alerts as one   *)
(* 16-bit load.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_POST_MONO = prove
 (`!(step:A->A->bool) (P:A->bool) (C:A->A->bool) (Q:A->bool) (Q':A->bool).
     (!x. Q x ==> Q' x) ==> ensures step P Q C ==> ensures step P Q' C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[]);;

let S2N_SD_RECORDS_APPEND = prove
 (`!rcd nxt (l1:(byte#byte list)list) l2 sv.
     s2n_records_gcc13_O2 rcd nxt sv (APPEND l1 l2) =
     APPEND (s2n_records_gcc13_O2 rcd nxt sv l1)
            (s2n_records_gcc13_O2 rcd nxt
              (s2n_record_state_gcc13_O2 nxt sv l1) l2)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; s2n_records_gcc13_O2; s2n_record_state_gcc13_O2] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`h:byte#byte list`,`h:byte#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[APPEND; s2n_records_gcc13_O2; s2n_record_state_gcc13_O2;
                  APPEND_ASSOC]);;

let S2N_SD_SUB_LIST_APPEND_LEN = prove
 (`!(l:A list) r. SUB_LIST(0,LENGTH l) (APPEND l r) = l`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; SUB_LIST_CLAUSES]);;

let S2N_SD_BYTES16 = prove
 (`!(a:int64) (x:byte) (y:byte) s.
     read (memory :> bytes8 a) s = x /\
     read (memory :> bytes8 (word_add a (word 1))) s = y
     ==> read (memory :> bytes16 a) s = word_join y x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_SD_JOIN0 = prove
 (`(!(x:byte) (y:byte).
       word_zx(word_zx(word_join y x:int16):int32):int64 = word 0 <=>
       x = word 0 /\ y = word 0) /\
   (!(x:byte) (y:byte).
       word_zx(word_join y x:int16):int64 = word 0 <=>
       x = word 0 /\ y = word 0) /\
   (!(x:byte) (y:byte).
       word_zx(word_join y x:int16):int32 = word 0 <=>
       x = word 0 /\ y = word 0)`,
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;


(* ------------------------------------------------------------------------- *)
(* s2n_shutdown_send for a connection and a status that are not NULL, with a *)
(* send callback, with its failures merged into one outcome: the result is  *)
(* -1 after some prefix of the bytes due has been sent. On success AWS-LC's  *)
(* region has changed only at the AEAD context actx of the writing side: the *)
(* context pactx of the peer (another one, which holds the algorithm pa and  *)
(* the key pk in the region before) holds them still.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_SEND_POST =
 `\s. read PC s = (returnaddress:int64) /\
      read (memory :> bytes32(word_add (conn:int64)
             (word s2n_connection__write_closed))) s = word 1 /\
      (read X0 s = word 0 /\
       read (memory :> bytes32 conn) s = (cfl:int32) /\
       read (memory :> bytes(word_add conn (word 4),1748)) s =
       (cv1:num) /\
       (outp:num->byte list)(read (memory :> bytes(io:int64,iol:num)) s) =
       APPEND (outp (st:num))
        (APPEND (p:byte list)
          (s2n_records_gcc13_O2 (rcd:num->byte->byte list->byte list)
            (nxt:num->byte->byte list->num) (sv:num)
            (s2n_shutdown_send_fragments_gcc13_O2
              (bit 2 cfl \/ bit 1 (fflags:byte)) (ear:int32) (asent:byte)
              (wrn:byte) (w:byte) (r:byte)))) /\
       (?am2. read (memory :> bytes(ka:int64,kl:num)) s = am2 /\
              (aeadv:num->int64->(num#byte list)option) am2 (pactx:int64) =
              SOME(pa:num,pk:byte list)) \/
       read X0 s = word 0xffffffff /\
       (?m. m <= LENGTH p +
                 LENGTH(s2n_records_gcc13_O2 rcd nxt sv
                         (s2n_shutdown_send_fragments_gcc13_O2
                           (bit 2 cfl \/ bit 1 fflags) ear asent wrn w r)) /\
            outp(read (memory :> bytes(io,iol)) s) =
            APPEND (outp st)
             (SUB_LIST(0,m)
               (APPEND p
                 (s2n_records_gcc13_O2 rcd nxt sv
                   (s2n_shutdown_send_fragments_gcc13_O2
                     (bit 2 cfl \/ bit 1 fflags) ear asent wrn w r))))))`;;

let S2N_SD_SEND_STMT =
  let vs,bod =
    strip_forall S2N_SHUTDOWN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let hyp,ens = dest_imp bod in
  let hyp' = list_mk_conj [hyp; `~(conn:int64 = word 0)`;
                           `~(blocked:int64 = word 0)`;
                           `~(sendf:int64 = word 0)`;
                           `~(pactx:int64 = actx)`;
                           `(aeadv:num->int64->(num#byte list)option) mst
                             pactx = SOME(pa:num,pk:byte list)`] in
  let f,args = strip_comb ens in
  let ens' = list_mk_comb(f,[el 0 args; el 1 args; S2N_SD_SEND_POST;
                             el 3 args]) in
  list_mk_forall(vs @ [`pactx:int64`; `pa:num`; `pk:byte list`],
                 mk_imp(hyp',ens'));;

let () = if frees S2N_SD_SEND_STMT <> [] then failwith "S2N_SD_SEND_STMT";;

(* The context pactx of the peer, which is not the context actx of the      *)
(* writing side, keeps its algorithm and key through the change of the      *)
(* region.                                                                  *)

let S2N_SD_AEAD_KEEP_TAC =
  FIRST_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const("aead_frame",_),_) ->
        MP_TAC(CONJUNCT1(SPEC `pactx:int64` (MATCH_MP AEAD_FRAME_OTHER th)))
    | _ -> failwith "S2N_SD_AEAD_KEEP_TAC") THEN
  ASM_REWRITE_TAC[IN_SING];;

let S2N_SD_SEND = prove
 (S2N_SD_SEND_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (SPEC_ALL S2N_SHUTDOWN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) o
    CONJUNCT1) THEN
  MATCH_MP_TAC S2N_SD_POST_MONO THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  X_GEN_TAC `s:armstate` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST
   [DISJ1_TAC THEN EXISTS_TAC `m':num` THEN REWRITE_TAC[] THEN
    S2N_SD_AEAD_KEEP_TAC THEN NO_TAC;
    DISJ2_TAC THEN
    TRY(EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    W(fun (asl,w) ->
      let _,bod = dest_exists w in
      let x = rand(rand(lhand(rand bod))) in
      EXISTS_TAC (mk_binop `(+):num->num->num` `LENGTH(p:byte list)`
                   (mk_comb(`LENGTH:byte list->num`,x)))) THEN
    REWRITE_TAC[s2n_shutdown_send_fragments_gcc13_O2; S2N_SD_RECORDS_APPEND;
                LENGTH_APPEND] THEN
    (CONJ_TAC THENL [ARITH_TAC; ALL_TAC]) THEN
    AP_TERM_TAC THEN REWRITE_TAC[APPEND_ASSOC; GSYM LENGTH_APPEND] THEN
    REWRITE_TAC[S2N_SD_SUB_LIST_APPEND_LEN]]);;

(* ------------------------------------------------------------------------- *)
(* Lists: the stream after a whole record at its front.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_SUB_LIST_APPEND_RIGHT = prove
 (`!(l1:A list) l2 i n.
     SUB_LIST(LENGTH l1 + i,n) (APPEND l1 l2) = SUB_LIST(i,n) l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_SD_SUB_LIST_APPEND_LEN0 = prove
 (`!(l1:A list) l2 n. SUB_LIST(LENGTH l1,n) (APPEND l1 l2) = SUB_LIST(0,n) l2`,
  MESON_TAC[S2N_SD_SUB_LIST_APPEND_RIGHT; ADD_CLAUSES]);;

let S2N_SD_REST = prove
 (`!(hb:A list) ub l r rest m.
     APPEND hb (APPEND ub l) = APPEND r rest /\
     LENGTH hb + LENGTH ub + m = LENGTH r /\ m <= LENGTH l
     ==> SUB_LIST(m,LENGTH l - m) l = rest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(rest:A list) = LENGTH(l:A list) - m` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `LENGTH:A list->num`) THEN
    REWRITE_TAC[LENGTH_APPEND] THEN
    MAP_EVERY UNDISCH_TAC
     [`LENGTH(hb:A list) + LENGTH(ub:A list) + m = LENGTH(r:A list)`;
      `m <= LENGTH(l:A list)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o AP_TERM
   `SUB_LIST(LENGTH(r:A list),LENGTH(l:A list) - m):A list->A list` o
   check (fun th ->
     is_eq(concl th) && is_comb(rand(concl th)) &&
     can (find_term ((=) `rest:A list`)) (rand(concl th)))) THEN
  REWRITE_TAC[S2N_SD_SUB_LIST_APPEND_LEN0] THEN
  FIRST_ASSUM(fun th ->
    if concl th =
       `LENGTH(hb:A list) + LENGTH(ub:A list) + m = LENGTH(r:A list)`
    then REWRITE_TAC[GSYM th] else NO_TAC) THEN
  REWRITE_TAC[S2N_SD_SUB_LIST_APPEND_RIGHT] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `LENGTH(rest:A list) = LENGTH(l:A list) - m`)) THEN
  REWRITE_TAC[SUB_LIST_LENGTH]);;

(* The header and the record of tls_record (common/tls13.ml) *)

let S2N_SD_TLS_RECORD = prove
 (`!(t:byte) v (f:byte list).
     LENGTH f < 2 EXP 16
     ==> tls_record(t,v,f) =
         APPEND (CONS t (APPEND (tls_u16 v) (tls_u16(word(LENGTH f)))))
                f /\
         val(word(LENGTH f):int16) = LENGTH f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(f:byte list)):int16) = LENGTH f`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[tls_record; tls_vector; tls_u16; APPEND; APPEND_ASSOC]]);;

let S2N_SD_HEADER5 = prove
 (`!(h:byte list) f rest.
     LENGTH h = 5 ==> SUB_LIST(0,5) (APPEND (APPEND h f) rest) = h`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM APPEND_ASSOC] THEN
  MP_TAC(ISPECL [`h:byte list`; `APPEND (f:byte list) rest`;
                 `LENGTH(h:byte list)`] SUB_LIST_APPEND_LEFT) THEN
  REWRITE_TAC[LE_REFL; SUB_LIST_LENGTH]);;

let S2N_SD_LENGTH_HEADER = prove
 (`!(t:byte) v len.
     LENGTH(CONS t (APPEND (tls_u16 v) (tls_u16 len))) = 5`,
  REWRITE_TAC[LENGTH; LENGTH_APPEND; LENGTH_TLS_U16] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_read_full_record when in_status is not 1: on a stream that does not   *)
(* hold a whole record (S2N_SD_READ_TAIL) the result is -1; on a stream     *)
(* that starts with the whole record of the header                           *)
(* CONS t (APPEND (tls_u16 v) (tls_u16 len)) and the fragment f, followed by *)
(* rest, with an AEAD cipher, recv_buffering off and the bytes buffered not  *)
(* beyond the record (S2N_SD_READ_REC), the result is -1 or 0, and on        *)
(* success the input left is rest and the state of the connection is that   *)
(* after the record. Both consume m bytes of the input of the callback.     *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_RFR_PARTS =
  let vs,bod =
    strip_forall S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let hyp,ens = dest_imp bod in
  let f,args = strip_comb ens in
  let fr = el 3 args in
  let cd = find_term is_cond fr in
  let _,(_,fre) = dest_cond cd in
  let fr' = subst [fre,cd] fr in
  vs,hyp,f,args,fr';;

let S2N_SD_READ_TAIL_POST =
 `\s. read PC s = (returnaddress:int64) /\ read X0 s = word 0xffffffff /\
      ?m. m <= LENGTH((inp:num->byte list) (st:num)) /\
          inp(read (memory :> bytes(io:int64,iol:num)) s) =
          SUB_LIST(m,LENGTH(inp st) - m) (inp st)`;;

let S2N_SD_READ_TAIL_STMT =
  let vs,hyp,f,args,fr' = S2N_SD_RFR_PARTS in
  let hyp' = list_mk_conj
   [hyp; `~(isv:int32 = word 1)`; `LENGTH(hb:byte list) = val(hwc:int32)`;
    `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`;
    `LENGTH(APPEND (hb:byte list) (APPEND ub ((inp:num->byte list) st))) <
     5 + val(len:int16)`] in
  let ens' = list_mk_comb(f,[el 0 args; el 1 args; S2N_SD_READ_TAIL_POST;
                             fr']) in
  list_mk_forall(vs,mk_imp(hyp',ens'));;

let () = if frees S2N_SD_READ_TAIL_STMT <> []
         then failwith "S2N_SD_READ_TAIL_STMT";;

let S2N_SD_READ_TAIL = prove
 (S2N_SD_READ_TAIL_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (SPEC_ALL S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) o
    CONJUNCT1) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_SD_POST_MONO THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  (SUBGOAL_THEN
    `val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m <
     5 + val(len:int16)`
   ASSUME_TAC THENL
   [UNDISCH_TAC
     `LENGTH(APPEND (hb:byte list) (APPEND ub ((inp:num->byte list) st))) <
      5 + val(len:int16)` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN
    UNDISCH_TAC `m <= LENGTH((inp:num->byte list) st)` THEN ARITH_TAC;
    ALL_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]);;

let S2N_SD_READ_REC_POST =
 `\s. read PC s = (returnaddress:int64) /\
      read (memory :> bytes32 (ssl2:int64)) s = word 0 /\
      ?m. m <= LENGTH((inp:num->byte list) (st:num)) /\
          inp(read (memory :> bytes(io:int64,iol:num)) s) =
          SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
          (read X0 s = word 0xffffffff \/
           read X0 s = word 0 /\
           SUB_LIST(m,LENGTH(inp st) - m) (inp st) = (rest:byte list) /\
           val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m =
           5 + val(len:int16) /\
           ?ty cn am'.
             read (memory :> bytes8 (rt:int64)) s = ty /\
             LENGTH(cn:byte list) <= val len /\
             read (memory :> bytes32(word_add (conn:int64)
                    (word s2n_connection__in__read_cursor))) s = word 0 /\
             read (memory :> bytes32(word_add conn
                    (word s2n_connection__in__write_cursor))) s =
             word(LENGTH cn) /\
             read (memory :> bytelist(word_add (bdata:int64)
                    (word((val brc + 5) - val hwc)),LENGTH cn)) s = cn /\
             (aeadv:num->int64->(num#byte list)option) am' (actx:int64) =
             SOME(a:num,k:byte list) /\
             read (memory :> bytes(ka:int64,kl:num)) s = am' /\
             tls_num (seq:byte list) + 1 < 2 EXP 64 /\
             read (memory :> bytelist(seqp:int64,8)) s =
             tls_uint 8 (tls_num seq + 1) /\
             read (memory :> bytes32(word_add conn
                    (word s2n_connection__in_status))) s = word 1 /\
             read (memory :> bytes32(word_add conn
               (word s2n_connection__header_in__read_cursor))) s = word 0 /\
             read (memory :> bytes32(word_add conn
               (word s2n_connection__header_in__write_cursor))) s = word 5 /\
             read (memory :> bytes32(word_add conn
              (word s2n_connection__header_in__high_water_mark))) s =
             word 5 /\
             read (memory :> bytes32(word_add conn
               (word s2n_connection__buffer_in__read_cursor))) s =
             word((val brc + 5) - val hwc + val len) /\
             read (memory :> bytes32(word_add conn
               (word s2n_connection__buffer_in__write_cursor))) s =
             word(val bwc + m) /\
             read (memory :> bytes32(word_add conn
              (word s2n_connection__buffer_in__high_water_mark))) s =
             word(MAX (val(bhwm:int32)) (val bwc + m)) /\
             read (memory :> bytes8(word_add conn
                    (word s2n_connection__buffer_in__alloced))) s =
             word_or (bfl:byte) (word 4) /\
             read (memory :> bytes64(word_add conn
                    (word s2n_connection__wire_bytes_in))) s =
             word_add (wb:int64) (word m) /\
             read (memory :> bytes32(word_add conn
                    (word s2n_connection__read_closed))) s = (rcl:int32) /\
             read (memory :> bytes64(word_add conn
                    (word s2n_connection__in))) s =
             word_add bdata (word((val brc + 5) - val hwc)) /\
             read (memory :> bytes32(word_add conn
                    (word s2n_connection__in__blob__size))) s =
             word_zx len /\
             read (memory :> bytes32(word_add conn
               (word s2n_connection__in__high_water_mark))) s =
             word_zx len /\
             read (memory :> bytes8(word_add conn
                    (word s2n_connection__in__tainted))) s = word 4 /\
             read (memory :> bytes64(word_add conn
                    (word s2n_connection__client))) s = (cp:int64) /\
             read (memory :> bytes64(word_add conn
                    (word s2n_connection__server))) s = (spp:int64) /\
             read (memory :> bytes(conn,576)) s = (cr0:num) /\
             read (memory :> bytes(word_add conn (word 592),1032)) s =
             (cr1:num) /\
             read (memory :> bytes(word_add conn (word 1629),27)) s =
             (cr2:num) /\
             read (memory :> bytes(word_add conn (word 1668),28)) s =
             (cr3:num) /\
             read (memory :> bytes(word_add conn (word 1709),3)) s =
             (cr4:num) /\
             read (memory :> bytes(word_add conn (word 1752),40)) s =
             (cr5:num) /\
             read (memory :> bytes(word_add conn (word 1796),300)) s =
             (cr6:num) /\
             read (memory :> bytes(word_add conn (word 2104),16)) s =
             (cr7:num) /\
             read (memory :> bytes(word_add conn (word 2124),1461)) s =
             (cr8:num) /\
             read (memory :> bytes(word_add conn (word 3587),693)) s =
             (cr9:num))`;;

let S2N_SD_READ_REC_STMT =
  let vs,hyp,f,args,fr' = S2N_SD_RFR_PARTS in
  let hyp' = list_mk_conj
   [hyp; `~(isv:int32 = word 1)`;
    `~((c:int64) = word(pc + data_s2n_null_cipher))`;
    `LENGTH(hb:byte list) = val(hwc:int32)`;
    `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`;
    `~bit 21 (cfl:int32)`;
    `LENGTH(hb:byte list) + LENGTH(ub:byte list) <= 5 + val(len:int16)`;
    `LENGTH(f:byte list) = val(len:int16)`;
    `APPEND (hb:byte list) (APPEND ub ((inp:num->byte list) st)) =
     APPEND (APPEND (CONS (t:byte) (APPEND (tls_u16 v) (tls_u16 len))) f)
            rest`] in
  let ens' = list_mk_comb(f,[el 0 args; el 1 args; S2N_SD_READ_REC_POST;
                             fr']) in
  list_mk_forall(vs @ [`f:byte list`; `rest:byte list`],mk_imp(hyp',ens'));;

let () = if frees S2N_SD_READ_REC_STMT <> []
         then failwith "S2N_SD_READ_REC_STMT";;

let S2N_SD_UNPAD_LENGTH = prove
 (`!(pt:byte list) cn ty np.
     tls_unpad 0 (REVERSE pt) = SOME(cn,ty,np) ==> LENGTH cn < LENGTH pt`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TLS_UNPAD] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
  REWRITE_TAC[LENGTH_REVERSE; LENGTH_APPEND; LENGTH; LENGTH_REPLICATE] THEN
  ARITH_TAC);;

(* The number n of bytes of the stream that are there when the record is   *)
(* complete: exactly the record (recv_buffering off, and the bytes buffered *)
(* do not go beyond the record)                                             *)

let S2N_SD_EXACT_TAC =
  SUBGOAL_THEN
   `val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m =
    5 + val(len:int16)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `m = 0` THENL
     [MAP_EVERY UNDISCH_TAC
       [`LENGTH(hb:byte list) + LENGTH(ub:byte list) <= 5 + val(len:int16)`;
        `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m <
           5 + val(len:int16))`] THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
        (lhand(concl th) = `~(m = 0)` ||
         is_conj(lhand(concl th)) &&
         rand(lhand(concl th)) = `~(m = 0)`))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC];;

let S2N_SD_READ_REC = prove
 (S2N_SD_READ_REC_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (SPEC_ALL S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) o
    CONJUNCT1) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_SD_POST_MONO THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  REPEAT(COND_CASES_TAC THENL
          [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  STRIP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match strip_comb(concl th) with
      (Const("s2n_read_full_record_open_gcc13_O2",_),_) -> true
    | _ -> false)) THEN
  ASM_REWRITE_TAC[s2n_read_full_record_open_gcc13_O2] THEN STRIP_TAC THEN
  S2N_SD_EXACT_TAC THEN
  SUBGOAL_THEN
   `SUB_LIST(m,LENGTH((inp:num->byte list) st) - m) (inp st) = rest`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SD_REST THEN
    MAP_EVERY EXISTS_TAC
     [`hb:byte list`; `ub:byte list`;
      `APPEND (CONS (t:byte) (APPEND (tls_u16 v) (tls_u16 len))) f`] THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; S2N_SD_LENGTH_HEADER] THEN
    UNDISCH_TAC
     `val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m =
      5 + val(len:int16)` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THENL
   [REPEAT(COND_CASES_TAC THENL
            [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
    COND_CASES_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`ty:byte`; `cn:byte list`; `am':num`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_SD_UNPAD_LENGTH) THEN
    UNDISCH_TAC `LENGTH(pt:byte list) = val(len:int16) - 16` THEN
    ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`t:byte`; `pt:byte list`; `am':num`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `LENGTH(pt:byte list) = val(len:int16) - 16` THEN
    ARITH_TAC]);;

let S2N_SD_FRAME_NONZERO = prove
 (`!sp:int64 k. 4400 <= val sp /\ k < 80
                ==> ~(word_add (word_sub sp (word 80)) (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD_SUB_CASES; VAL_WORD;
              DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `4400 <= x ==> 80 <= x`] THEN
  SUBGOAL_THEN `k MOD 18446744073709551616 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(sp:int64) - 80 + k) MOD 18446744073709551616 = val sp - 80 + k`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_SD_NONZERO_TAC k =
  let th = SPECL [`stackpointer:int64`; mk_small_numeral k]
                 (REWRITE_RULE[IMP_CONJ] S2N_SD_FRAME_NONZERO) in
  let th' = MP th (ASSUME `4400 <= val(stackpointer:int64)`) in
  ASSUME_TAC(MP (CONV_RULE(LAND_CONV NUM_REDUCE_CONV) th') TRUTH);;

(* The length of a list read from memory, from the fact read ... s = l       *)

let S2N_SD_LENGTH_TAC v =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && rand c = v && is_comb(lhand c) &&
       can (find_term (fun t -> try fst(dest_const t) = "bytelist"
                                with Failure _ -> false)) (lhand c)
    then ASSUME_TAC(CONJUNCT1(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th))
    else failwith "S2N_SD_LENGTH_TAC");;

(* ------------------------------------------------------------------------- *)
(* Fields from the regions of the connection that s2n_read_full_record keeps *)
(* (its regions cr0 to cr9): a field read inside a region read, as a         *)
(* function of the region's contents. S2N_SD_RELS_TAC states, at the head of *)
(* the loop, how the values of the fields depend on the contents of their    *)
(* regions; S2N_SD_FIELDS_TAC restores the facts about the fields from the   *)
(* facts about the regions after s2n_read_full_record.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_SUBBYTES = prove
 (`!(a:int64) n k l s.
     k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         (read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_SD_SUBFIELD = prove
 (`!(a:int64) n k s.
     (k + 8 <= n
      ==> read (memory :> bytes64(word_add a (word k))) s =
          word((read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD
               2 EXP (8 * 8))) /\
     (k + 4 <= n
      ==> read (memory :> bytes32(word_add a (word k))) s =
          word((read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD
               2 EXP (8 * 4))) /\
     (k + 1 <= n
      ==> read (memory :> bytes8(word_add a (word k))) s =
          word((read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD
               2 EXP (8 * 1)))`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; READ_COMPONENT_COMPOSE; asword;
              through; read] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_SIMP_TAC[S2N_SD_SUBBYTES]);;

(* The fields: the offset b and the length n of their region (b = 0 for    *)
(* conn itself), their offset a in the connection and their size          *)

let s2n_sd_fields =
 [0,576,0,4; 0,576,0,1; 0,576,8,8; 0,576,56,8; 0,576,72,8; 0,576,92,4;
  0,576,160,1; 0,576,161,1; 0,576,162,1; 0,576,163,1; 0,576,165,1;
  0,576,168,8;
  592,1032,1616,1; 592,1032,1620,4;
  1629,27,1632,8; 1629,27,1640,4;
  1668,28,1668,1; 1668,28,1672,8; 1668,28,1680,4;
  1796,300,1816,8; 1796,300,1824,4; 1796,300,1840,4; 1796,300,1844,4;
  1796,300,1848,4; 1796,300,1852,1; 1796,300,1864,4; 1796,300,2028,4;
  1796,300,2032,4; 1796,300,2060,4;
  3587,693,4120,4];;

(* The theorem: the field (b,n,a,size) at the state s as a function of its *)
(* region                                                                  *)

let s2n_sd_field_th s (b,n,a,sz) =
  let reg = if b = 0 then `conn:int64`
            else mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
                         mk_comb(`word:num->int64`,mk_small_numeral b)) in
  let th = SPECL [reg; mk_small_numeral n; mk_small_numeral(a - b); s]
                 S2N_SD_SUBFIELD in
  let idx = assoc sz [8,0; 4,1; 1,2] in
  let th1 = el idx (CONJUNCTS th) in
  let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
  let th3 = CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV
             (REWR_CONV(GSYM WORD_ADD_ASSOC) ORELSEC ALL_CONV))) th2 in
  CONV_RULE(LAND_CONV(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
                                   WORD_ADD_0] THENC
                      DEPTH_CONV NUM_ADD_CONV) THENC
            RAND_CONV(DEPTH_CONV NUM_RED_CONV)) th3;;

(* At s: the relations (pure facts) between the values of the fields and   *)
(* the contents of their regions                                           *)

let S2N_SD_RELS_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let one f =
      let th = s2n_sd_field_th s f in
      let l = lhand(concl th) in
      try
        let fth = snd(find (fun (_,t) -> is_eq(concl t) && lhand(concl t) = l)
                           asl) in
        let th' = TRANS (SYM fth) th in
        let th'' = REWRITE_RULE(map snd (filter (fun (_,t) ->
                     is_eq(concl t) &&
                     can (find_term (fun x -> is_const x &&
                       fst(dest_const x) = "bytes")) (lhand(concl t)))
                     asl)) th' in
        ASSUME_TAC(SYM th'')
      with Failure _ -> ALL_TAC in
    MAP_EVERY one s2n_sd_fields);;

(* At s: the facts about the fields, from the facts about their regions and *)
(* the relations                                                            *)

let S2N_SD_FIELDS_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let one f =
      let th = s2n_sd_field_th s f in
      let regth = REWRITE_RULE(map snd (filter (fun (_,t) ->
                     is_eq(concl t) &&
                     can (find_term (fun x -> is_const x &&
                       fst(dest_const x) = "bytes")) (lhand(concl t)))
                     asl)) th in
      let th' = REWRITE_RULE(map snd (filter (fun (_,t) ->
                  is_eq(concl t) &&
                  can (find_term (fun x -> is_const x &&
                    fst(dest_const x) = "MOD")) (lhand(concl t)))
                  asl)) regth in
      if can (find_term (fun x -> is_const x && fst(dest_const x) = "MOD"))
             (rand(concl th'))
      then ALL_TAC else ASSUME_TAC th' in
    MAP_EVERY one s2n_sd_fields);;

(* ------------------------------------------------------------------------- *)
(* Small lemmas for the loop: addresses in a region disjoint from NULL are   *)
(* not NULL, and an empty byte list in memory.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_SD_BYTELIST_0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

(* ------------------------------------------------------------------------- *)
(* Calls in the loop: S2N_SD_NSIM th alist k calls an image function by its  *)
(* theorem th with the arguments named by the variables of th (those not in  *)
(* alist by the variable of the same name); the atomic flag test of          *)
(* close_notify_received with its value at the call.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

let S2N_SD_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_SHUTDOWN_GCC13_O2_EXEC, th);;

let S2N_SD_NSIM th alist k =
  let vs = fst(strip_forall(concl th)) in
  let args = map (fun v ->
    try assoc (fst(dest_var v)) alist
    with Failure _ -> v) vs in
  S2N_SD_SIM th args k;;

let S2N_SD_CNR_TAC k =
  W(fun (asl,w) ->
    let rd = S2N_SD_AT
      `read (memory :> bytes32(word_add conn (word 1864))) s` (k-1) in
    let v = try rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = rd) asl)))
            with Failure _ -> failwith "S2N_SD_CNR_TAC: no value" in
    S2N_SD_SIM S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`word_add conn (word 1864):int64`; v; `pc:num`; `read X30 s`] k);;

(* ------------------------------------------------------------------------- *)
(* The regions of the fields of the peer in prm (the IV at ivp, the MAC     *)
(* state at mac, the sequence number at seqp and the AEAD context pointer   *)
(* at key + 8) are disjoint from each region that prm is disjoint from:     *)
(* S2N_SD_PEER_FACTS_TAC adds those facts (as S2N_RFR_PEER_FACTS_TAC of     *)
(* s2n_read_full_record_proof.ml).                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_NONOVERLAPPING_SUB = prove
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

let S2N_SD_PEER_SUB = prove
 (`!mode (p:int64) a b n (x:int64) k.
     a + n <= s2n_crypto_parameters_size /\
     b + n <= s2n_crypto_parameters_size /\
     nonoverlapping (p,s2n_crypto_parameters_size) (x,k)
     ==> nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode p a b,n) (x,k) /\
         nonoverlapping (x,k) (s2n_record_parse_peer_gcc13_O2 mode p a b,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  MATCH_MP_TAC S2N_SD_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `s2n_crypto_parameters_size:num` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_SD_PEER_ADD = prove
 (`!mode (p:int64) a b c.
     word_add (s2n_record_parse_peer_gcc13_O2 mode p a b) (word c) =
     s2n_record_parse_peer_gcc13_O2 mode p (a + c) (b + c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let S2N_SD_PEER_FACTS_TAC =
  let pp = `prm:int64,952` in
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
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_SD_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      MAP_EVERY (fun rth ->
        let r = rand(concl rth) in
        let th = SPECL [mode; `prm:int64`; a; b; n; fst(dest_pair r);
                        snd(dest_pair r)] S2N_SD_PEER_SUB in
        let th1 = REWRITE_RULE[eqth] th in
        let th2 = MP th1 (CONJ (le a n) (CONJ (le b n) rth)) in
        STRIP_ASSUME_TAC th2) regths in
    MAP_EVERY one fields);;

(* The fields of the peer are disjoint from each other and from the        *)
(* cipher suite pointer at prm (for the facts kept across the writes of    *)
(* s2n_read_full_record to the MAC state and the sequence number)          *)

let S2N_SD_PEER_DISJ = prove
 (`!mode (prm:int64).
     nonoverlapping (prm,952) (word 0,1)
     ==> nonoverlapping (prm,8)
          (s2n_record_parse_peer_gcc13_O2 mode prm 40 472,432) /\
         nonoverlapping (prm,8)
          (s2n_record_parse_peer_gcc13_O2 mode prm 936 944,8) /\
         nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode prm 904 920,12)
          (s2n_record_parse_peer_gcc13_O2 mode prm 40 472,432) /\
         nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode prm 904 920,12)
          (s2n_record_parse_peer_gcc13_O2 mode prm 936 944,8) /\
         nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode prm 16 32,8)
          (s2n_record_parse_peer_gcc13_O2 mode prm 40 472,432) /\
         nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode prm 16 32,8)
          (s2n_record_parse_peer_gcc13_O2 mode prm 936 944,8)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  COND_CASES_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let S2N_SD_PEER_DISJ_TAC =
  W(fun (asl,w) ->
    let peq x =
      snd(find (fun (_,th) ->
        let c = concl th in
        is_eq c && rand c = x &&
        (match strip_comb(lhand c) with
           (Const("s2n_record_parse_peer_gcc13_O2",_),_) -> true
         | _ -> false)) asl) in
    let kth = peq `key:int64` in
    let k8 = CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_SD_PEER_ADD] THENC
                                  DEPTH_CONV NUM_ADD_CONV))
               (AP_THM (AP_TERM `word_add:int64->int64->int64` kth)
                       `word 8:int64`) in
    let mode = el 0 (snd(strip_comb(lhand(concl kth)))) in
    let nz = snd(find (fun (_,th) ->
      concl th = `nonoverlapping (prm:int64,952) (word 0,1)`) asl) in
    let th = MP (SPECL [mode; `prm:int64`] S2N_SD_PEER_DISJ) nz in
    let th' = REWRITE_RULE[peq `mac:int64`; peq `seqp:int64`;
                           peq `ivp:int64`; k8] th in
    STRIP_ASSUME_TAC th');;

(* ------------------------------------------------------------------------- *)
(* The loop (from its head at 566320, with *blocked 1, close_notify_received *)
(* 0, X20 and X21 the addresses of the record type and of isSSLv2 in the    *)
(* frame, X22 that of close_notify_received; the frame at stackpointer - 80 *)
(* holds the saved registers): by induction on the list recs of the whole   *)
(* records still to read, for any state of the connection at the head       *)
(* (the regions cr0 to cr9 are those that s2n_read_full_record keeps).      *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_LOOP_STMT =
 `!recs conn blocked cfl cfb cfg fflags cdel cdata fov ftype beh cb cbl cbv cw
   cwl recvf rctx isv hwc hhwm hfl hb bdata bsize brc bwc bhwm bfl ub idata
   isize ic ifl wb rcl est apv eds mode cpv spv sidlen cov ctype arc awc
   ahwm afl sm htype mn hs12 sm12 ip cp spp prm cs ra c flg ivp mac seqp
   key ivb seq actx decf a k (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (rko:num->R)
   (OPEN:num->byte list->byte list->byte list->byte list->
         (byte list)option)
   am ka kl cr0 cr1 cr2 cr3 cr4 cr5 cr6 cr7 cr8 cr9 tl rst pc
   stackpointer tga errf eloc mmf msf mdf szf fnf xff cpf duf opf nsf rpf
   clk cctx ihwm tlsb ea el ev rio riol inp rintr x29v x30v x19v x20v x21v
   x22v x23v cgf.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(recvf = word 0)
      ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 recvf 256 pc
           tga tlsb ea el ev eloc rctx rio riol inp rintr) /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev eloc 4 cctx cgf /\
     nanosleep_contract nsf ea el ev 4016 /\
     rand_public_bytes_contract rpf ea el ev 3904 ka kl rko /\
     s2n_public_random_contract_gcc13_O2 (word(pc + s2n_public_random)) pc
      tga rpf 3904 ka kl rko tlsb ea el ev /\
     s2n_blinding_contract_gcc13_O2
      (word(pc + s2n_connection_apply_error_blinding)) pc tga msf nsf rpf
      tlsb ea el ev conn cfg clk cctx eloc 4 ka kl rko cgf /\
     s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga opf
      tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\
     (bit 3 fflags /\ ~(sidlen = word 0)
      ==> s2n_process_alert_fragment_cache_delete_contract_gcc13_O2
           cdel 256 cb cbl cbv cw cwl) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(cfg = word 0) /\ val cfg + s2n_config_size <= 2 EXP 64 /\
     val ihwm <= val isize /\
     val htype < 256 /\ val mn < 32 /\
     (~(sm = word 2)
      ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn) <= APPLICATION_DATA) /\
     (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val htype) (val mn) \/
      bit 20 cfl) /\
     ~(isv = word 1) /\ ~bit 18 cfl /\
     val hwc <= val hhwm /\ val hhwm <= 5 /\
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
     ~bit 0 ifl /\
     val arc <= val awc /\ val awc <= val ahwm /\ val ahwm <= 2 /\
     ~bit 1 afl /\
     ~(c = word(pc + data_s2n_null_cipher)) /\
     bit 2 flg /\ ~bit 0 flg /\ aeadv am actx = SOME(a,k) /\ ~(a = 0) /\
     (if mode = word 1 then spp else cp) = prm /\
     s2n_record_parse_peer_gcc13_O2 mode prm
       s2n_crypto_parameters__client_implicit_iv
       s2n_crypto_parameters__server_implicit_iv = ivp /\
     s2n_record_parse_peer_gcc13_O2 mode prm
       s2n_crypto_parameters__client_record_mac
       s2n_crypto_parameters__server_record_mac = mac /\
     s2n_record_parse_peer_gcc13_O2 mode prm
       s2n_crypto_parameters__client_sequence_number
       s2n_crypto_parameters__server_sequence_number = seqp /\
     s2n_record_parse_peer_gcc13_O2 mode prm
       s2n_crypto_parameters__client_key
       s2n_crypto_parameters__server_key = key /\
     APPEND hb (APPEND ub (inp rst)) =
     APPEND (tls_list tls_record recs) tl /\
     ALL (s2n_shutdown_record_ok_gcc13_O2 (val bsize)) recs /\
     (~(recs = [])
      ==> ~bit 21 cfl /\
          LENGTH hb + LENGTH ub <= 5 + LENGTH(SND(SND(HD recs))) /\
          (val brc + 5) - val hwc + LENGTH(SND(SND(HD recs))) <=
          val bsize) /\
     s2n_shutdown_tail_gcc13_O2
      (if recs = [] then (val brc + 5) - val hwc else 5) (val bsize) tl /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word 4704),4704; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; eloc,4; blocked,4; cfg,s2n_config_size;
       bdata,val bsize; rio,riol; prm,s2n_crypto_parameters_size; ka,kl;
       cb,cbl; cw,cwl] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4704),4704; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; eloc,4; blocked,4;
       cfg,s2n_config_size; bdata,val bsize; rio,riol; idata,val isize;
       prm,s2n_crypto_parameters_size; ka,kl; cw,cwl]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4704),4704; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; eloc,4; blocked,4; bdata,val bsize;
       rio,riol; idata,val isize; prm,s2n_crypto_parameters_size; ka,kl;
       cw,cwl]
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size] /\
     nonoverlapping (word_sub stackpointer (word 4704),4704) (word 0,1) /\
     nonoverlapping (conn,s2n_connection_size) (word 0,1) /\
     nonoverlapping (prm,s2n_crypto_parameters_size) (word 0,1) /\
     ALL (nonoverlapping (idata,val isize))
      [word_sub stackpointer (word 4704),4704; blocked,4; rio,riol;
       cfg,s2n_config_size; prm,s2n_crypto_parameters_size; cb,cbl;
       tlsb,libs2n_tls_size; conn,s2n_connection_size; ka,kl; eloc,4]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 566320) /\
               read SP s = word_sub stackpointer (word 80) /\
               read X19 s = conn /\
               read X20 s =
               word_add (word_sub stackpointer (word 80)) (word 75) /\
               read X21 s =
               word_add (word_sub stackpointer (word 80)) (word 76) /\
               read X22 s =
               word_add conn (word s2n_connection__close_notify_received) /\
               read X23 s = blocked /\
               read (memory :> bytes64(word_sub stackpointer (word 80))) s =
               x29v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 8))) s =
               x30v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 16))) s =
               x19v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 24))) s =
               x20v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 32))) s =
               x21v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 40))) s =
               x22v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 48))) s =
               x23v /\
               read (memory :> bytes32 blocked) s = word 1 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__close_notify_received))) s =
               word 0 /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes8 conn) s = cfb /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               read (memory :> bytes8 cfg) s = fflags /\
               read (memory :> bytes64(word_add cfg
                      (word s2n_config__monotonic_clock))) s = clk /\
               read (memory :> bytes64(word_add cfg
                      (word s2n_config__monotonic_clock_ctx))) s = cctx /\
               read (memory :> bytes64(word_add cfg
                      (word s2n_config__cache_delete))) s = cdel /\
               read (memory :> bytes64(word_add cfg
                      (word s2n_config__cache_delete_data))) s = cdata /\
               read (memory :> bytes8(word_add cfg
                (word s2n_config__client_cert_auth_type_overridden))) s =
               fov /\
               read (memory :> bytes32(word_add cfg
                      (word s2n_config__client_cert_auth_type))) s = ftype /\
               read (memory :> bytes32(word_add cfg
                      (word s2n_config__alert_behavior))) s = beh /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = rctx /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in_status))) s = isv /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__header_in))) s =
               word_add conn (word s2n_connection__header_in_data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__blob__size))) s =
               word 5 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__write_cursor))) s =
               hwc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__high_water_mark))) s =
               hhwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__header_in__alloced))) s = hfl /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__header_in_data),val hwc)) s =
               hb /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__buffer_in))) s = bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__read_cursor))) s =
               brc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__write_cursor))) s =
               bwc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__high_water_mark))) s =
               bhwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__alloced))) s = bfl /\
               read (memory :> bytelist(word_add bdata (word(val brc)),
                                        val bwc - val brc)) s = ub /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = idata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__read_cursor))) s = ic /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__write_cursor))) s = ic /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__alloced))) s = ifl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__high_water_mark))) s =
               ihwm /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_in))) s = wb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__read_closed))) s = rcl /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__actual_protocol_version_established)))
                    s = est /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__client_protocol_version))) s =
               cpv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               spv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__session_id_len))) s = sidlen /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__client_cert_auth_type_overridden))) s =
               cov /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__client_cert_auth_type))) s =
               ctype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = eds /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__alert_in))) s =
               word_add conn (word s2n_connection__alert_in_data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__alert_in__blob__size))) s =
               word 2 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__alert_in__read_cursor))) s =
               arc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__alert_in__write_cursor))) s =
               awc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__alert_in__high_water_mark))) s =
               ahwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__alert_in__alloced))) s = afl /\
               read (memory :> bytes(conn,576)) s = cr0 /\
               read (memory :> bytes(word_add conn (word 592),1032)) s =
               cr1 /\
               read (memory :> bytes(word_add conn (word 1629),27)) s =
               cr2 /\
               read (memory :> bytes(word_add conn (word 1668),28)) s =
               cr3 /\
               read (memory :> bytes(word_add conn (word 1709),3)) s =
               cr4 /\
               read (memory :> bytes(word_add conn (word 1752),40)) s =
               cr5 /\
               read (memory :> bytes(word_add conn (word 1796),300)) s =
               cr6 /\
               read (memory :> bytes(word_add conn (word 2104),16)) s =
               cr7 /\
               read (memory :> bytes(word_add conn (word 2124),1461)) s =
               cr8 /\
               read (memory :> bytes(word_add conn (word 3587),693)) s =
               cr9 /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_tls13_state_machine),504))
                    s =
               num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes(word(pc + data_state_machine),504)) s =
               sm12 /\
               read (memory :> bytes64 prm) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_null_cipher +
                      s2n_cipher__io__stream__decrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               read (memory :> bytes32 c) s = word 2 /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__fixed_iv_size))) s =
               word 12 /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__record_iv_size))) s =
               word 0 /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__tag_size))) s = word 16 /\
               read (memory :> bytes64(word_add c
                      (word s2n_cipher__io__aead__decrypt))) s = decf /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytelist(seqp,8)) s = seq /\
               read (memory :> bytes64(word_add key
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes(rio,riol)) s = rst /\
               read (memory :> bytes(cb,cbl)) s = cbv /\
               read (memory :> bytes(ka,kl)) s = am /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_nanosleep))) s = nsf /\
               read (memory :> bytes64(word(pc + got_RAND_public_bytes))) s =
               rpf /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_open))) s =
               opf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = x30v /\ read SP s = stackpointer /\
               read X29 s = x29v /\ read X30 s = x30v /\
               read X19 s = x19v /\ read X20 s = x20v /\
               read X21 s = x21v /\ read X22 s = x22v /\ read X23 s = x23v /\
               (read X0 s = word 0 /\
                read (memory :> bytes32 blocked) s = word 0 /\
                ~(read (memory :> bytes32(word_add conn
                    (word s2n_connection__close_notify_received))) s =
                  word 0) \/
                read X0 s = word 0xffffffff /\
                read (memory :> bytes32 blocked) s = word 1) /\
               (?m. m <= LENGTH(inp rst) /\
                    inp(read (memory :> bytes(rio,riol)) s) =
                    SUB_LIST(m,LENGTH(inp rst) - m) (inp rst)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X23; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4704),4704);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(blocked,4);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(bdata,val bsize);
                      memory :> bytes(idata,val isize);
                      memory :> bytes(seqp,8);
                      memory :> bytes(mac,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(rio,riol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(cw,cwl)])`;;

(* ------------------------------------------------------------------------- *)
(* The loop: the setup of a path from the head, the call of                  *)
(* s2n_read_full_record, the run and the end.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_PARAMS = prove
 (`!apv (t:byte) mode ip cp spp (prm:int64).
     (if mode = word 1 then spp else cp) = prm
     ==> !t. s2n_record_parse_params_gcc13_O2 apv t T mode ip cp spp = prm`,
  REWRITE_TAC[s2n_record_parse_params_gcc13_O2] THEN MESON_TAC[]);;

let S2N_SD_LOOP_INTRO_TAC =
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && is_cond(lhand(concl th)) &&
       rand(concl th) = `prm:int64`
    then ASSUME_TAC(MATCH_MP (SPEC_ALL S2N_SD_PARAMS) th) else NO_TAC) THEN
  S2N_SD_PEER_FACTS_TAC THEN S2N_SD_PEER_DISJ_TAC THEN
  MAP_EVERY (fun (k,j) ->
    MP_TAC(SPECL [`word_sub stackpointer (word 4704):int64`; `4704`;
                  mk_small_numeral k] S2N_SD_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[WORD_RULE(mk_eq(
     mk_comb(mk_comb(`word_add:int64->int64->int64`,
                     `word_sub stackpointer (word 4704):int64`),
             mk_comb(`word:num->int64`,mk_small_numeral k)),
     mk_comb(mk_comb(`word_add:int64->int64->int64`,
                     `word_sub stackpointer (word 80):int64`),
             mk_comb(`word:num->int64`,mk_small_numeral j))))] THEN
    DISCH_TAC)
   [4699,75; 4700,76];;

(* The arguments of s2n_read_full_record in the loop, by the names of its   *)
(* corollaries' variables                                                   *)

let s2n_sd_rfr_alist =
  ["rt",`word_add (word_sub stackpointer (word 80)) (word 75):int64`;
   "ssl2",`word_add (word_sub stackpointer (word 80)) (word 76):int64`;
   "ctx",`rctx:int64`; "hc",`T`; "p",`prm:int64`; "st",`rst:num`;
   "io",`rio:int64`; "iol",`riol:num`; "intr",`rintr:num->num`;
   "returnaddress",`read X30 s`; "stackpointer",`read SP s`];;

let S2N_SD_LOOP_RUN_TAC subs =
  S2N_RUN_TAC (S2N_SHUTDOWN_GCC13_O2_EXEC,
   [layout "s2n_atomic_flag_test", S2N_SD_CNR_TAC] @ subs);;

let S2N_SD_ZX21 = WORD_BLAST
 `!x:byte. (word_zx x:int32 = word 21 <=> x = word 21)`;;

let S2N_SD_PCRES_TAC =
  S2N_PC_TAC[S2N_SD_ZX21; VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64;
             BIT_WORD_ZX;
             BIT_WORD_0; BIT_WORD_1; BIT_WORD; DIMINDEX_8; DIMINDEX_16;
             DIMINDEX_32; DIMINDEX_64; ARITH; WORD_ZX_0; VAL_WORD_0];;

let rec S2N_SD_GO_TAC subs n =
  if n = 0 then ALL_TAC else
  S2N_SD_LOOP_RUN_TAC subs THEN
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let v = try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = pct) asl)))
            with Failure _ -> `F` in
    if v = `x30v:int64` || v = `F` then ALL_TAC
    else S2N_SD_PCRES_TAC THEN S2N_SD_GO_TAC subs (n - 1));;

(* Linear arithmetic with the assumptions about numbers whose variables    *)
(* all occur in the goal (fast with many assumptions)                       *)

let S2N_SD_ARITH_TAC =
  let numty = `:num` in
  let is_num_relop tm =
    exists (fun op -> is_binary op tm &&
                      (let x,_ = dest_binary op tm in type_of x = numty))
           ["=";"<";"<=";">";">="] in
  let ok tm = is_num_relop tm || (is_neg tm && is_num_relop (dest_neg tm)) in
  W(fun (asl,w) ->
    let vs = frees w in
    let sel = filter (fun (_,th) -> let c = concl th in
                ok c && subset (frees c) vs) asl in
    MAP_EVERY (MP_TAC o snd) sel THEN CONV_TAC ARITH_RULE);;

(* Facts for the calls after a successful read of a record (the values of   *)
(* the lengths and addresses that s2n_process_alert_fragment and            *)
(* s2n_record_wipe are given)                                                *)

let S2N_SD_PRECALL_FACTS_TAC =
  SUBGOAL_THEN
   `val(word(LENGTH(cn:byte list)):int32) = LENGTH cn /\
    val(word_zx(word(LENGTH(f0:byte list)):int16):int32) = LENGTH f0 /\
    val(word_add (bdata:int64) (word((val(brc:int32) + 5) - val(hwc:int32)))) =
    val bdata + (val brc + 5) - val hwc /\
    ~(word_add (bdata:int64) (word((val(brc:int32) + 5) - val(hwc:int32))) =
      word 0) /\
    ~(word_add conn (word 1624):int64 = word 0) /\
    val(word 0:int32) = 0 /\ val(word 5:int32) = 5 /\ ~bit 0 (word 4:byte)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `LENGTH(cn:byte list) <= LENGTH(f0:byte list) /\
      LENGTH(f0:byte list) < 2 EXP 16 /\
      (val(brc:int32) + 5) - val(hwc:int32) + LENGTH(f0:byte list) <=
      val(bsize:int32) /\
      val(bdata:int64) + val(bsize:int32) < 2 EXP 64 /\
      ~(val(bdata:int64) = 0) /\
      val(word(LENGTH(f0:byte list)):int16) = LENGTH f0`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0] THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN S2N_SD_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MAP_EVERY UNDISCH_TAC
       [`LENGTH(cn:byte list) <= LENGTH(f0:byte list)`;
        `LENGTH(f0:byte list) < 2 EXP 16`] THEN ARITH_TAC;
      REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MOD_LT THEN
      UNDISCH_TAC `LENGTH(f0:byte list) < 2 EXP 16` THEN ARITH_TAC;
      REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
      SUBGOAL_THEN
       `((val(brc:int32) + 5) - val(hwc:int32)) MOD 2 EXP 64 =
        (val brc + 5) - val hwc /\
        val(bdata:int64) + (val brc + 5) - val hwc < 2 EXP 64`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [MATCH_MP_TAC MOD_LT; ALL_TAC] THEN
        MAP_EVERY UNDISCH_TAC
         [`(val(brc:int32) + 5) - val(hwc:int32) + LENGTH(f0:byte list) <=
           val(bsize:int32)`;
          `val(bdata:int64) + val(bsize:int32) < 2 EXP 64`] THEN
        ARITH_TAC;
        ASM_SIMP_TAC[MOD_LT]];
      REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
      SUBGOAL_THEN
       `((val(brc:int32) + 5) - val(hwc:int32)) MOD 2 EXP 64 =
        (val brc + 5) - val hwc /\
        val(bdata:int64) + (val brc + 5) - val hwc < 2 EXP 64`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [MATCH_MP_TAC MOD_LT; ALL_TAC] THEN
        MAP_EVERY UNDISCH_TAC
         [`(val(brc:int32) + 5) - val(hwc:int32) + LENGTH(f0:byte list) <=
           val(bsize:int32)`;
          `val(bdata:int64) + val(bsize:int32) < 2 EXP 64`] THEN
        ARITH_TAC;
        ASM_SIMP_TAC[MOD_LT] THEN
        UNDISCH_TAC `~(val(bdata:int64) = 0)` THEN ARITH_TAC];
      MP_TAC(SPECL [`conn:int64`; `4280`; `1624`] S2N_SD_NONZERO) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
      REWRITE_TAC[];
      REWRITE_TAC[VAL_WORD_0];
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `0 <= LENGTH(cn:byte list) /\
    (val(bdata:int64) + (val(brc:int32) + 5) - val(hwc:int32)) +
    LENGTH(f0:byte list) <= 2 EXP 64 /\
    (val(brc:int32) + 5) - val(hwc:int32) + LENGTH(f0:byte list) <=
    val(bsize:int32) /\
    val(hwc:int32) <= 5`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LE_0] THEN
    MP_TAC(ASSUME `val(hwc:int32) <= val(hhwm:int32)`) THEN
    MP_TAC(ASSUME `val(hhwm:int32) <= 5`) THEN
    MAP_EVERY UNDISCH_TAC
     [`(val(brc:int32) + 5) - val(hwc:int32) +
       val(word(LENGTH(f0:byte list)):int16) <= val(bsize:int32)`;
      `val(bdata:int64) + val(bsize:int32) < 2 EXP 64`;
      `val(word(LENGTH(f0:byte list)):int16) = LENGTH f0`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASSUME_TAC(CONJUNCT1 WORD_ADD_0);;

let S2N_SD_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) j n m p.
     m + p <= n ==> SUB_LIST(m,p) (SUB_LIST(j,n) l) = SUB_LIST(j + m,p) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THEN
  INDUCT_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES]] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES] THEN
  INDUCT_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC] THEN
    DISCH_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`; `0`; `p:num`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES] THEN GEN_TAC THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`; `m:num`; `p:num`]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_SD_DROP_DROP = prove
 (`!(l:A list) m m'.
     m <= LENGTH l /\ m' <= LENGTH l - m
     ==> SUB_LIST(m',LENGTH(SUB_LIST(m,LENGTH l - m) l) - m')
                 (SUB_LIST(m,LENGTH l - m) l) =
         SUB_LIST(m + m',LENGTH l - (m + m')) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(m,LENGTH l - m) (l:A list)) = LENGTH l - m`
  SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A list`; `m:num`; `LENGTH(l:A list) - m`; `m':num`;
                 `(LENGTH(l:A list) - m) - m'`] S2N_SD_SUB_LIST_SUB_LIST) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_SD_LENGTH_DROP = prove
 (`!(l:A list) m.
     m <= LENGTH l ==> LENGTH(SUB_LIST(m,LENGTH l - m) l) = LENGTH l - m`,
  REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL]);;

(* The input consumed by two iterations (m, then m' by the induction       *)
(* hypothesis from the input rst2 left by the first)                       *)

let S2N_SD_TWO_TAC =
  FIRST_ASSUM(fun th ->
    if concl th = `(inp:num->byte list) rst2 =
                   SUB_LIST(m,LENGTH(inp rst) - m) (inp rst)`
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) else NO_TAC) THEN
  SUBGOAL_THEN `m' <= LENGTH((inp:num->byte list) rst) - m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `m' <= LENGTH(SUB_LIST(m,LENGTH((inp:num->byte list) rst) - m)
                                (inp rst))`)) THEN
    MP_TAC(ISPECL [`(inp:num->byte list) rst`; `m:num`]
                  S2N_SD_LENGTH_DROP) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(inp:num->byte list) rst`; `m:num`; `m':num`]
                S2N_SD_DROP_DROP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
  SUBGOAL_THEN `m + m' <= LENGTH((inp:num->byte list) rst)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`m <= LENGTH((inp:num->byte list) rst)`;
      `m' <= LENGTH((inp:num->byte list) rst) - m`] THEN ARITH_TAC;
    ALL_TAC];;

(* An empty region of memory in a frame (the blob of in after               *)
(* s2n_record_wipe, in the frame of the induction hypothesis) changes       *)
(* nothing                                                                  *)

let S2N_SD_WRITE_READ_MEMORY = prove
 (`!s:armstate. write memory (read memory s) s = s`,
  MATCH_MP_TAC armstate_INDUCT THEN REWRITE_TAC[armstate_COMPONENTS]);;

let S2N_SD_MAYCHANGE_EMPTY = prove
 (`!a:int64.
     MAYCHANGE [memory :> bytes(a,0)] = ((=):armstate->armstate->bool)`,
  GEN_TAC THEN REWRITE_TAC[MAYCHANGE_SING; ASSIGNS_THM;
                           FUN_EQ_THM; WRITE_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!y. write (bytes(a:int64,0)) (y:num) (read memory (x:armstate)) =
        read memory x` (fun th -> REWRITE_TAC[th]) THENL
   [MESON_TAC[bytes]; REWRITE_TAC[S2N_SD_WRITE_READ_MEMORY]] THEN
  MESON_TAC[]);;

let S2N_SD_LOOP_END_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_SD_MAYCHANGE_EMPTY; SEQ_ID]) THEN
  ABBREV_TAC `hwcn = val(hwc:int32)` THEN
  ABBREV_TAC `brcn = val(brc:int32)` THEN
  ABBREV_TAC `bszn = val(bsize:int32)` THEN
  W(fun (asl,w) ->
    if exists (fun (_,th) -> mem `m':num` (frees(concl th))) asl
    then S2N_SD_TWO_TAC else ALL_TAC) THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  W(fun (asl,w) ->
    let x0m1 = exists (fun (_,th) -> is_eq(concl th) &&
               rand(concl th) = `word 4294967295:int64` &&
               (match lhand(concl th) with
                  Comb(Comb(Const("read",_),Const("X0",_)),_) -> true
                | _ -> false)) asl in
    if is_disj w then
      (if x0m1 then DISJ2_TAC else DISJ1_TAC) THEN ASM_REWRITE_TAC[]
    else if is_exists w then
      let has v = exists (fun (_,th) -> mem v (frees(concl th))) asl in
      (if has `m':num` then EXISTS_TAC `m + m':num`
       else if has `m:num` then EXISTS_TAC `m:num`
       else EXISTS_TAC `0`) THEN ASM_REWRITE_TAC[]
    else ALL_TAC) THEN
  TRY(CONV_TAC WORD_REDUCE_CONV THEN NO_TAC);;

(* The lengths of the bytes in header_in and buffer_in, from their facts  *)
(* at s0                                                                   *)

let S2N_SD_LENGTHS_TAC =
  MAP_EVERY (fun v ->
    FIRST_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && rand c = v && is_comb(lhand c) &&
         can (find_term (fun t -> try fst(dest_const t) = "bytelist"
                                  with Failure _ -> false)) (lhand c)
      then ASSUME_TAC(CONJUNCT1(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th))
      else NO_TAC))
   [`hb:byte list`; `ub:byte list`];;

let S2N_SD_TAILREAD_TAC (t,v,len) k =
  S2N_SD_NSIM S2N_SD_READ_TAIL
   (s2n_sd_rfr_alist @ ["t",t; "v",v; "len",len]) k;;

let S2N_SD_BASE_RUN_TAC (t,v,len) =
  SUBGOAL_THEN
   (list_mk_conj
     [vsubst [t,`t:byte`] `~bit 7 (t:byte)`;
      vsubst [len,`len:int16`]
       `LENGTH(APPEND (hb:byte list) (APPEND ub ((inp:num->byte list) rst)))
        < 5 + val(len:int16)`;
      vsubst [len,`len:int16`]
       `(val(brc:int32) + 5) - val(hwc:int32) + val(len:int16) <=
        val(bsize:int32)`;
      vsubst [t,`t:byte`; v,`v:int16`; len,`len:int16`]
       `5 <= LENGTH(APPEND (hb:byte list)
                     (APPEND ub ((inp:num->byte list) rst)))
        ==> SUB_LIST(0,5) (APPEND hb (APPEND ub (inp rst))) =
            CONS (t:byte) (APPEND (tls_u16 v) (tls_u16 (len:int16)))`])
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_0; BIT_WORD_0; ADD_CLAUSES] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(S2N_VAL_ARITH_TAC THEN NO_TAC) THEN
    DISCH_TAC THEN MATCH_MP_TAC(TAUT `F ==> p`) THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_SD_LENGTHS_TAC THEN
  ARM_STEPS_TAC S2N_SHUTDOWN_GCC13_O2_EXEC [1] THEN
  S2N_SD_GO_TAC [layout "s2n_read_full_record", S2N_SD_TAILREAD_TAC (t,v,len)]
   8 THEN
  S2N_SD_LOOP_END_TAC;;

(* S2N_SD_RUN_TAC (execth,subs) stops: S2N_RUN_TAC of common.ml, stopping   *)
(* also at the offsets in stops, and when the PC has no value               *)

let S2N_SD_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_SD_RUN_TAC: no current state" in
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
    rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = l) asl))) in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_SD_RUN_TAC: no decoding" in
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
                           failwith "S2N_SD_RUN_TAC: TLS variable")
              | None -> failwith "S2N_SD_RUN_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let rec S2N_SD_GO_STOP_TAC subs stops n =
  if n = 0 then ALL_TAC else
  S2N_SD_RUN_TAC (S2N_SHUTDOWN_GCC13_O2_EXEC,
    [layout "s2n_atomic_flag_test", S2N_SD_CNR_TAC] @ subs) stops THEN
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let v = try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = pct) asl)))
            with Failure _ -> `F` in
    let stopped = (match v with
        Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),m))
          when is_numeral m -> mem (dest_small_numeral m) stops
      | _ -> false) in
    if v = `x30v:int64` || v = `F` || stopped then ALL_TAC
    else S2N_SD_PCRES_TAC THEN S2N_SD_GO_STOP_TAC subs stops (n - 1));;

(* ------------------------------------------------------------------------- *)
(* The calls of an iteration of the loop with a whole record: the record by  *)
(* S2N_SD_READ_REC (then the facts about the fields restored, and a case     *)
(* split on the content type 21), s2n_process_alert_fragment (split on its   *)
(* outcomes) and s2n_record_wipe.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_cond(concl th) then
      let p,_ = dest_cond(concl th) in
      ASM_CASES_TAC p THENL
       [MP_TAC(REWRITE_RULE[ASSUME p] th);
        MP_TAC(REWRITE_RULE[ASSUME(mk_neg p)] th)] THEN
      STRIP_TAC
    else failwith "S2N_SD_COND_TAC");;

let S2N_SD_LENGTH_BYTELIST = prove
 (`!(a:int64) n s. LENGTH(read (memory :> bytelist(a,n)) s) = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SD_LIST2 = prove
 (`!l:A list. LENGTH l = 2 ==> l = [EL 0 l; EL 1 l]`,
  GEN_TAC THEN REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS;
                           LENGTH_EQ_NIL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[EL; HD; TL; num_CONV `1`]);;

let S2N_SD_PAF_TAC k =
  let ibd = `word_add bdata (word((val(brc:int32) + 5) - val(hwc:int32)))
             :int64` in
  let rd = S2N_SD_AT (vsubst [ibd,`a:int64`]
             `read (memory :> bytelist(a:int64,2)) s`) (k-1) in
  ABBREV_TAC(mk_eq(`l2:byte list`,rd)) THEN
  SUBGOAL_THEN (mk_eq(rd,`[EL 0 l2; EL 1 (l2:byte list)]`)) ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = mk_eq(rd,`l2:byte list`)
                          then REWRITE_TAC[th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_SD_LIST2 THEN EXPAND_TAC "l2" THEN
    REWRITE_TAC[S2N_SD_LENGTH_BYTELIST];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = mk_eq(rd,`l2:byte list`))) THEN
  S2N_SD_NSIM S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   ["cflags",`cfb:byte`; "cv",`cpv:byte`; "sv",`spv:byte`;
    "actual",`apv:byte`; "ibdata",ibd;
    "ibsize",`word_zx(word(LENGTH(f0:byte list)):int16):int32`;
    "irc",`word 0:int32`; "iwc",`word(LENGTH(cn:byte list)):int32`;
    "lv",`EL 0 (l2:byte list)`; "d",`EL 1 (l2:byte list)`;
    "returnaddress",`read X30 s`; "stackpointer",`read SP s`] k THEN
  REPEAT S2N_SD_COND_TAC;;

let S2N_SD_RCWC_TAC =
  SUBGOAL_THEN
   `word((val(brc:int32) + 5) - val(hwc:int32) + LENGTH(f0:byte list)) =
    word(val(bwc:int32) + m):int32`
  ASSUME_TAC THENL
   [AP_TERM_TAC THEN S2N_SD_ARITH_TAC; ALL_TAC];;

let S2N_SD_WIPE_TAC k =
  TRY S2N_SD_RCWC_TAC THEN
  S2N_SD_NSIM S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   ["hdata",`word_add conn (word 1624):int64`; "hhwm",`word 5:int32`;
    "hfl",`hfl:byte`;
    "idata",`word_add bdata (word((val(brc:int32) + 5) - val(hwc:int32)))
             :int64`;
    "ihwm",`word_zx(word(LENGTH(f0:byte list)):int16):int32`;
    "ifl",`word 4:byte`;
    "brc",S2N_SD_AT `read (memory :> bytes32(word_add conn (word 1696))) s`
           (k-1);
    "bwc",S2N_SD_AT `read (memory :> bytes32(word_add conn (word 1700))) s`
           (k-1);
    "bfl",`word_or (bfl:byte) (word 4)`;
    "returnaddress",`read X30 s`; "stackpointer",`read SP s`] k;;

(* The facts for a whole record (t0, v0, f0) at the front of the stream *)

let S2N_SD_STEP_FACTS_TAC =
  MP_TAC(SPECL [`t0:byte`; `v0:int16`; `f0:byte list`] S2N_SD_TLS_RECORD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term ((=) `tls_record(t0,v0,f0)`)) (rand(concl th)))) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `tls_record(t0,v0,f0)`
    then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_THEN(fun sth ->
  SUBGOAL_THEN
   `APPEND (hb:byte list) (APPEND ub ((inp:num->byte list) rst)) =
    APPEND (APPEND (CONS (t0:byte) (APPEND (tls_u16 v0)
                    (tls_u16(word(LENGTH(f0:byte list)))))) f0)
           (APPEND (tls_list tls_record (t:(byte#int16#byte list)list))
                   tl)`
  ASSUME_TAC THENL
   [REWRITE_TAC[sth; GSYM APPEND_ASSOC]; ALL_TAC]) THEN
  SUBGOAL_THEN
   `5 <= LENGTH(APPEND (hb:byte list) (APPEND ub ((inp:num->byte list) rst)))
    ==> SUB_LIST(0,5) (APPEND hb (APPEND ub (inp rst))) =
        CONS (t0:byte) (APPEND (tls_u16 v0)
          (tls_u16(word(LENGTH(f0:byte list)))))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && is_comb(rand(concl th)) &&
         can (find_term ((=) `f0:byte list`)) (rand(concl th)) &&
         can (find_term ((=) `rst:num`)) (lhand(concl th))
      then REWRITE_TAC[th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_SD_HEADER5 THEN REWRITE_TAC[S2N_SD_LENGTH_HEADER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(brc:int32) + 5) - val(hwc:int32) +
    val(word(LENGTH(f0:byte list)):int16) <= val(bsize:int32) /\
    LENGTH(hb:byte list) + LENGTH(ub:byte list) <=
    5 + val(word(LENGTH(f0:byte list)):int16) /\
    LENGTH(f0:byte list) = val(word(LENGTH f0):int16)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC];;

let S2N_SD_REC_TAC k =
  S2N_SD_NSIM S2N_SD_READ_REC
   (s2n_sd_rfr_alist @
    ["t",`t0:byte`; "v",`v0:int16`;
     "len",`word(LENGTH(f0:byte list)):int16`; "f",`f0:byte list`;
     "rest",`APPEND (tls_list tls_record
               (t:(byte#int16#byte list)list)) tl`]) k THEN
  ABBREV_TAC(mk_eq(`rst2:num`,
    S2N_SD_AT `read (memory :> bytes(rio,riol)) s` k)) THEN
  TRY(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `LENGTH(f0:byte list) = val(word(LENGTH f0):int16)`))) THEN
  W(fun (asl,w) ->
    if exists (fun (_,th) -> mem `ty:byte` (frees(concl th))) asl
    then S2N_SD_FIELDS_TAC THEN S2N_SD_PRECALL_FACTS_TAC THEN
         ASM_CASES_TAC `ty:byte = word 21`
    else ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The back edge: the induction hypothesis ih at the head (566320), for the  *)
(* state there: the fields that the iteration may change are instantiated by *)
(* their reads at that state, the others are the same; when the value of    *)
(* close_notify_received is not known to be 0 (after an ignored alert) the  *)
(* path splits, and with a value that is not 0 the run goes on to the exit. *)
(* ------------------------------------------------------------------------- *)

let s2n_sd_ih_fields =
  ["isv"; "hwc"; "hhwm"; "hfl"; "brc"; "bwc"; "bhwm"; "bfl";
   "ic"; "ifl"; "ihwm"; "wb"; "rcl"; "arc"; "awc"; "ahwm"; "afl"; "seq";
   "am"; "cr0"; "cr1"; "cr2"; "cr3"; "cr4"; "cr5"; "cr6"; "cr7"; "cr8";
   "cr9"; "cfb"];;

let s2n_sd_ih_specl ih s alist0 =
  let vs,bod = strip_forall(concl ih) in
  let _,ens = dest_imp bod in
  let pre = el 1 (snd(strip_comb ens)) in
  let sv,pbod = dest_abs pre in
  let cjs = conjuncts pbod in
  let lhs_of n =
    let v = find (fun v -> fst(dest_var v) = n) vs in
    let cj = find (fun c -> is_eq c && rand c = v) cjs in
    vsubst [s,sv] (lhand cj) in
  let simple = map (fun n -> n,lhs_of n) s2n_sd_ih_fields in
  let theta = map (fun (n,t) ->
    t,find (fun v -> fst(dest_var v) = n) vs) simple in
  let dep = map (fun n -> n,vsubst theta (lhs_of n)) ["hb"; "ub"] in
  let alist = alist0 @ simple @ dep in
  SPECL (map (fun v -> try assoc (fst(dest_var v)) alist
                       with Failure _ -> v) vs) ih;;

let S2N_SD_RECORD_OK_HD = prove
 (`!bsz (l:(byte#int16#byte list)list).
     ALL (s2n_shutdown_record_ok_gcc13_O2 bsz) l /\ ~(l = [])
     ==> 5 + LENGTH(SND(SND(HD l))) <= bsz`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; NOT_CONS_NIL; HD] THEN
  POP_ASSUM(K ALL_TAC) THEN
  SPEC_TAC(`h:byte#int16#byte list`,`p:byte#int16#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; s2n_shutdown_record_ok_gcc13_O2] THEN
  SIMP_TAC[]);;

(* The facts for the hypotheses of ih at the back edge: the high water mark *)
(* of buffer_in and the room for the next record                            *)

let S2N_SD_BACKEDGE_FACTS_TAC =
  let eqn = `val(bwc:int32) + m =
             (val(brc:int32) + 5) - val(hwc:int32) + LENGTH(f0:byte list)` in
  SUBGOAL_THEN
   `MAX (val(bhwm:int32)) (val(bwc:int32) + m) <= val(bsize:int32)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN eqn SUBST1_TAC THENL [S2N_SD_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
    POP_ASSUM MP_TAC THEN S2N_SD_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word(MAX (val(bhwm:int32)) (val(bwc:int32) + m)):int32) =
    MAX (val bhwm) (val bwc + m)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC
     `MAX (val(bhwm:int32)) (val(bwc:int32) + m) <= val(bsize:int32)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(t:(byte#int16#byte list)list = [])
    ==> 5 + LENGTH(SND(SND(HD t))) <= val(bsize:int32)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC S2N_SD_RECORD_OK_HD THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_SD_IH_APPLY_TAC ih k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_SD_BACKEDGE_FACTS_TAC THEN
  ASSUME_TAC(prove
   (`!(b:int64) l. nonoverlapping (word 0:int64,0) (b,l)`,
    MESON_TAC[NONOVERLAPPING_TRIVIAL])) THEN
  ASSUME_TAC(prove
   (`nonoverlapping (word 0:int64,0) (word pc,libs2n_size)`,
    MESON_TAC[NONOVERLAPPING_TRIVIAL])) THEN
  MP_TAC(REWRITE_RULE[VAL_WORD_0]
   (s2n_sd_ih_specl ih s ["rst",`rst2:num`; "idata",`word 0:int64`;
                          "isize",`word 0:int32`])) THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_SD_BYTELIST_0; VAL_WORD_0; SUB_0; APPEND; LENGTH;
                    ADD_CLAUSES; LE_0; LE_REFL; BIT_WORD_0; COND_ID;
                    BIT_WORD_AND] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[] THEN NO_TAC)
    THEN TRY(CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
    TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
        NO_TAC) THEN
    TRY(S2N_VAL_ARITH_TAC THEN NO_TAC) THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_SHUTDOWN_GCC13_O2_EXEC ("s"^string_of_int k);;

let S2N_SD_IH_TAC ih k =
  W(fun (asl,w) ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let rd = vsubst [s,`s:armstate`]
      `read (memory :> bytes32(word_add conn (word 1864))) s` in
    let cv = try Some(rand(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = rd) asl))))
             with Failure _ -> None in
    match cv with
      Some v when v = `word 0:int32` -> S2N_SD_IH_APPLY_TAC ih k
    | Some v -> ARM_STEPS_TAC S2N_SHUTDOWN_GCC13_O2_EXEC [k]
    | None ->
        ABBREV_TAC(mk_eq(`cnr':int32`,rd)) THEN
        ASM_CASES_TAC `cnr':int32 = word 0` THENL
         [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
            concl th = `cnr':int32 = word 0`)) THEN
          S2N_SD_IH_APPLY_TAC ih k;
          ARM_STEPS_TAC S2N_SHUTDOWN_GCC13_O2_EXEC [k]]);;

(* The base case: no whole record, the tail tl alone (fewer than 5 bytes,  *)
(* or a header whose fragment has not fully arrived), with the content type *)
(* t, the version v and the length len of the read of the tail             *)

let S2N_SD_LOOP_BASE_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TLS_LIST_CLAUSES; APPEND; NOT_CONS_NIL; ALL] THEN
  S2N_SD_LOOP_INTRO_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match strip_comb(concl th) with
      (Const("s2n_shutdown_tail_gcc13_O2",_),_) -> true
    | _ -> false)) THEN
  REWRITE_TAC[s2n_shutdown_tail_gcc13_O2] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [S2N_SD_BASE_RUN_TAC (`word 0:byte`, `word 0:int16`, `word 0:int16`);
    S2N_SD_BASE_RUN_TAC (`t:byte`, `v:int16`, `len:int16`)];;

let S2N_SD_LOOP_STEP_TAC =
  FIRST_X_ASSUM(fun ih ->
    SPEC_TAC(`h:byte#int16#byte list`,`h:byte#int16#byte list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`t0:byte`; `v0:int16`; `f0:byte list`] THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[TLS_LIST_CLAUSES; NOT_CONS_NIL; ALL; HD;
                s2n_shutdown_record_ok_gcc13_O2] THEN
    S2N_SD_LOOP_INTRO_TAC THEN S2N_SD_STEP_FACTS_TAC THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_SD_LENGTHS_TAC THEN S2N_SD_RELS_TAC THEN
    ARM_STEPS_TAC S2N_SHUTDOWN_GCC13_O2_EXEC [1] THEN
    S2N_SD_GO_STOP_TAC
     [layout "s2n_read_full_record", S2N_SD_REC_TAC;
      layout "s2n_process_alert_fragment", S2N_SD_PAF_TAC;
      layout "s2n_record_wipe", S2N_SD_WIPE_TAC;
      566320, S2N_SD_IH_TAC ih] [] 30 THEN
    S2N_SD_LOOP_END_TAC);;

let S2N_SD_LOOP = prove
 (S2N_SD_LOOP_STMT,
  LIST_INDUCT_TAC THENL [S2N_SD_LOOP_BASE_TAC; S2N_SD_LOOP_STEP_TAC]);;


(* For the paths that do not enter the loop: the facts that only the loop  *)
(* needs (about the read side: buffer_in, header_in, in, alert_in, the     *)
(* fields of the peer in the crypto parameters and the receive callback)   *)
(* are dropped after the start, as each store is checked against them      *)

let S2N_SD_PRUNE_TAC =
  let bases = [`bdata:int64`; `rio:int64`; `cb:int64`; `ivp:int64`;
               `seqp:int64`; `key:int64`; `mac:int64`; `idata:int64`;
               `cw:int64`] in
  let offs = [72; 160; 161; 165; 1616; 1620; 1624; 1632; 1640; 1656; 1660;
              1664; 1668; 1672; 1680; 1696; 1700; 1704; 1708; 1712; 1720;
              1736; 1740; 1744; 1748; 1792; 1816; 1824; 1840; 1844; 1848;
              1852; 2096; 2120; 4120] in
  let loopaddr t =
    exists (fun b -> free_in b t) bases ||
    exists (fun k -> can (find_term ((=)
      (mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
               mk_comb(`word:num->int64`,mk_small_numeral k))))) t) offs in
  let drop th =
    let c = concl th in
    (is_eq c &&
     (match lhand c with
        Comb(Comb(Const("read",_),comp),_) ->
          can (find_term (fun x -> x = `memory`)) comp && loopaddr comp
      | _ -> false)) ||
    (match strip_comb c with
       (Const("nonoverlapping",_),[l;r]) ->
         exists (fun b -> free_in b l || free_in b r) bases
     | _ -> false) in
  fun (asl,w) -> ALL_TAC (filter (fun (_,th) -> not(drop th)) asl,w);;

(* ------------------------------------------------------------------------- *)
(* The loop from the main path: the instance of S2N_SD_LOOP at its head for  *)
(* the state there (the regions cr0 to cr9 and the byte of the flags by     *)
(* their reads, the saved registers by their values at the entry).          *)
(* ------------------------------------------------------------------------- *)

let s2n_sd_main_loop_specl s =
  let vs = fst(strip_forall(concl S2N_SD_LOOP)) in
  let _,bod = strip_forall(concl S2N_SD_LOOP) in
  let _,ens = dest_imp bod in
  let pre = el 1 (snd(strip_comb ens)) in
  let sv,pbod = dest_abs pre in
  let cjs = conjuncts pbod in
  let lhs_of n =
    let v = find (fun v -> fst(dest_var v) = n) vs in
    let cj = find (fun c -> is_eq c && rand c = v) cjs in
    vsubst [s,sv] (lhand cj) in
  let reads = map (fun n -> n,lhs_of n)
   ["cfb"; "cr0"; "cr1"; "cr2"; "cr3"; "cr4"; "cr5"; "cr6"; "cr7"; "cr8";
    "cr9"] in
  let alist = reads @
   ["x29v",`x29_init:int64`; "x30v",`returnaddress:int64`;
    "x19v",`x19_init:int64`; "x20v",`x20_init:int64`;
    "x21v",`x21_init:int64`; "x22v",`x22_init:int64`;
    "x23v",`x23_init:int64`; "am",`am2:num`; "apv",`word 34:byte`] in
  SPECL (map (fun v -> try assoc (fst(dest_var v)) alist
                       with Failure _ -> v) vs) S2N_SD_LOOP;;

let S2N_SD_MAIN_LOOP_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  MP_TAC(s2n_sd_main_loop_specl s) THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(S2N_VAL_ARITH_TAC THEN NO_TAC) THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_SHUTDOWN_GCC13_O2_EXEC ("s"^string_of_int k);;

(* The fields of the connection in the view cv1 (bytes 4 to 1751) that      *)
(* s2n_shutdown_send writes and restores: the crypto parameters of client  *)
(* and server                                                               *)

let s2n_sd_cv1_fields = [4,1748,576,8; 4,1748,584,8];;

let S2N_SD_RELS_GEN_TAC fields =
  W(fun (asl,w) ->
    let s = rand w in
    let one f =
      let th = s2n_sd_field_th s f in
      let l = lhand(concl th) in
      try
        let fth = snd(find (fun (_,t) -> is_eq(concl t) && lhand(concl t) = l)
                           asl) in
        let th' = TRANS (SYM fth) th in
        let th'' = REWRITE_RULE(map snd (filter (fun (_,t) ->
                     is_eq(concl t) &&
                     can (find_term (fun x -> is_const x &&
                       fst(dest_const x) = "bytes")) (lhand(concl t)))
                     asl)) th' in
        ASSUME_TAC(SYM th'')
      with Failure _ -> ALL_TAC in
    MAP_EVERY one fields);;

let S2N_SD_FIELDS_GEN_TAC fields =
  W(fun (asl,w) ->
    let s = rand w in
    let one f =
      let th = s2n_sd_field_th s f in
      let regth = REWRITE_RULE(map snd (filter (fun (_,t) ->
                     is_eq(concl t) &&
                     can (find_term (fun x -> is_const x &&
                       fst(dest_const x) = "bytes")) (lhand(concl t)))
                     asl)) th in
      let th' = REWRITE_RULE(map snd (filter (fun (_,t) ->
                  is_eq(concl t) &&
                  can (find_term (fun x -> is_const x &&
                    fst(dest_const x) = "MOD")) (lhand(concl t)))
                  asl)) regth in
      if can (find_term (fun x -> is_const x && fst(dest_const x) = "MOD"))
             (rand(concl th'))
      then ALL_TAC else ASSUME_TAC th' in
    MAP_EVERY one fields);;

(* The fields of the writing side in the crypto parameters (the sequence    *)
(* number at sa, the IV at ivp_o and the AEAD context pointer at key_o + 8)  *)
(* are apart from the stack and from *blocked, which the code writes before  *)
(* the call: they are inside prm, which is apart from them                   *)

let S2N_SD_OWN_FIELDS_TAC =
  MAP_EVERY (fun x -> MAP_EVERY (s2n_rwh_field_fact_gen `prm:int64` x)
   [`(word_sub (stackpointer:int64) (word 4704):int64),4704`;
    `(blocked:int64),4`])
   [`(sa:int64),8`; `(ivp_o:int64),12`;
    `(word_add (key_o:int64) (word 8):int64),8`];;

let S2N_SHUTDOWN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SHUTDOWN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SHUTDOWN_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ft = sim S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and hc = sim S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sc = sim S2N_CONNECTION_SET_CLOSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let state k = mk_var("s"^string_of_int k,`:armstate`) in
  let value asl t =
    rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = t) asl))) in
  let sscall k =
    S2N_SD_NSIM S2N_SD_SEND
     ["cpar",`prm:int64`; "cty",`word 2:int32`; "fiv",`word 12:byte`;
      "riv",`word 0:byte`; "tag",`word 16:byte`; "ivp",`ivp_o:int64`;
      "ivb",`ivb_o:byte list`; "keyp",`key_o:int64`;
      "actx",`actx_o:int64`; "encf",`encf_o:int64`; "a",`a_o:num`;
      "k",`k_o:byte list`; "mst",`am:num`; "sl",`8`; "pactx",`actx:int64`;
      "pa",`a:num`; "pk",`k:byte list`; "returnaddress",`read X30 s`;
      "stackpointer",`read SP s`] k
    THEN TRY(S2N_SD_FIELDS_GEN_TAC s2n_sd_cv1_fields)
  and ftcall k =
    W(fun (asl,w) ->
      let x0 = value asl (mk_comb(`read X0:armstate->int64`,state(k-1))) in
      let v = if x0 = `word_add conn (word 1860):int64` then `ear:int32`
              else `cnr:int32` in
      ft [x0; v; `pc:num`; `read X30 s`] k)
  and hccall k =
    hc [`conn:int64`; `cfl:int32`; `sm:int32`; `htype:int32`; `mn:int32`;
        `hs12:num`; `sm12:num`; `pc:num`; `read X30 s`] k
  and sccall k =
    sc [`conn:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k in
  let run loop = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_shutdown_send", sscall;
    layout "s2n_atomic_flag_test", ftcall;
    layout "s2n_handshake_is_complete", hccall;
    layout "s2n_connection_set_closed", sccall] @
   (if loop then [566320, S2N_SD_MAIN_LOOP_TAC] else [])) in
  let pcres =
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64; BIT_WORD_ZX;
               BIT_WORD_0; BIT_WORD_1; BIT_WORD; DIMINDEX_8; DIMINDEX_16;
               DIMINDEX_32; DIMINDEX_64; ARITH; WORD_ZX_0; VAL_WORD_0;
               S2N_SD_JOIN0] in
  let rec go loop n =
    if n = 0 then ALL_TAC else
    run loop THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = value asl pct in
      if v = `returnaddress:int64` then ALL_TAC
      else pcres THEN go loop (n - 1)) in
  let start loop =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    ENSURES_INIT_TAC "s0" THEN
    (if loop then ALL_TAC else S2N_SD_PRUNE_TAC) THEN
    S2N_PCREL_MEMORY_TAC THEN
    MAP_EVERY S2N_SD_NONZERO_TAC [75; 76] THEN
    TRY(S2N_SD_LENGTH_TAC `hb:byte list`) THEN
    TRY(S2N_SD_LENGTH_TAC `ub:byte list`) THEN
    TRY(MP_TAC(SPECL [`word_add conn (word 1856):int64`; `w:byte`; `r:byte`;
                      `s0:armstate`] S2N_SD_BYTES16) THEN
        REWRITE_TAC[WORD_RULE
         `word_add (word_add conn (word 1856)) (word 1):int64 =
          word_add conn (word 1857)`] THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC]) THEN
    S2N_SD_RELS_GEN_TAC s2n_sd_cv1_fields
  and final =
    S2N_FINAL_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    TRY(EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `m:num` THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `m:num` THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN
        ASM_REWRITE_TAC[LE_0; SUB_0; SUB_LIST_LENGTH] THEN NO_TAC) in
  let path loop n =
    ASM_REWRITE_TAC[] THEN start loop THEN go loop n THEN final in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let cjs = CONJUNCTS rest in
    let wvc = find (fun c ->
      match strip_comb(concl c) with
        (Const("s2n_record_write_writev_contract2_gcc13_O2",_),_) -> true
      | _ -> false) cjs in
    let facts,sl8,_ = s2n_rwh_assume_all wvc in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MAP_EVERY ASSUME_TAC cjs THEN
    facts THEN sl8)
  THEN
  SUBGOAL_THEN `4400 <= val(stackpointer:int64) /\
                4320 <= val(word_sub stackpointer (word 80):int64) /\
                4192 <= val(word_sub stackpointer (word 80):int64)`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[ARITH_RULE `4704 <= x ==> 80 <= x`] THEN
    UNDISCH_TAC `4704 <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THENL [path false 2; ALL_TAC] THEN
  ASM_CASES_TAC `blocked:int64 = word 0` THENL [path false 3; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_conj(lhand(concl th)) &&
    lhand(lhand(concl th)) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_SD_OWN_FIELDS_TAC THEN
  (ASM_CASES_TAC `ear:int32 = word 0` THENL [ALL_TAC; path false 4]) THEN
  (ASM_CASES_TAC `w:byte = word 0` THENL [ALL_TAC; path false 4]) THEN
  (ASM_CASES_TAC `r:byte = word 0` THENL [ALL_TAC; path false 4]) THEN
  (ASM_CASES_TAC
    `s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val(htype:int32))
       (val(mn:int32)) \/ bit 20 (cfl:int32)` THENL
    [ALL_TAC; path false 5]) THEN
  (ASM_CASES_TAC `bit 2 (cfl:int32)` THENL [path false 6; ALL_TAC]) THEN
  (ASM_CASES_TAC `delay:int64 = word 0` THENL [ALL_TAC; path false 7]) THEN
  ASM_CASES_TAC `cnr:int32 = word 0` THENL
   [S2N_SD_PEER_FACTS_TAC THEN S2N_SD_PEER_DISJ_TAC THEN path true 8;
    path false 8]);;
