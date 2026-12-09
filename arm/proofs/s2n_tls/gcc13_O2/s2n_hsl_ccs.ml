(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The tactics of the lifts of the handlers of the change_cipher_spec        *)
(* records (s2n_ccs_send and s2n_basic_ccs_recv) to the contracts of         *)
(* s2n_hsl_defs.ml; the lemmas are in s2n_contracts_discharged_hsfin.ml.     *)
(*                                                                           *)
(* The lift of a handler: the ghost values of its theorem (the pointer, the  *)
(* size, the cursors and the flags of handshake.io) are the values read at   *)
(* the entry state; the antecedent of the theorem (the contracts of          *)
(* __tls_get_addr and memmove, which the environment fixes, the disjointness *)
(* of the stack, the thread-local block, the connection and the blob of      *)
(* handshake.io from the image, the GOT slots and the regions, which follow  *)
(* from the apartness of the environment and the live blocks of the          *)
(* allocator) and its precondition are shown at the entry state; at the      *)
(* final state the postcondition of the contract is shown from that of the   *)
(* theorem, the frame of the theorem (the bytes outside it are kept: the     *)
(* rest of the invariant by the blindness hypothesis, the allocator by its   *)
(* frame property, the fields of handshake.io directly) and the legality of  *)
(* the change_cipher_spec record that the precondition asks for              *)
(* (TLS_INV_ABS_CCS_FLIGHT). The frame of the theorem is subsumed by that of *)
(* the contract. The helpers (hsl_k8, HSL_CCS_SEND_PRE_FACTS_TAC, ...) are   *)
(* also those of the lift of the Finished sender (s2n_hsl_finsend.ml).       *)
(*                                                                           *)
(* The contract of the send handlers also keeps the output stuffer out:      *)
(* s2n_hsl_keepo conn s = kepto holds at the entry and again at the return   *)
(* of a success. The eight fields of out are outside the footprints of the   *)
(* handlers (the stack, the thread-local block, handshake.io, the hashes),   *)
(* so each is the same read at the return (HSL_KEEPO_TAC, from the frame of  *)
(* the theorem, and the list lemma S2N_HSL_LIFT_KEEPO); HSL_KEEPO_CLOSE_TAC  *)
(* closes the conjunct.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ccs_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_basic_ccs_recv_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* s2n_ccs_send, the handler of the server's change_cipher_spec record.      *)
(* ------------------------------------------------------------------------- *)

let hsl_ccs_send_thm =
  SPECL [`conn:int64`; `bdata:int64`; `bsize:int32`; `wc:int32`;
         `hwm:int32`; `fl:byte`; `pc:num`; `ra:int64`; `sp:int64`;
         `imp "__tls_get_addr":int64`; `imp "memmove":int64`;
         `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
        S2N_CCS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* the introduction: the ghost state in pieces, the environment unfolded,    *)
(* the ghosts of the precondition of the theorem                             *)

let HSL_CCS_SEND_INTRO_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hs_ccs_send_contract_rep] THEN
  MAP_EVERY X_GEN_TAC [`sp:int64`; `ra:int64`; `h:H`; `g:tls_ghost`;
                       `kepto:num list`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `g:tls_ghost` TLS_GHOST_EX) THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list`
   (X_CHOOSE_THEN `tr:tls_ev list`
   (X_CHOOSE_THEN `fl:tls_ev list`
   (X_CHOOSE_THEN `ri:tls_rec list`
   (X_CHOOSE_THEN `ro:tls_rec list`
   (X_CHOOSE_THEN `R:byte list`
   (X_CHOOSE_THEN `rest:byte list`
   (X_CHOOSE_THEN `S:byte list`
   (X_CHOOSE_THEN `inp:byte list` SUBST_ALL_TAC))))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri;
                              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
                              tls_g_inp]) THEN
  REWRITE_TAC[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R;
              tls_g_rest; tls_g_S; tls_g_inp] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `fl:tls_ev list = []`)) THEN
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_env_hyp" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC) THEN
  GHOST_INTRO_TAC `bdata:int64`
   `read (memory :> bytes64 (word_add conn
      (word s2n_connection__handshake__io__blob__data)))` THEN
  GHOST_INTRO_TAC `bsize:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__blob__size)))` THEN
  GHOST_INTRO_TAC `wc:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__write_cursor)))` THEN
  GHOST_INTRO_TAC `hwm:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__high_water_mark)))` THEN
  GHOST_INTRO_TAC `fl:byte`
   `read (memory :> bytes8 (word_add conn
      (word s2n_connection__handshake__io__growable)))`;;

(* the facts of the precondition at the state s: the invariant in pieces,    *)
(* the fields of handshake.io, the GOT slots, the live blocks of the         *)
(* connection and of the blob of handshake.io and their disjointness from    *)
(* the regions of the environment                                            *)

let hsl_conn_v = mk_var("conn",`:int64`)
and hsl_bdata_v = mk_var("bdata",`:int64`);;

let HSL_CCS_SEND_PRE_FACTS_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_inv_send_in" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[S2N_HSL_INV_SPLIT] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hsl_rest" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in;
                                   s2n_srv_heap] th) else NO_TAC) THEN
  hsl_with_asm (hsl_is_app "s2n_srv_io_msg") (fun th ->
    let th' = REWRITE_RULE[s2n_srv_io_msg; LENGTH] th in
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes32 (word_add conn (word 1900))) s = wc`)
     (fun ghw -> STRIP_ASSUME_TAC (REWRITE_RULE[ghw] th'))) THEN
  hsl_with_asm (hsl_is_app "s2n_hsl_hio_ok") (fun th ->
    let th' = REWRITE_RULE[s2n_hsl_hio_ok; LET_DEF; LET_END_DEF] th in
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
     (fun g1 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
     (fun g2 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes8 (word_add conn (word 1908))) s = fl`)
     (fun g3 -> STRIP_ASSUME_TAC (REWRITE_RULE[g1;g2;g3] th'))))) THEN
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_ENV_GOT th)) THEN
  hsl_with_asm (hsl_is_app "allocator_model") (fun th ->
    hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      STRIP_ASSUME_TAC(MP (SPECL [`h:H`; `s:armstate`]
        (CONJUNCT1(REWRITE_RULE[allocator_model] th))) hr))) THEN
  hsl_with_asm hsl_is_all_live_blocks (fun allth ->
   hsl_with_asm (hsl_is_mem_of hsl_conn_v) (fun memc ->
   hsl_with_asm (hsl_is_mem_of hsl_bdata_v) (fun memb ->
     let cf = hsl_blockfacts allth memc (lhand(concl memc)) in
     let bf = hsl_blockfacts allth memb (lhand(concl memb)) in
     MAP_EVERY STRIP_ASSUME_TAC [cf; bf]))) THEN
  SUBGOAL_THEN `~((conn:int64,4280) = (bdata:int64,val(bsize:int32)))`
   ASSUME_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN
    FIRST_ASSUM(fun th -> if concl th = `~(bdata:int64 = conn)` then
                  MP_TAC th else NO_TAC) THEN MESON_TAC[];
    ALL_TAC] THEN
  hsl_with_asm hsl_is_pairwise_nov (fun pw ->
   hsl_with_asm (hsl_is_mem_of hsl_conn_v) (fun memc ->
   hsl_with_asm (hsl_is_mem_of hsl_bdata_v) (fun memb ->
   hsl_with_asm (fun th -> is_neg (concl th) && is_eq(rand(concl th)) &&
                            is_pair(lhand(rand(concl th)))) (fun neq ->
     ASSUME_TAC (MATCH_MP S2N_HSL_PAIRWISE_NONOV
       (CONJ pw (CONJ memc (CONJ memb neq)))))))) THEN
  W(fun (asl,_) ->
    let alls = filter hsl_is_all_nov_regions (map snd asl) in
    let exc = snd(find (fun (_,th) -> hsl_is_ex_contained hsl_conn_v th) asl)
    and exb = snd(find (fun (_,th) -> hsl_is_ex_contained hsl_bdata_v th)
                       asl) in
    MAP_EVERY (fun a -> MAP_EVERY (fun ex ->
      ASSUME_TAC (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ ex a)))
      [exc; exb]) alls);;

(* the room: the stuffer is not empty, as a message is in the trace         *)

let HSL_CCS_SEND_ROOM_TAC =
  SUBGOAL_THEN `4 <= val(bsize:int32)` ASSUME_TAC THENL
   [hsl_with_asm (hsl_is_app "tls_srv_next_event") (fun nx ->
      hsl_with_asm (fun th ->
        try is_imp(concl th) && is_neg(lhand(concl th)) &&
            rand(concl th) = `4 <= val(bsize:int32)`
        with _ -> false) (fun imp ->
          MP_TAC(MP imp (MATCH_MP TLS_NEXT_CCS_NONNIL nx)) THEN
          REWRITE_TAC[]));
    ALL_TAC];;

(* the antecedent of the theorem and its precondition                       *)

let HSL_CCS_SEND_ANT_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN HSL_CCS_SEND_PRE_FACTS_TAC THEN HSL_CCS_SEND_ROOM_TAC THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      HSL_NOVLIST_TAC; HSL_NOVLIST_TAC;
      HSL_NOWRAP_TAC hsl_conn_v;
      ASM_REWRITE_TAC[VAL_WORD_0; LE_0];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC;
      HSL_NOWRAP_TAC hsl_bdata_v;
      HSL_NOVLIST_TAC; HSL_NOVLIST_TAC];
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;
(* the postcondition and the frame: the state s' after the handler          *)

let hsl_ccs_send_w' =
  `[word_sub (sp:int64) (word 176),176; bdata:int64,1;
    word_add conn (word 1900),8; tlsb:int64,36]`;;

let hsl_is_w'_frame th =
  hsl_is_app "MAYCHANGE" th && has_const_named "MAP" (concl th) &&
  (try rand(concl th) = `s':armstate` with _ -> false);;

let hsl_is_c_frame th =
  hsl_is_app "MAYCHANGE" th && hsl_is_app "X18" th &&
  (try rand(concl th) = `s':armstate` with _ -> false) &&
  not(has_const_named "MAP" (concl th));;

let hsl_is_agree th =
  try is_forall(concl th) && has_const_named "bytes8" (concl th) &&
      has_const_named "ALL" (concl th) &&
      not(has_const_named "MAYCHANGE" (concl th))
  with _ -> false;;

let hsl_is_read_eq_s th =
  try let c = concl th in
      is_eq c && (let l = lhand c in
                  fst(dest_const(rator(rator l))) = "read" &&
                  rand l = `s:armstate` && has_const_named "word_add" l)
  with _ -> false;;

(* the bytes of a field of the connection are kept                           *)

let HSL_CCS_SEND_KEEP_PROOF kth a =
  MP_TAC(SPECL [hsl_ccs_send_w'; a; `s:armstate`; `s':armstate`] kth) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [HSL_NOVLIST_TAC;
      FIRST_ASSUM(fun th -> if hsl_is_w'_frame th then ACCEPT_TAC th
                            else NO_TAC)];
    DISCH_THEN ACCEPT_TAC];;

let hsl_k64 = CONJUNCT1 S2N_HSL_FRAME_KEEP
and hsl_k32 = CONJUNCT1(CONJUNCT2 S2N_HSL_FRAME_KEEP)
and hsl_k8 = CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP);;

let hsl_norm_stuffer_rule th =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[s2n_int_stuffer; LET_DEF; LET_END_DEF;
                 GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th);;

(* What a send handler keeps of the output stuffer out, of the handshake     *)
(* state, of the input side and of the status of the record: the lists of    *)
(* s2n_hsl_keepo (the eight fields of out, the three words of the handshake  *)
(* state (type, message number and state machine), the five words that       *)
(* s2n_srv_in_rel reads and the status in_status) are equal at s and s' when *)
(* each field is the same read (the fields are outside the footprints of the *)
(* handlers, which write the stack, the thread-local block, handshake.io and *)
(* the hashes, never out nor the other words).                               *)

let S2N_HSL_LIFT_KEEPO = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__out__blob__data))) s' =
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__out__blob__data))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__blob__size))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__blob__size))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__blob__allocated))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__blob__allocated))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__out__blob__growable))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__out__blob__growable))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__read_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__read_cursor))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__write_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__write_cursor))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__high_water_mark))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__high_water_mark))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__out__alloced))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__out__alloced))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__header_in__write_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__header_in__write_cursor))) s /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__in__blob__data))) s' =
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__in__blob__data))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__in__read_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__in__read_cursor))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__in__write_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__in__write_cursor))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__buffer_in__read_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__buffer_in__read_cursor))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__in_status))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__in_status))) s /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__buffer_in__blob__data))) s' =
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__buffer_in__blob__data))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__buffer_in__write_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__buffer_in__write_cursor))) s
     ==> s2n_hsl_keepo conn s' = s2n_hsl_keepo conn s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hsl_keepo] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* a field of the connection outside the footprint of a handler: the goal    *)
(* read (memory :> bytesN a) s' = read (memory :> bytesN a) s, proved by     *)
(* keep_proof kth a with the frame lemma kth of the width of the field       *)

let hsl_field_kth w =
  let bn = rand(rand(rator(lhand w))) in
  match fst(dest_const(rator bn)) with
    "bytes64" -> hsl_k64,rand bn
  | "bytes32" -> hsl_k32,rand bn
  | "bytes8" -> hsl_k8,rand bn
  | _ -> failwith "hsl_field_kth";;

let HSL_KEEP_FIELD_TAC keep_proof (asl,w) =
  let kth,a = hsl_field_kth w in keep_proof kth a (asl,w);;

(* the nineteen fields (of out, the handshake state, the input side, the   *)
(* status of the record and the buffer_in words) are kept, as the equality   *)
(* of the lists                                                              *)

let HSL_KEEPO_TAC keep_proof =
  SUBGOAL_THEN `s2n_hsl_keepo conn s' = s2n_hsl_keepo conn s` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_LIFT_KEEPO THEN REPEAT CONJ_TAC THEN
    HSL_KEEP_FIELD_TAC keep_proof;
    ALL_TAC];;

(* the conjunct s2n_hsl_keepo conn s' = kepto of the postcondition           *)

let HSL_KEEPO_CLOSE_TAC =
  hsl_with_asm (hsl_asm_is `s2n_hsl_keepo conn s' = s2n_hsl_keepo conn s`)
   (fun a ->
     hsl_with_asm (hsl_asm_is `s2n_hsl_keepo conn s = kepto`)
       (fun b -> ACCEPT_TAC(TRANS a b)));;

(* the state s' after the handler: the room, the facts of the postcondition  *)
(* of the theorem, the frame of the theorem in the form of regions           *)

let HSL_CCS_SEND_AFTER_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  HSL_CCS_SEND_PRE_FACTS_TAC THEN HSL_CCS_SEND_ROOM_TAC THEN
  SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + 1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  W(fun (asl,_) ->
    let room = snd(find (fun (_,th) ->
      concl th = `~(val(bsize:int32) < val(wc:int32) + 1)`) asl) in
    RULE_ASSUM_TAC(fun th ->
      if has_const_named "COND" (concl th) then
        REWRITE_RULE[] (REWRITE_RULE[room] th) else th)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (hsl_asm_is `wc:int32 = word 0`)) THEN
  RULE_ASSUM_TAC(fun th ->
    if has_const_named "MAYCHANGE" (concl th) ||
       (has_const_named "bytelist" (concl th) &&
        has_const_named "s2n_ccs_tls_change_cipher_spec" (concl th)) then
      REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; ADD_CLAUSES;
                   s2n_ccs_tls_change_cipher_spec; LENGTH;
                   WORD_RULE `word_add (word 0:int32) (word 1) = word 1`] th
    else th) THEN
  (* the frame of the theorem as the regions W' *)
  SUBGOAL_THEN
   `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r)
       [word_sub sp (word 176),176; bdata:int64,1;
        word_add conn (word 1900),8; tlsb:int64,36])) s s'`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if hsl_is_c_frame th then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
    ALL_TAC] THEN
  (* the bytes outside the footprint W of the contract are kept *)
  SUBGOAL_THEN
   `contained (word_sub (sp:int64) (word 176),176)
              (word_sub sp (word (sk + n)),sk + n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:int64. ALL (nonoverlapping (a,1))
      [word_sub sp (word (sk + n)),sk + n; tlsb:int64,36; bdata:int64,1;
       word_add conn (word 1900),8]
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`
   ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    MP_TAC(SPECL [hsl_ccs_send_w'; `a:int64`; `s:armstate`; `s':armstate`]
                 hsl_k8) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
         [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
          MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
          EXISTS_TAC `(word_sub (sp:int64) (word (sk + n)),sk + n)` THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        FIRST_ASSUM(fun th -> if hsl_is_w'_frame th then ACCEPT_TAC th
                              else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* the rest of the invariant holds at s' (the blindness hypothesis) *)
  hsl_with_asm (hsl_is_app "s2n_hsl_blind") (fun bth ->
    hsl_with_asm hsl_is_agree (fun ag ->
      ASSUME_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
        (MP (SPEC `s':armstate` (REWRITE_RULE[s2n_hsl_blind] bth)) ag)))) THEN
  (* the byte and the cursors are in the blocks, which are live *)
  SUBGOAL_THEN `contained (bdata:int64,1) (bdata,val(bsize:int32))`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`bdata:int64`; `0`; `1`; `val(bsize:int32)`]
                 S2N_HSL_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 1900),8) (conn,4280)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (bdata:int64,1))
                   ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN
    EXISTS_TAC `(bdata:int64,val(bsize:int32))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (word_add (conn:int64) (word 1900),8))
                   ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(conn:int64,4280)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (\w. ALL (nonoverlapping w) (regions:(int64#num)list) \/
             EX (contained w) ((live:H->(int64#num)list) h))
        [word_sub (sp:int64) (word (sk + n)),sk + n; tlsb:int64,36;
         bdata:int64,1; word_add conn (word 1900),8]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* the allocator keeps its state *)
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) s'` ASSUME_TAC THENL
   [hsl_with_asm (hsl_is_app "allocator_model") (fun am ->
     hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      hsl_with_asm hsl_is_agree (fun ag ->
       hsl_with_asm (fun th -> hsl_is_app "ALL" th &&
                               has_const_named "EX" (concl th) &&
                               has_const_named "contained" (concl th))
        (fun win ->
          ACCEPT_TAC(MATCH_MP S2N_HSL_HEAP_KEEP
            (CONJ am (CONJ hr (CONJ win ag))))))));
    ALL_TAC] THEN
  (* the entry facts of the stuffer in the form of the ghosts, and the     *)
  (* fields of handshake.io at s' *)
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_int_stuffer" th then
    W(fun (asl,_) ->
      let ghs = map snd (filter (fun (_,t) -> hsl_is_read_eq_s t) asl) in
      STRIP_ASSUME_TAC(REWRITE_RULE ghs (hsl_norm_stuffer_rule th)))
    else NO_TAC) THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s' =
    read (memory :> bytes64 (word_add conn (word 1872))) s` ASSUME_TAC THENL
   [HSL_CCS_SEND_KEEP_PROOF hsl_k64 `word_add (conn:int64) (word 1872)`;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_conj(concl th) && hsl_is_app "X0" th &&
                              has_const_named "MAX" (concl th)
                          then STRIP_ASSUME_TAC th else NO_TAC) THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s' =
    read (memory :> bytes32 (word_add conn (word 1880))) s` ASSUME_TAC THENL
   [HSL_CCS_SEND_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1880)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1884))) s' =
    read (memory :> bytes32 (word_add conn (word 1884))) s` ASSUME_TAC THENL
   [HSL_CCS_SEND_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1884)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1888))) s' =
    read (memory :> bytes8 (word_add conn (word 1888))) s` ASSUME_TAC THENL
   [HSL_CCS_SEND_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1888)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1896))) s' =
    read (memory :> bytes32 (word_add conn (word 1896))) s` ASSUME_TAC THENL
   [HSL_CCS_SEND_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1896)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s' =
    read (memory :> bytes8 (word_add conn (word 1908))) s` ASSUME_TAC THENL
   [HSL_CCS_SEND_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1908)`;
    ALL_TAC] THEN
  HSL_KEEPO_TAC HSL_CCS_SEND_KEEP_PROOF THEN
  RULE_ASSUM_TAC(fun th ->
    if has_const_named "bytelist" (concl th) &&
       has_const_named "SUC" (concl th)
    then REWRITE_RULE[ARITH_RULE `SUC 0 = 1`] th else th);;
(* the state of handshake.io after a handler that does not move or resize   *)
(* its blob (it may set bits of the flags byte other than 0 and 1, as the   *)
(* receiver of the Finished message does): s2n_int_hio for the messages of   *)
(* the trace of the call (the message of the handler is in flight)           *)

let HSL_HIO_KEEP_TAC =
  REWRITE_TAC[tls_g_tr; TLS_EV_MSGS_APPEND_CCS] THEN
  MATCH_MP_TAC S2N_HSL_INT_HIO_KEEP THEN EXISTS_TAC `s:armstate` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[BIT_WORD_OR; DIMINDEX_8; ARITH] THEN
    TRY(CONV_TAC TAUT); ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if hsl_is_app "s2n_int_hio" th
                        then ACCEPT_TAC(REWRITE_RULE[tls_g_tr] th)
                        else NO_TAC);;

let HSL_CCS_SEND_POST_TAC =
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `h:H` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISJ2_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      if hsl_is_app "X0" th && has_const_named "word" (concl th) &&
         (try rand(concl th) = `word 0:int64` with _ -> false)
      then ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  CONJ_TAC THENL [HSL_KEEPO_CLOSE_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_srv_io_ccs; s2n_srv_io_sending; LET_DEF; LET_END_DEF;
                LENGTH] THEN
    ASM_REWRITE_TAC[ARITH_RULE `SUC 0 = 1`; VAL_WORD_0; VAL_WORD_1;
                    LE_REFL; LE_0];
    REWRITE_TAC[S2N_HSL_INV_SPLIT] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TLS_INV_ABS_CCS_FLIGHT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[S2N_HSL_REST_CCS] THEN
      FIRST_ASSUM(fun th ->
        if hsl_is_app "s2n_hsl_rest" th then ACCEPT_TAC th else NO_TAC);
      (* the invariant of the stuffer handshake.io after the write *)
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF;
                  GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      ASM_REWRITE_TAC[VAL_WORD_0; VAL_WORD_1] THEN
      SUBGOAL_THEN
       `val(word(MAX (val(hwm:int32)) 1):int32) = MAX (val hwm) 1`
       SUBST1_TAC THENL
       [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
        MP_TAC(ISPEC `hwm:int32` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32; MAX] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
      HSL_HIO_KEEP_TAC]];;

(* the frame of the contract: the handler's frame with the window in place   *)
(* of its own stack region, inside the frame of the contract                 *)

let HSL_CCS_SEND_FRAME_TAC =
  SUBGOAL_THEN `EX (contained (bdata:int64,1)) (regions:(int64#num)list)`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(bdata:int64,1)`; `(bdata:int64,val(bsize:int32))`;
                   `regions:(int64#num)list`] S2N_HSL_EX_CONTAINED_SUB) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (word_add (conn:int64) (word 1900),8))
                   (regions:(int64#num)list)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(word_add (conn:int64) (word 1900),8)`;
                   `(conn:int64,4280)`; `regions:(int64#num)list`]
                  S2N_HSL_EX_CONTAINED_SUB) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> hsl_is_c_frame th) asl) in
    let c' = rator(rator(concl cth)) in
    let cwin = subst [`(word_sub (sp:int64) (word (sk + n)),sk + n)`,
                      `(word_sub (sp:int64) (word 176),176)`] c' in
    let sub = mk_comb(mk_comb(hsl_subsumed_tm, c'), cwin) in
    let stack_sub_tac =
      REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
      MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
      MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
      REWRITE_TAC[GSYM contained] THEN FIRST_ASSUM ACCEPT_TAC in
    SUBGOAL_THEN sub ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [stack_sub_tac; MATCH_ACCEPT_TAC SUBSUMED_REFL];
      ALL_TAC]) THEN
  W(fun (asl,w) ->
    let fc = rator(rator w) in
    let cth = snd(find (fun (_,th) -> hsl_is_c_frame th) asl) in
    let sub1 = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(concl th)))) = "subsumed"
      with _ -> false) asl) in
    let cwin = rand(concl sub1) in
    let sub2 = mk_comb(mk_comb(hsl_subsumed_tm, cwin), fc) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    SUBGOAL_THEN sub2 (fun sth ->
      ACCEPT_TAC (MATCH_MP S2N_HSL_SUBSUME_APPLY
        (CONJ (MATCH_MP S2N_HSL_SUBSUME_APPLY (CONJ cth sub1)) sth))) THEN
    ALLOC_SUBSUMED_TAC idem);;




(* ------------------------------------------------------------------------- *)
(* s2n_basic_ccs_recv, the handler of the client's change_cipher_spec record *)
(* (the payload of the record is in handshake.io: one byte, to be read).     *)
(* ------------------------------------------------------------------------- *)

let hsl_ccs_recv_thm =
  SPECL [`conn:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`;
         `wc:int32`; `b:byte`; `pc:num`; `ra:int64`; `sp:int64`;
         `imp "__tls_get_addr":int64`; `imp "memmove":int64`;
         `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
        S2N_BASIC_CCS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let HSL_CCS_RECV_INTRO_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hs_ccs_recv_contract_rep] THEN
  MAP_EVERY X_GEN_TAC [`sp:int64`; `ra:int64`; `h:H`; `g:tls_ghost`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `g:tls_ghost` TLS_GHOST_EX) THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list`
   (X_CHOOSE_THEN `tr:tls_ev list`
   (X_CHOOSE_THEN `fl:tls_ev list`
   (X_CHOOSE_THEN `ri:tls_rec list`
   (X_CHOOSE_THEN `ro:tls_rec list`
   (X_CHOOSE_THEN `R:byte list`
   (X_CHOOSE_THEN `rest:byte list`
   (X_CHOOSE_THEN `S:byte list`
   (X_CHOOSE_THEN `inp:byte list` SUBST_ALL_TAC))))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri;
                              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
                              tls_g_inp]) THEN
  REWRITE_TAC[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R;
              tls_g_rest; tls_g_S; tls_g_inp] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `fl:tls_ev list = [EvCcs T]`)) THEN
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_env_hyp" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC) THEN
  GHOST_INTRO_TAC `bdata:int64`
   `read (memory :> bytes64 (word_add conn
      (word s2n_connection__handshake__io__blob__data)))` THEN
  GHOST_INTRO_TAC `bsize:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__blob__size)))` THEN
  GHOST_INTRO_TAC `rc:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__read_cursor)))` THEN
  GHOST_INTRO_TAC `wc:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__write_cursor)))` THEN
  GHOST_INTRO_TAC `b:byte`
   `read (memory :> bytes8 (word_add (bdata:int64) (word(val(rc:int32)))))`;;

let HSL_CCS_RECV_PRE_FACTS_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_inv_send_in" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[S2N_HSL_INV_SPLIT] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hsl_rest" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in;
                                   s2n_srv_heap] th) else NO_TAC) THEN
  hsl_with_asm (hsl_is_app "s2n_hsl_hio_ok") (fun th ->
    let th' = REWRITE_RULE[s2n_hsl_hio_ok; LET_DEF; LET_END_DEF] th in
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
     (fun g1 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
     (fun g2 -> STRIP_ASSUME_TAC (REWRITE_RULE[g1;g2] th')))) THEN
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_ENV_GOT th)) THEN
  hsl_with_asm (hsl_is_app "allocator_model") (fun th ->
    hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      STRIP_ASSUME_TAC(MP (SPECL [`h:H`; `s:armstate`]
        (CONJUNCT1(REWRITE_RULE[allocator_model] th))) hr))) THEN
  hsl_with_asm hsl_is_all_live_blocks (fun allth ->
   hsl_with_asm (hsl_is_mem_of hsl_conn_v) (fun memc ->
   hsl_with_asm (hsl_is_mem_of hsl_bdata_v) (fun memb ->
     let cf = hsl_blockfacts allth memc (lhand(concl memc)) in
     let bf = hsl_blockfacts allth memb (lhand(concl memb)) in
     MAP_EVERY STRIP_ASSUME_TAC [cf; bf]))) THEN
  SUBGOAL_THEN `~((conn:int64,4280) = (bdata:int64,val(bsize:int32)))`
   ASSUME_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN
    FIRST_ASSUM(fun th -> if concl th = `~(bdata:int64 = conn)` then
                  MP_TAC th else NO_TAC) THEN MESON_TAC[];
    ALL_TAC] THEN
  hsl_with_asm hsl_is_pairwise_nov (fun pw ->
   hsl_with_asm (hsl_is_mem_of hsl_conn_v) (fun memc ->
   hsl_with_asm (hsl_is_mem_of hsl_bdata_v) (fun memb ->
   hsl_with_asm (fun th -> is_neg (concl th) && is_eq(rand(concl th)) &&
                            is_pair(lhand(rand(concl th)))) (fun neq ->
     ASSUME_TAC (MATCH_MP S2N_HSL_PAIRWISE_NONOV
       (CONJ pw (CONJ memc (CONJ memb neq)))))))) THEN
  W(fun (asl,_) ->
    let alls = filter hsl_is_all_nov_regions (map snd asl) in
    let exc = snd(find (fun (_,th) -> hsl_is_ex_contained hsl_conn_v th) asl)
    and exb = snd(find (fun (_,th) -> hsl_is_ex_contained hsl_bdata_v th)
                       asl) in
    MAP_EVERY (fun a -> MAP_EVERY (fun ex ->
      ASSUME_TAC (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ ex a)))
      [exc; exb]) alls) THEN
  (* the invariant of the stuffer handshake.io in the form of the ghosts *)
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_int_stuffer" th then
    W(fun (asl,_) ->
      let ghs = map snd (filter (fun (_,t) -> hsl_is_read_eq_s t) asl) in
      STRIP_ASSUME_TAC(REWRITE_RULE ghs (hsl_norm_stuffer_rule th)))
    else NO_TAC);;

let HSL_CCS_RECV_ANT_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN HSL_CCS_RECV_PRE_FACTS_TAC THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      HSL_NOVLIST_TAC; HSL_NOVLIST_TAC;
      HSL_NOWRAP_TAC hsl_conn_v;
      FIRST_ASSUM ACCEPT_TAC;
      ASM_ARITH_TAC;
      ASM_REWRITE_TAC[];
      HSL_NOWRAP_TAC hsl_bdata_v;
      HSL_NOVLIST_TAC; HSL_NOVLIST_TAC];
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* the state s' after the handler *)

let hsl_ccs_recv_w' =
  `[word_sub (sp:int64) (word 112),112; word_add conn (word 1896),4;
    tlsb:int64,36]`;;

let HSL_CCS_RECV_KEEP_PROOF kth a =
  MP_TAC(SPECL [hsl_ccs_recv_w'; a; `s:armstate`; `s':armstate`] kth) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [HSL_NOVLIST_TAC;
      FIRST_ASSUM(fun th -> if hsl_is_w'_frame th then ACCEPT_TAC th
                            else NO_TAC)];
    DISCH_THEN ACCEPT_TAC];;

let HSL_CCS_RECV_AFTER_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  HSL_CCS_RECV_PRE_FACTS_TAC THEN
  (* the frame of the theorem as the regions W' *)
  SUBGOAL_THEN
   `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r)
       [word_sub sp (word 112),112; word_add conn (word 1896),4;
        tlsb:int64,36])) s s'` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if hsl_is_c_frame th then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_sub (sp:int64) (word 112),112)
              (word_sub sp (word (sk + n)),sk + n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:int64. ALL (nonoverlapping (a,1))
      [word_sub sp (word (sk + n)),sk + n; tlsb:int64,36;
       word_add conn (word 1896),4]
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`
   ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    MP_TAC(SPECL [hsl_ccs_recv_w'; `a:int64`; `s:armstate`; `s':armstate`]
                 hsl_k8) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
         [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
          MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
          EXISTS_TAC `(word_sub (sp:int64) (word (sk + n)),sk + n)` THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        FIRST_ASSUM(fun th -> if hsl_is_w'_frame th then ACCEPT_TAC th
                              else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  hsl_with_asm (hsl_is_app "s2n_hsl_blind") (fun bth ->
    hsl_with_asm hsl_is_agree (fun ag ->
      ASSUME_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
        (MP (SPEC `s':armstate` (REWRITE_RULE[s2n_hsl_blind] bth)) ag)))) THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 1896),4) (conn,4280)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (word_add (conn:int64) (word 1896),4))
                   ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(conn:int64,4280)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (\w. ALL (nonoverlapping w) (regions:(int64#num)list) \/
             EX (contained w) ((live:H->(int64#num)list) h))
        [word_sub (sp:int64) (word (sk + n)),sk + n; tlsb:int64,36;
         word_add conn (word 1896),4]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) s'` ASSUME_TAC THENL
   [hsl_with_asm (hsl_is_app "allocator_model") (fun am ->
     hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      hsl_with_asm hsl_is_agree (fun ag ->
       hsl_with_asm (fun th -> hsl_is_app "ALL" th &&
                               has_const_named "EX" (concl th) &&
                               has_const_named "contained" (concl th))
        (fun win ->
          ACCEPT_TAC(MATCH_MP S2N_HSL_HEAP_KEEP
            (CONJ am (CONJ hr (CONJ win ag))))))));
    ALL_TAC] THEN
  (* the fields of handshake.io at s' *)
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s' =
    read (memory :> bytes64 (word_add conn (word 1872))) s` ASSUME_TAC THENL
   [HSL_CCS_RECV_KEEP_PROOF hsl_k64 `word_add (conn:int64) (word 1872)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s' =
    read (memory :> bytes32 (word_add conn (word 1880))) s` ASSUME_TAC THENL
   [HSL_CCS_RECV_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1880)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1884))) s' =
    read (memory :> bytes32 (word_add conn (word 1884))) s` ASSUME_TAC THENL
   [HSL_CCS_RECV_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1884)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1888))) s' =
    read (memory :> bytes8 (word_add conn (word 1888))) s` ASSUME_TAC THENL
   [HSL_CCS_RECV_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1888)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s' =
    read (memory :> bytes8 (word_add conn (word 1908))) s` ASSUME_TAC THENL
   [HSL_CCS_RECV_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1908)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1900))) s' =
    read (memory :> bytes32 (word_add conn (word 1900))) s` ASSUME_TAC THENL
   [HSL_CCS_RECV_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1900)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1904))) s' =
    read (memory :> bytes32 (word_add conn (word 1904))) s` ASSUME_TAC THENL
   [HSL_CCS_RECV_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1904)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s' =
    read (memory :> bytes8 (word_add conn (word 1908))) s` ASSUME_TAC THENL
   [HSL_CCS_RECV_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1908)`;
    ALL_TAC];;

let hsl_is_post_cond th =
  try is_cond(concl th) && has_const_named "X0" (concl th) with _ -> false;;

(* the postcondition: with no byte left the result is -1; with the byte 1   *)
(* the cursor advanced by one (so that the invariant of the stuffer holds   *)
(* again) and the result is 0; with another byte the result is -1           *)

let HSL_CCS_RECV_POST_TAC =
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `h:H` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + 1` THENL
   [DISJ1_TAC THEN
    hsl_with_asm hsl_is_post_cond (fun th ->
     hsl_with_asm (hsl_asm_is `val(wc:int32) < val(rc:int32) + 1`) (fun c ->
      ACCEPT_TAC (CONJUNCT1 (REWRITE_RULE[c] th))));
    ALL_TAC] THEN
  ASM_CASES_TAC `[b:byte] = s2n_ccs_tls_change_cipher_spec` THENL
   [DISJ2_TAC THEN
    hsl_with_asm hsl_is_post_cond (fun th ->
     hsl_with_asm (hsl_asm_is `~(val(wc:int32) < val(rc:int32) + 1)`)
      (fun c ->
       hsl_with_asm (hsl_asm_is `[b:byte] = s2n_ccs_tls_change_cipher_spec`)
        (fun c2 -> STRIP_ASSUME_TAC (REWRITE_RULE[c; c2] th)))) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[S2N_HSL_INV_SPLIT] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF;
                  GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      SUBGOAL_THEN `val(word_add (rc:int32) (word 1)) = val rc + 1`
       ASSUME_TAC THENL
       [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_32] THEN
        MATCH_MP_TAC MOD_LT THEN
        MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_ARITH_TAC;
      HSL_HIO_KEEP_TAC];
    DISJ1_TAC THEN
    hsl_with_asm hsl_is_post_cond (fun th ->
     hsl_with_asm (hsl_asm_is `~(val(wc:int32) < val(rc:int32) + 1)`)
      (fun c ->
       hsl_with_asm
        (hsl_asm_is `~([b:byte] = s2n_ccs_tls_change_cipher_spec)`)
        (fun c2 ->
          ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (REWRITE_RULE[c; c2] th))))))];;

(* the frame of the contract: the handler's frame with the window in place   *)
(* of its own stack region, inside the frame of the contract                 *)

let HSL_STACK_SUB_TAC =
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  REWRITE_TAC[GSYM contained] THEN FIRST_ASSUM ACCEPT_TAC;;

let HSL_CCS_RECV_FRAME_TAC =
  SUBGOAL_THEN `EX (contained (word_add (conn:int64) (word 1896),4))
                   (regions:(int64#num)list)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(word_add (conn:int64) (word 1896),4)`;
                   `(conn:int64,4280)`; `regions:(int64#num)list`]
                  S2N_HSL_EX_CONTAINED_SUB) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> hsl_is_c_frame th) asl) in
    let c' = rator(rator(concl cth)) in
    let cwin = subst [`(word_sub (sp:int64) (word (sk + n)),sk + n)`,
                      `(word_sub (sp:int64) (word 112),112)`] c' in
    let sub = mk_comb(mk_comb(hsl_subsumed_tm, c'), cwin) in
    SUBGOAL_THEN sub ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [HSL_STACK_SUB_TAC; MATCH_ACCEPT_TAC SUBSUMED_REFL];
      ALL_TAC]) THEN
  W(fun (asl,w) ->
    let fc = rator(rator w) in
    let cth = snd(find (fun (_,th) -> hsl_is_c_frame th) asl) in
    let sub1 = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(concl th)))) = "subsumed"
      with _ -> false) asl) in
    let cwin = rand(concl sub1) in
    let sub2 = mk_comb(mk_comb(hsl_subsumed_tm, cwin), fc) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    SUBGOAL_THEN sub2 (fun sth ->
      ACCEPT_TAC (MATCH_MP S2N_HSL_SUBSUME_APPLY
        (CONJ (MATCH_MP S2N_HSL_SUBSUME_APPLY (CONJ cth sub1)) sth))) THEN
    ALLOC_SUBSUMED_TAC idem);;
