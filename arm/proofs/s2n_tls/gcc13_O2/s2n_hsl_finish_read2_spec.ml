(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The statement of the lift of s2n_finish_read to the invariant of the      *)
(* drivers, VERSION 2 (TO BE PROVED: the statement is assumed; the proof is  *)
(* a lift of the five callees of the function to the invariant, in           *)
(* s2n_hsl_finish_read_lift.ml and s2n_contracts_discharged_hsfr.ml). It is  *)
(* the contract of s2n_hsl_finish_read_spec.ml (the call that                *)
(* s2n_handshake_message_process makes at offset 676 after a receive handler *)
(* has returned: the same environment, the same post, the same frame, the    *)
(* same numeric antecedent 2080 <= n) with four changes to its               *)
(* precondition, found when the proof was planned against the invariant:     *)
(*                                                                           *)
(*  (a) the fact that the handshake bytes of the records read hold nothing   *)
(*      beyond the messages of the trace and the message m (tls_hb of the    *)
(*      trace with m is empty) is replaced by the view of the trace BEFORE   *)
(*      the message with the unprocessed bytes m and nothing sent in part:   *)
(*      tls_view_mid P cfg ss tr ri ro R rest S m st F, which s2n_handshake_ *)
(*      message_process holds at its loop (it gives the old fact). The       *)
(*      invariant at the return of a receive handler (s2n_srv_inv_send_in)   *)
(*      has the view of the trace with m for the flag part = T (a message in *)
(*      flight), and the post needs the view for the flag F: the records     *)
(*      written are complete for the trace, which tls_ro_ok T does not say;  *)
(*  (b) s2n_srv_fl_pos conn tr [EvMsg T m] s, the position of the message in *)
(*      the tables: the entry of the row of the handshake type at the        *)
(*      message number is the event of m (s2n_rel_progress of the number     *)
(*      plus 1 and the trace with m). The post has the number advanced and   *)
(*      s2n_srv_fields_in for the trace with m, and the secrets that the     *)
(*      function derives depend on the type of that entry (the resumption    *)
(*      master secret for the client's Finished): neither follows from the   *)
(*      invariant, which relates the number to the trace without m;          *)
(*  (c) the bytes required_hash_algs say that the hash of the PRF of the     *)
(*      stored suite is the only one required. s2n_int_hashes asks for it    *)
(*      once the TRACE has a message; at the first ClientHello the trace is  *)
(*      empty (the hello is in flight), so the invariant does not say it,    *)
(*      and the function adds the message to every required hash state: the *)
(*      post (the trace with the hello) has only the state of the PRF with   *)
(*      the bytes of the transcript. The chain of the handler of the hello   *)
(*      establishes the bytes; the post of the contract of the handler       *)
(*      (s2n_srv_inv_send_in) forgets them.                                  *)
(*                                                                           *)
(*  (d) the entry of the tables at the position of the connection is one     *)
(*      that the client writes in a handshake record (the writer is 'C' =    *)
(*      67 and the record type is TLS_HANDSHAKE) and has the type of the     *)
(*      message m (the first byte of m is the message type of the entry),    *)
(*      as the code of s2n_handshake_message_process has found when it       *)
(*      calls the handler through the entry (S2N_MP_ENTRY_EVENT of           *)
(*      s2n_mp_entry_spec.ml has the first two as premises). With the rows   *)
(*      of the types 35 and 51 the entry is then the ClientHello or the      *)
(*      client's Finished: that is the kind of the message (the secrets and  *)
(*      the keys that the function makes available differ) and the place of  *)
(*      the entry in its row (the message number advances by one);           *)
(*                                                                           *)
(*  (e) the abstract position of the message: tls_srv_next_event of the      *)
(*      trace before m and the event of the message type of m, the fact that *)
(*      the contract of the receive handler has in its antecedent (the call  *)
(*      of the handler through the entry has it). The secrets, the record    *)
(*      layer and the keys of the post depend on the messages of the trace   *)
(*      BEFORE m (a ClientHello: no ServerHello sent and no Finished, the    *)
(*      client's Finished: the server's Finished sent), which the machine of *)
(*      RFC 8446, A.2 gives with the next event (TLS_NEXT_RECVFIN_FACTS,     *)
(*      S2N_HCP_SHAPE_FIELDS of the lift of the hello) and the invariant     *)
(*      does not give without a run analysis of the trace;                   *)
(*                                                                           *)
(* The other conjuncts of the precondition are those of the first version:   *)
(*  - the message m is in handshake.io (s2n_srv_io_sending), the record is   *)
(*    consumed (s2n_drv_in_rec with no bytes left, s2n_drv_buf_in), nothing  *)
(*    is in rest, the handshake is not complete before m, and managed_recv_  *)
(*    io is clear (bit 8 of the first word of the connection: with it set    *)
(*    s2n_advance_message writes the byte at offset 4 of the receive IO      *)
(*    context, outside every frame of the statements).                       *)
(*                                                                           *)
(* WHAT THE LEMMA SAYS, in words: for every environment of the top-level     *)
(* statement and every state of a server connection inside the call of       *)
(* s2n_handshake_message_process in which a receive handler has just         *)
(* returned 0 with the message m the whole of the unprocessed handshake      *)
(* bytes, a call of s2n_finish_read returns with the heap of the allocator   *)
(* and either fails (-1) or returns 0 in the state of the loop of message_   *)
(* process with the message in the trace: s2n_drv_inv_mid for the ghost      *)
(* state of the trace with the event of m appended and nothing in flight,    *)
(* handshake.io empty (the wipe of step 2 of the function), the transcript   *)
(* hashes that have absorbed m (step 1), the secrets and the record keys     *)
(* that the message makes available (steps 3 and 4: for the client's         *)
(* Finished the resumption master secret and the application keys of the     *)
(* client) and the message number advanced (step 5, s2n_srv_pos_ok: with     *)
(* the TLS 1.3 machine the number is at least 1). The record stays consumed. *)
(*                                                                           *)
(* THE FRAME is that of the contracts of the handlers: the stack window, the *)
(* thread-local block, AWS-LC's region, errno and the regions of the         *)
(* allocator.                                                                *)
(*                                                                           *)
(* WHERE THE PROOF COMES FROM. The five callees, each at the invariant:      *)
(* s2n_handshake_transcript_update (the hashes), s2n_stuffer_wipe (on        *)
(* handshake.io), s2n_tls13_secrets_update (the secrets), s2n_tls13_key_     *)
(* schedule_update with the contract of the server key schedule (the keys),  *)
(* s2n_advance_message (the message number). The committed theorem of        *)
(* s2n_finish_read is not used: for TLS 1.3 its postcondition has only a     *)
(* frame for the hash states, and its key schedule step has no keep clause.  *)
(* ========================================================================= *)


needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_finish_read"; "s2n_connection_size"; "libs2n_tls_size";
   "s2n_connection__handshake__required_hash_algs";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number"; "TLS_HANDSHAKE"];;

let s2n_hs_finish_read_contract2 = new_definition
 `s2n_hs_finish_read_contract2 (n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
    (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
      (sctx:int64)
    (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
    (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
    (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
    (dh:tls_dhf) (ptv:num->byte list->bool) (kct:num->byte list->num->byte
    list) (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N) (SIGN:evp_sign_ctx->byte list->num->byte
    list) (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64)
    (tt:int64) (P:tls_prims) (cfg:tls_cfg) <=>
    !stackpointer returnaddress (h:H) g (m:byte list).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = [EvMsg T m] /\ tls_g_rest g = [] /\
     (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g) m st F) /\
     ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2) /\
     tls_srv_next_event (tls_g_tr g) (s2n_hsl_recv_ev (HD m))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_finish_read) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
                 outpf live h g s /\
               s2n_srv_io_sending conn m s /\
               s2n_drv_in_rec conn (tls_g_ri g) [] s /\
               s2n_drv_buf_in conn s /\
               s2n_srv_fl_pos conn (tls_g_tr g) (tls_g_fl g) s /\
               ALL (\a. ~(read (memory :> bytes8
                            (word_add conn (word
                              (s2n_connection__handshake__required_hash_algs
                               + a)))) s = word 0) <=>
                        a = tls_suite_prf (s2n_conn_suite conn s))
                   [1; 2; 3; 4; 5; 6; 7] /\
               (let t = val(read (memory :> bytes32 (word_add conn
                              (word s2n_connection__handshake__handshake_type)
                              )) s)
                and mn = val(read (memory :> bytes32 (word_add conn
                              (word s2n_connection__handshake__message_number)
                              )) s) in
                ~(m = []) /\
                tls13_sm_writer_gcc13_O2
                  (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67 /\
                tls13_sm_record_type_gcc13_O2
                  (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_HANDSHAKE /\
                HD m = word(tls13_sm_message_type_gcc13_O2
                  (EL mn (tls13_handshake_row_gcc13_O2 t)))) /\
               ~bit 8 (read (memory :> bytes32 conn) s))
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     read X0 s = word 0 /\
                     s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv
                       aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol
                       inpf outpf live h'
                       (TlsGhost (tls_g_ss g)
                                 (APPEND (tls_g_tr g) [EvMsg T m]) []
                                 (tls_g_ri g) (tls_g_ro g) (tls_g_R g)
                                 (tls_g_rest g) (tls_g_S g) (tls_g_inp g))
                       [] [] s /\
                     s2n_srv_pos_ok conn s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* the lemma: the contract for the message of a receive handler, version 2  *)

let S2N_HSL_FINISH_READ_CONTRACT2_STMT =
 `!(n:num) (cbw:num) (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
   (sk:num) (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
   (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
   (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
   (sctx:int64) (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
   (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
   (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
   (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
   (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
   (dh:tls_dhf) (ptv:num->byte list->bool)
   (kct:num->byte list->num->byte list) (kss:num->byte list->num->byte list)
   (pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
   (mpc:num->int64->int64) (ksz:num->int32) (sko:num->N)
   (SIGN:evp_sign_ctx->byte list->num->byte list) (dps:num->int32#int32)
   (xv:num->int64->x509_obj option) (xo:num->X) (dhv:num->int64->bool)
   (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64) (tt:int64) (P:tls_prims)
   (cfg:tls_cfg).
     2080 <= n
     ==> s2n_hs_finish_read_contract2 n cbw pc imp hs12 sm12 sk tlsb ea el ev
         ka kl conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx
         inpf outpf intr regions align heap_repr live alloc free mdr mo mds H
         HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss
         pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg`;;

let S2N_HSL_FINISH_READ_CONTRACT2 =
  assume_spec S2N_HSL_FINISH_READ_CONTRACT2_STMT;;

let () = if frees S2N_HSL_FINISH_READ_CONTRACT2_STMT <> []
         then failwith "S2N_HSL_FINISH_READ_CONTRACT2_STMT: free variables";;
