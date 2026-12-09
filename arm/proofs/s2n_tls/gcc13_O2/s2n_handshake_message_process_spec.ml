(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_message_process(conn) in the image (a clone of the static   *)
(* function of s2n_handshake_io.c, specialised to its one caller) processes  *)
(* the handshake messages of the record that s2n_handshake_read_io has read: *)
(* the fragment of the record is in the stuffer in (the 5 bytes of the       *)
(* header are in header_in), and handshake.io holds the incomplete message   *)
(* that earlier records left, if any; the result is 0 or -1. If conn is NULL *)
(* the error S2N_ERR_NULL is reported (the statement assumes it is not). If  *)
(* in has nothing to read the record is wiped and the result is 0. Otherwise *)
(* it loops over the messages: the record type of the current entry of the   *)
(* table of the state machine must not be application data (an error:        *)
(* BAD_MESSAGE); if fewer than 4 bytes (a header) are in handshake.io, as    *)
(* many bytes of in as the header lacks are copied there, and if in does not *)
(* have that many all of in is copied, the record is wiped (s2n_record_wipe) *)
(* and the result is 0 (the message goes on in the next record); the header  *)
(* is then parsed (s2n_handshake_parse_header: the type and the length, at   *)
(* most 65536, else BAD_MESSAGE), as many bytes of in as the message lacks   *)
(* are copied to handshake.io, and if the message is not complete the        *)
(* stuffer is re-read (its read cursor back to 0), the record is wiped and   *)
(* the result is 0; for a message that is complete: a hello request (type 0) *)
(* is validated and dropped (an error for a server), the current entry of    *)
(* the table must have the record type handshake, the expected message type  *)
(* must be that of the message (else BAD_MESSAGE), and the writer of the     *)
(* entry must not be this side (else BAD_MESSAGE); then the handler of the   *)
(* entry for the mode of the connection (for a server: the ClientHello and   *)
(* the client's Finished) is called through the relocated pointer of the     *)
(* table with the body of the message in handshake.io (an error of it        *)
(* applies the error blinding and the result is -1), the event checkpoint is *)
(* sent and s2n_finish_read hashes the message into the transcript, wipes    *)
(* handshake.io, derives the secrets, installs the record keys and advances  *)
(* the message number (a failure of it is -1). If in has more bytes the loop *)
(* goes on with the next message, else the record is wiped and the result is *)
(* 0.                                                                        *)
(*                                                                           *)
(* The precondition has s2n_srv_pos_ok (D1b-vi): sm = 2 ==> 1 <= mn at the   *)
(* state of the call. The invariant inside a handler does not have it, and   *)
(* the exits that process no message keep the two fields, so the head        *)
(* invariant of their postcondition needs it. Every caller has it: the head  *)
(* states of the driver and the states after s2n_finish_read (its contract   *)
(* says so).                                                                 *)
(*                                                                           *)
(* The statement is for the state of the call after the record has been      *)
(* read: the ghost state g has the record in the records read ri and its     *)
(* bytes in the bytes read R, nothing in rest, and the unprocessed handshake *)
(* bytes u = hb ++ d (hb: the incomplete message in handshake.io, d: the     *)
(* fragment in in) beyond the messages of the trace, which tls_view_mid      *)
(* (tls_view_mid of tls13_server_iter.ml) says: the view of the trace and of *)
(* the records without the condition that the bytes beyond the messages are  *)
(* an incomplete tail. s2n_drv_inv_mid is the invariant at that state (and   *)
(* at the head of the loop over the messages, with the bytes left in in: the *)
(* measure of the loop is the length of d). The postcondition                *)
(* (s2n_drv_mp_post) has two outcomes: result 0: the complete messages of u  *)
(* are in the trace and the incomplete tail is in handshake.io (the          *)
(* invariant at the next head, tls_cont and tls_mp_shape; nothing else of    *)
(* the ghost state changes: the record is already in ri); result -1: the     *)
(* call failed (an error that is not of the type blocked: nothing here reads *)
(* the callbacks), with tls_step to a state of the outcome failed (the       *)
(* messages accepted before the one that the call rejected are in the trace: *)
(* the rejected message and what follows it in its record are bytes of the   *)
(* view that the failed outcome does not constrain). A ClientHello that the  *)
(* handler found in a class X1 to X6 leaves through s2n_drv_escape (the      *)
(* receive handler need not return with the invariant), as does a record     *)
(* whose first message is followed by at least one more byte of the record   *)
(* (the class X9, TLS_X9_OF_MID; for a ClientHello and the beginning of      *)
(* another message it is the echo X7: the tail stays in handshake.io, and    *)
(* the loop of s2n_negotiate_impl then takes that tail for a message that it *)
(* is sending). A message whose size, 4 + its declared length, is above the  *)
(* capacity of handshake.io (the class X10, TLS_X10_OF_MID) leaves through   *)
(* the escape as well: with ~tls_srv_exit the copies of its bytes into       *)
(* handshake.io do not grow the stuffer (TLS_HS_FITS_OF_MID,                 *)
(* S2N_INT_HIO_CAP). A handler or s2n_finish_read that returns a failure     *)
(* leaves through s2n_drv_ufail (the sites at offsets 584 and 680 of this    *)
(* function, toplevel_drivers.ml: the statements of the callees do not give  *)
(* the error code, so that the failed clause of the postcondition cannot be  *)
(* proved after them; the state right after the failed call is the end of    *)
(* the claim).                                                               *)
(*                                                                           *)
(* THE PRECONDITION beyond the invariant (the review of the first proof      *)
(* attempt). (1) The server reads at the entry (tls_srv_reads: it waits for  *)
(* the client, nothing is in flight and no change_cipher_spec record is owed *)
(* after a HelloRetryRequest) and everything written has been sent (tls_g_S  *)
(* g = tls_g_wire P g), as in the statement of s2n_handshake_read_io:        *)
(* TLS_MP_HEAD_OK, which gives the head invariant at the return, needs them. *)
(* With the case split of the proof on the exit classes (~tls_srv_exit:      *)
(* otherwise the call leaves through s2n_drv_escape) the unprocessed bytes   *)
(* hb ++ d are exactly one complete message or an incomplete tail (a         *)
(* complete message followed by one more byte is the class X9), so that the  *)
(* back edge of the loop, from offset 696 to offset 80, is never taken and   *)
(* the proof needs no induction on the length of d. (2) The shape of the     *)
(* record in `in` is in s2n_drv_inv_mid (s2n_drv_in_rec of                   *)
(* toplevel_drivers.ml): the write cursor of header_in is 5, the write       *)
(* cursor of `in` is the length of the content of the last record of ri      *)
(* (which is not empty), so that at the call of a handler, when all the      *)
(* bytes of the record have been read, the cursors of `in` are equal to it,  *)
(* as the contracts of the handlers ask (s2n_srv_pending_in_h:               *)
(* s2n_srv_record_consumed); `in` is not alloced (it is a view of buffer_in: *)
(* s2n_record_wipe, called at the end, assumes it). (3) buffer_in has        *)
(* nothing left to read (s2n_drv_buf_in: read cursor = write cursor), so     *)
(* that after the wipe of the record the pending input is empty (rest = []); *)
(* receive buffering is off in scope (s2n_cfg_ok of toplevel_mem.ml pins the *)
(* bit 5 of s2n_connection__recv_buffering to 0): the callback is asked for  *)
(* the bytes that the record lacks and no more. The statement of the entry   *)
(* and that of the loop (the label at offset 80) have, in addition, the      *)
(* shape of the record read: it is the last of tls_g_ri g, a handshake       *)
(* record (type 22) with the content d, the whole of it (ri' are the earlier *)
(* records, p the protection), and the read cursor of `in` is 0, so that the *)
(* write cursor of `in` is the length of d: the argument of the class X9     *)
(* (TLS_X9_OF_MID, TLS_X9_OF_PEND) needs the view with that record and d its *)
(* whole content, which the invariant alone does not give at a head with a   *)
(* read cursor above 0 (it ties d only to the bytes of `in` from the read    *)
(* cursor); such a head, that of the second message of a record, is not a    *)
(* state of the statement of the loop.                                       *)
(*                                                                           *)
(* S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2_STMT is the statement of the  *)
(* label at the head of the loop over the messages (offset 80: the registers *)
(* of the loop, the cursors of in, the invariant of the state with the bytes *)
(* d left in in and the bytes hb in handshake.io): each pass takes one       *)
(* complete message from hb ++ d (or all of it into handshake.io when it is  *)
(* incomplete) and ends the call or comes back to the head with the rest. It *)
(* has the hypotheses of the main statement (the server reads, S = wire, the *)
(* shape of the record read: the binders ri' and p, the read cursor 0) and   *)
(* keeps the bound n on the length of d, which an induction would use. Under *)
(* ~tls_srv_exit a pass never comes back to the head (the precondition       *)
(* above, (1)), so that this head is reached once, from the entry of the     *)
(* function, and the proof of the main statement uses the statement as that  *)
(* of the label at offset 80.                                                *)
(*                                                                           *)
(* The window of the statement is 130720 bytes (the frame of                 *)
(* s2n_handshake_read_io, 112 bytes, below its 130832) and the handlers are  *)
(* called with n = 130624. The callbacks use at most 120000 bytes of stack.  *)
(* The hypotheses on the handlers are s2n_drv_hyps_mp: the repaired          *)
(* contracts (s2n_hsl_defs.ml) of the receive handlers of the ClientHello    *)
(* and of the client's Finished, each with its foot (ft_ch, ft_cfin: a       *)
(* universally quantified predicate, with the hypothesis that it holds at    *)
(* every state that satisfies the antecedent of the contract: toplevel_      *)
(* drivers.ml). It writes the stack window, the thread-local block, the      *)
(* region of AWS-LC, errno and the regions of the allocator, not the         *)
(* callbacks' region and not *blocked.                                       *)
(*                                                                           *)
(* THE REGISTERS. The states of the postcondition that are inside the        *)
(* function or its callees (the escape, the continuations after a failure)   *)
(* have the callee-saved registers X19 to X29 and SP at values that differ   *)
(* from those of the entry: the frame lets them change, as the frames of the *)
(* statements between labels do, and the postcondition says that at the      *)
(* RETURN they are those of the entry: x19_0 to x28_0 and x29_0 are the      *)
(* values at the entry of X19 to X28 and X29, SP is the stack pointer of the *)
(* call and X30 the return address. That is what the preservation of the     *)
(* callee-saved registers means for a statement with unclaimed states; at    *)
(* the states that are not returns nothing is claimed about them. The        *)
(* statement of the loop (the label at offset 80) has the same ghosts,       *)
(* x19_0 to x28_0 and x29_0, and the same frame: the code never writes X27   *)
(* and X28, so that at the label they are still x27_0 and x28_0 (the         *)
(* precondition) and at the return they are (the postcondition); the         *)
(* others are saved at the entry and restored at the return.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_message_process"; "libs2n_tls_size"; "data_handshakes";
   "data_tls13_state_machine"; "s2n_connection__in__read_cursor";
   "s2n_connection__in__write_cursor"];;

let S2N_HANDSHAKE_MESSAGE_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   g (hb:byte list) (d:byte list) (ri':tls_rec list) (p:bool) x29_0 x19_0
     x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0.
     s2n_srv_env_hyp pc imp sk 130720 cbw stackpointer tlsb ea el ev ka kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_mp 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_message_process) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X29 s = x29_0 /\ read X19 s = x19_0 /\
               read X20 s = x20_0 /\ read X21 s = x21_0 /\
               read X22 s = x22_0 /\ read X23 s = x23_0 /\
               read X24 s = x24_0 /\ read X25 s = x25_0 /\
               read X26 s = x26_0 /\ read X27 s = x27_0 /\
               read X28 s = x28_0 /\
               read X0 s = conn /\ read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                 cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h g hb d s /\
               s2n_srv_pos_ok conn s /\
               tls_srv_reads P cfg g /\ tls_g_S g = tls_g_wire P g /\
               tls_g_ri g = APPEND ri' [TlsRec (word 22) d p] /\
               val(read (memory :> bytes32 (word_add conn
                 (word s2n_connection__in__read_cursor))) s) = 0)
          (\s. (read PC s = returnaddress /\ read SP s = stackpointer /\
                read X29 s = x29_0 /\ read X30 s = returnaddress /\
                read X19 s = x19_0 /\ read X20 s = x20_0 /\
                read X21 s = x21_0 /\ read X22 s = x22_0 /\
                read X23 s = x23_0 /\ read X24 s = x24_0 /\
                read X25 s = x25_0 /\ read X26 s = x26_0 /\
                read X27 s = x27_0 /\ read X28 s = x28_0 /\
                ?g'. s2n_drv_mp_post pc imp hs12 sm12 pkv ka kl mds mdr blkv
                       aeadv cipv kv P cfg fair_r fair_w conn recvf sendf rctx
                       sctx tlsb io iol inpf outpf heap_repr live g
                       (APPEND hb d) g' s) \/
               s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s \/
               s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130720)),sk + 130720);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   g (hb:byte list) (d:byte list) (ri':tls_rec list) (p:bool) x29_0 x19_0
     x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num).
     s2n_srv_env_hyp pc imp sk 130720 cbw stackpointer tlsb ea el ev ka kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_mp 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_message_process + 80) /\
               read SP s = word_sub stackpointer (word 96) /\
               read X29 s = word_sub stackpointer (word 96) /\
               read X19 s = conn /\
               read X20 s = word(pc + data_handshakes) /\
               read X21 s = word(pc + data_tls13_state_machine + 504) /\
               read X22 s = word(pc + 1073152) /\
               read X23 s = word(pc + data_tls13_state_machine) /\
               read X24 s = word(pc + 1138688) /\
               read X27 s = x27_0 /\ read X28 s = x28_0 /\
               read W2 s = read (memory :> bytes32 (word_add conn
                 (word s2n_connection__in__write_cursor))) s /\
               read W3 s = read (memory :> bytes32 (word_add conn
                 (word s2n_connection__in__read_cursor))) s /\
               read (memory :> bytes64 (word_sub stackpointer (word 96))) s =
                 x29_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 88))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_sub stackpointer (word 80))) s =
                 x19_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s =
                 x20_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 64))) s =
                 x21_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 56))) s =
                 x22_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s =
                 x23_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s =
                 x24_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s =
                 x25_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s =
                 x26_0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                 cipv kv P cfg
                 conn recvf sendf rctx sctx io iol inpf outpf live h g hb d s
                   /\
               s2n_srv_pos_ok conn s /\
               tls_srv_reads P cfg g /\ tls_g_S g = tls_g_wire P g /\
               tls_g_ri g = APPEND ri' [TlsRec (word 22) d p] /\
               val(read (memory :> bytes32 (word_add conn
                 (word s2n_connection__in__read_cursor))) s) = 0 /\
               LENGTH d <= n)
          (\s. (read PC s = returnaddress /\ read SP s = stackpointer /\
                read X29 s = x29_0 /\ read X30 s = returnaddress /\
                read X19 s = x19_0 /\ read X20 s = x20_0 /\
                read X21 s = x21_0 /\ read X22 s = x22_0 /\
                read X23 s = x23_0 /\ read X24 s = x24_0 /\
                read X25 s = x25_0 /\ read X26 s = x26_0 /\
                read X27 s = x27_0 /\ read X28 s = x28_0 /\
                ?g'. s2n_drv_mp_post pc imp hs12 sm12 pkv ka kl mds mdr blkv
                       aeadv cipv kv P cfg fair_r fair_w conn recvf sendf rctx
                       sctx tlsb io iol inpf outpf heap_repr live g
                       (APPEND hb d) g' s) \/
               s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s \/
               s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130720)),sk + 130720);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;


let () =
  List.iter (fun (n,t) ->
      if frees t <> [] then failwith ("s2n_handshake_message_process: " ^ n ^ "
        has frees");
      let tvs = map dest_vartype (type_vars_in_term t) in
      if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"]
         <> [] then
        failwith ("s2n_handshake_message_process: " ^ n ^ " has invented type
          variables"))
   ["S2N_HANDSHAKE_MESSAGE_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT",
     S2N_HANDSHAKE_MESSAGE_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;
    "S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2_STMT",
     S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2_STMT];;

let S2N_HANDSHAKE_MESSAGE_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    S2N_HANDSHAKE_MESSAGE_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2 =
  assume_spec S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2_STMT;;
