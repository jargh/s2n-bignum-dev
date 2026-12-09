(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_negotiate_impl(conn, blocked) in the image is the driver of the       *)
(* handshake of a connection: the function that s2n_negotiate calls between  *)
(* its two readings of the clock. If conn or blocked is NULL the error       *)
(* S2N_ERR_NULL is reported and the result is -1 (the statement assumes      *)
(* neither). Otherwise it loops until the handshake is complete, that is     *)
(* until the current message of the state machine is the end of the          *)
(* handshake, APPLICATION_DATA (s2n_handshake_is_complete, then the message  *)
(* type of the current position against the end_of_messages field): each     *)
(* iteration clears errno and s2n_errno, calls s2n_flush (which sends what   *)
(* is pending in the stuffer out; a failure ends the call with -1) and       *)
(* s2n_connection_check_io_status (a connection that is closed is an error), *)
(* and then looks at the writer of the current message of the table of the   *)
(* handshake type and of the message number (TLS 1.2 tables before the first *)
(* ClientHello, TLS 1.3 after it).                                           *)
(*                                                                           *)
(* A message that this side writes (the server, 'S'): *blocked is set to 2;  *)
(* unless a message is already in handshake.io (its high water mark is not   *)
(* 0: a message that an earlier call began to send, or the bytes that a      *)
(* ClientHello left in it) the 4-byte header of the message is written (for  *)
(* the type of the table entry) and the handler of the entry for the server  *)
(* is called; a negative result of the handler is an error. The event        *)
(* checkpoint is sent, the length is put into the header (a handshake        *)
(* record), s2n_handshake_message_send writes the records of the message     *)
(* (each at most the fragment length) and flushes them, a second checkpoint, *)
(* the message is hashed into the transcript                                 *)
(* (s2n_handshake_transcript_update: handshake records), out and             *)
(* handshake.io are wiped, s2n_tls13_secrets_update derives the secrets that *)
(* the message calls for, s2n_tls13_key_schedule_update installs the record  *)
(* keys and s2n_advance_message moves to the next message (two further if    *)
(* the client's change_cipher_spec is next). A message that the peer writes: *)
(* *blocked is set to 1 and s2n_handshake_read_io reads one record and       *)
(* processes it (the messages of a handshake record go through               *)
(* s2n_handshake_message_process, which ends each with s2n_finish_read: the  *)
(* same steps as the write path from the transcript).                        *)
(*                                                                           *)
(* An error of the write path whose s2n_errno is not of the type blocked     *)
(* makes the driver try one more s2n_handshake_read_io (to find an alert of  *)
(* the peer) and then return -1 with the error as it was (or the alert       *)
(* error): the statements stop at the instruction (offset 1076) at which the *)
(* driver has found that the error is not of the type blocked, with          *)
(* s2n_drv_wfail (toplevel_drivers.ml; the extra read is from a state that   *)
(* the invariant does not describe, and nothing is claimed after it, not the *)
(* result). An error of the read path of the type blocked, or any error of   *)
(* the write path of that type, ends the call with                           *)
(* s2n_set_blocked_error_from_errno and the result -1; other errors of the   *)
(* read path also delete the session from the cache if the connection has a  *)
(* session id (a no-op: the configuration has no cache) before the same.     *)
(* After the loop, for the end of the handshake, s2n_tls13_secrets_clean     *)
(* forgets the secrets that are not needed any more, s2n_post_handshake_send *)
(* flushes (nothing else is sent: no tickets, no key update), handshake.io   *)
(* is resized to 0, *blocked is set to 0 and the result is 0.                *)
(*                                                                           *)
(* A callee whose statement does not give the error code and that returns a  *)
(* failure (the handler of a message called through the relocated pointer of *)
(* the tables, and, in s2n_handshake_read_io, the handlers and               *)
(* s2n_finish_read of s2n_handshake_message_process) leaves through          *)
(* s2n_drv_ufail (toplevel_drivers.ml): the state right after the failed     *)
(* call, at one of the sites of s2n_drv_ufail_sites (in this function: the   *)
(* call of the send handler, offset 848), where the claim ends, since the    *)
(* error blocks that follow read s2n_errno, which the statement of the       *)
(* callee does not fix. Every statement of this file has that disjunct (the  *)
(* READ statement and the TAIL statement too: the sites of the former are in *)
(* the callees of s2n_handshake_read_io, those of the latter are to be       *)
(* listed when its callees are).                                             *)
(*                                                                           *)
(* The fields that differ from the invariant between two calls (s2n_srv_inv) *)
(* are those of the wrapper: negotiate_in_use is 1 (s2n_negotiate sets it    *)
(* before it calls this function and clears it after), and the timing fields *)
(* and the event that the wrapper writes (start_time, total_time, end_time,  *)
(* error_code, the handshake event, conn+4216 to conn+4280), which no part   *)
(* of the invariant reads. s2n_drv_inv is the invariant of                   *)
(* toplevel_drivers.ml (the same parts with that flag), s2n_drv_post the     *)
(* postcondition of s2n_negotiate_impl in the form of                        *)
(* S2N_NEGOTIATE_STEP_STMT (done: result 0; blocked on read or write: result *)
(* -1, s2n_errno IO_BLOCKED, errno 11, *blocked 1 or 2; failed: result -1    *)
(* and another error), and the bytes read and sent are those of the          *)
(* callbacks' region as in that statement. The exit classes of the design    *)
(* (3.3) leave the statement through s2n_drv_escape (toplevel_drivers.ml): a *)
(* state in which the exit predicate holds of the bytes read and sent (the   *)
(* code is then in TLS 1.2 or in a failure that no spec of this image        *)
(* describes).                                                               *)
(*                                                                           *)
(* The iterations of the loop have statements between labels, from the loop  *)
(* body (offset 84, after s2n_handshake_is_complete returned false) and from *)
(* the end of the loop (offset 328): S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2_STMT  *)
(* (a position where the server owes a message: the writer of the current    *)
(* entry of the tables is this side, s2n_drv_self_writes),                   *)
(* S2N_NEGOTIATE_IMPL_READ_GCC13_O2_STMT (the writer is the peer,            *)
(* s2n_drv_peer_writes: the server waits for the client),                    *)
(* S2N_NEGOTIATE_IMPL_TAIL_GCC13_O2_STMT (the end of the handshake) and      *)
(* S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2_STMT, the loop by induction on the       *)
(* measure 32 * the bytes the callback has still to deliver + (32 - the      *)
(* message number): a write iteration raises the message number, a read      *)
(* iteration consumes at least a byte of input. The write and read           *)
(* iterations end at the loop body again (the registers of the loop body,    *)
(* the invariant with nothing in flight, tls_cont: the next head of the loop *)
(* is a continuation of this one), at the end of the loop if the exchange is *)
(* complete, with the return of the function (blocked or failed outcomes),   *)
(* in an exit, or (the write and loop statements) at the instruction of      *)
(* offset 1076 after an error of the write path (s2n_drv_wfail), or (all of  *)
(* them) at a site of s2n_drv_ufail, after a callee that failed.             *)
(*                                                                           *)
(* The window of the statements (stack below the stack pointer) is 130960    *)
(* bytes: the 131072 of the statement of s2n_negotiate less its frame of 112 *)
(* bytes; the handlers are called with n = 130624. The environment is that   *)
(* of S2N_NEGOTIATE_STEP_STMT (s2n_srv_env_hyp), the callbacks use at most   *)
(* 120000 bytes of the stack (the other 11072 bytes are for the frames of    *)
(* the drivers and of the functions that call the callbacks) and the TLS 1.2 *)
(* tables have their first message (s2n_drv_t12). The hypotheses on the      *)
(* handlers are s2n_drv_hyps_impl: the repaired contracts of s2n_hsl_defs.ml *)
(* of the send handlers, the receive handlers and the change_cipher_spec     *)
(* handlers of the tables (each message handler with its foot ft_* and the   *)
(* hypothesis that it holds at the states of the call: toplevel_drivers.ml). *)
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
(* statements between labels have the same ghosts and the same frame; the    *)
(* code never writes X28, so that at the labels it is still x28_0 (the       *)
(* precondition) and at the return it is (the postcondition); X19 to X27     *)
(* and X29 are saved at the entry and restored at the return.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_negotiate_impl"; "data_tls13_handshakes"; "data_tls13_state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__state_machine"; "libs2n_tls_size"];;

let S2N_NEGOTIATE_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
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
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0.
     s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_negotiate_impl) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X29 s = x29_0 /\ read X19 s = x19_0 /\
               read X20 s = x20_0 /\ read X21 s = x21_0 /\
               read X22 s = x22_0 /\ read X23 s = x23_0 /\
               read X24 s = x24_0 /\ read X25 s = x25_0 /\
               read X26 s = x26_0 /\ read X27 s = x27_0 /\
               read X28 s = x28_0 /\
               read X0 s = conn /\ read X1 s = blocked /\ read (memory :>
                 bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv P cfg
                 conn recvf sendf rctx sctx io iol inpf outpf live h g s)
          (\s. (read PC s = returnaddress /\ read SP s = stackpointer /\
                read X29 s = x29_0 /\ read X30 s = returnaddress /\
                read X19 s = x19_0 /\ read X20 s = x20_0 /\
                read X21 s = x21_0 /\ read X22 s = x22_0 /\
                read X23 s = x23_0 /\ read X24 s = x24_0 /\
                read X25 s = x25_0 /\ read X26 s = x26_0 /\
                read X27 s = x27_0 /\ read X28 s = x28_0 /\
                ?h' g' oc.
                  s2n_drv_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                    cipv kv P
                  cfg fair_r fair_w conn recvf sendf rctx sctx blocked tlsb
                    eloc io iol
                  inpf outpf heap_repr live h' g g' oc s) \/
               s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s \/
               s2n_drv_wfail pc tlsb P cfg fair_r fair_w io iol inpf outpf
                 g s \/
               s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2_STMT =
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
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num).
     s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_negotiate_impl + 84) /\
               read SP s = word_sub stackpointer (word 128) /\
               read X29 s = word_sub stackpointer (word 128) /\
               read X19 s = conn /\ read X21 s = blocked /\
               read X22 s = word(pc + data_tls13_handshakes) /\
               read X23 s = word(pc + 1138688) /\
               read X24 s = word(pc + data_tls13_state_machine + 504) /\
               read X25 s = word(pc + data_tls13_state_machine) /\
               read X6 s = word_zx(read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s) /\
               read W7 s = read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__state_machine))) s /\
               read (memory :> bytes64 (word_sub stackpointer (word 128))) s =
                 x29_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 120))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_sub stackpointer (word 112))) s =
                 x19_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 104))) s =
                 x20_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 96))) s =
                 x21_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 88))) s =
                 x22_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 80))) s =
                 x23_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s =
                 x24_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 64))) s =
                 x25_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 56))) s =
                 x26_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s =
                 x27_0 /\
               ~bit 0 (read X0 s) /\
               read X28 s = x28_0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv P cfg
                 conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
               s2n_drv_measure conn g s <= n)
          (\s. (read PC s = returnaddress /\ read SP s = stackpointer /\
                read X29 s = x29_0 /\ read X30 s = returnaddress /\
                read X19 s = x19_0 /\ read X20 s = x20_0 /\
                read X21 s = x21_0 /\ read X22 s = x22_0 /\
                read X23 s = x23_0 /\ read X24 s = x24_0 /\
                read X25 s = x25_0 /\ read X26 s = x26_0 /\
                read X27 s = x27_0 /\ read X28 s = x28_0 /\
                ?h' g' oc.
                  s2n_drv_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                    cipv kv P
        cfg fair_r fair_w conn recvf sendf rctx sctx blocked tlsb eloc io iol
        inpf outpf heap_repr live h' g g' oc s) \/
               s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s \/
               s2n_drv_wfail pc tlsb P cfg fair_r fair_w io iol inpf outpf
                 g s \/
               s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2_STMT =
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
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num).
     s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_negotiate_impl + 84) /\
               read SP s = word_sub stackpointer (word 128) /\
               read X29 s = word_sub stackpointer (word 128) /\
               read X19 s = conn /\ read X21 s = blocked /\
               read X22 s = word(pc + data_tls13_handshakes) /\
               read X23 s = word(pc + 1138688) /\
               read X24 s = word(pc + data_tls13_state_machine + 504) /\
               read X25 s = word(pc + data_tls13_state_machine) /\
               read X6 s = word_zx(read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s) /\
               read W7 s = read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__state_machine))) s /\
               read (memory :> bytes64 (word_sub stackpointer (word 128))) s =
                 x29_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 120))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_sub stackpointer (word 112))) s =
                 x19_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 104))) s =
                 x20_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 96))) s =
                 x21_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 88))) s =
                 x22_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 80))) s =
                 x23_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s =
                 x24_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 64))) s =
                 x25_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 56))) s =
                 x26_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s =
                 x27_0 /\
               ~bit 0 (read X0 s) /\
               read X28 s = x28_0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv P cfg
                 conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
               s2n_drv_self_writes pc conn s /\
               s2n_drv_measure conn g s = n)
          (\s. (?h' g1.
                  heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  tls_cont P cfg g g1 /\ tls_wr_shape P g g1 /\
                  s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                    cipv kv
                    P cfg conn recvf sendf rctx sctx io iol inpf outpf live h'
                      g1 s /\
                  s2n_drv_measure conn g1 s < n /\
                  read SP s = word_sub stackpointer (word 128) /\
                  read X29 s = word_sub stackpointer (word 128) /\
                  read X28 s = x28_0 /\
                  read X19 s = conn /\ read X21 s = blocked /\
                  read X22 s = word(pc + data_tls13_handshakes) /\
                  read X23 s = word(pc + 1138688) /\
                  read X24 s = word(pc + data_tls13_state_machine + 504) /\
                  read X25 s = word(pc + data_tls13_state_machine) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 128))) s
                    =
                    x29_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 120))) s
                    =
                    returnaddress /\
                  read (memory :> bytes64 (word_sub stackpointer (word 112))) s
                    =
                    x19_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 104))) s
                    =
                    x20_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 96))) s
                    =
                    x21_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s
                    =
                    x22_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s
                    =
                    x23_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s
                    =
                    x24_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s
                    =
                    x25_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 56))) s
                    =
                    x26_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s
                    =
                    x27_0 /\
                  (read PC s = word(pc + s2n_negotiate_impl + 84) /\
                   read X6 s = word_zx(read (memory :> bytes32 (word_add conn
                     (word s2n_connection__handshake__handshake_type))) s) /\
                   read W7 s = read (memory :> bytes32 (word_add conn
                     (word s2n_connection__handshake__state_machine))) s /\
                   ~bit 0 (read X0 s) /\ ~tls_in_done P cfg g1 \/
                   read PC s = word(pc + s2n_negotiate_impl + 328) /\
                   read X6 s = word_zx(read (memory :> bytes32 (word_add conn
                     (word s2n_connection__handshake__handshake_type))) s) /\
                   read W7 s = read (memory :> bytes32 (word_add conn
                     (word s2n_connection__handshake__state_machine))) s /\
                   bit 0 (read X0 s) /\ tls_in_done P cfg g1)) \/
               (read PC s = returnaddress /\ read SP s = stackpointer /\
                read X29 s = x29_0 /\ read X30 s = returnaddress /\
                read X19 s = x19_0 /\ read X20 s = x20_0 /\
                read X21 s = x21_0 /\ read X22 s = x22_0 /\
                read X23 s = x23_0 /\ read X24 s = x24_0 /\
                read X25 s = x25_0 /\ read X26 s = x26_0 /\
                read X27 s = x27_0 /\ read X28 s = x28_0 /\
                ?h' g' oc.
                  s2n_drv_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                    cipv kv P
        cfg fair_r fair_w conn recvf sendf rctx sctx blocked tlsb eloc io iol
        inpf outpf heap_repr live h' g g' oc s /\
                  (oc = OcBlockedWrite \/ oc = OcFailed)) \/
               s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s \/
               s2n_drv_wfail pc tlsb P cfg fair_r fair_w io iol inpf outpf
                 g s \/
               s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_NEGOTIATE_IMPL_READ_GCC13_O2_STMT =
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
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num).
     s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_negotiate_impl + 84) /\
               read SP s = word_sub stackpointer (word 128) /\
               read X29 s = word_sub stackpointer (word 128) /\
               read X19 s = conn /\ read X21 s = blocked /\
               read X22 s = word(pc + data_tls13_handshakes) /\
               read X23 s = word(pc + 1138688) /\
               read X24 s = word(pc + data_tls13_state_machine + 504) /\
               read X25 s = word(pc + data_tls13_state_machine) /\
               read X6 s = word_zx(read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s) /\
               read W7 s = read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__state_machine))) s /\
               read (memory :> bytes64 (word_sub stackpointer (word 128))) s =
                 x29_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 120))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_sub stackpointer (word 112))) s =
                 x19_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 104))) s =
                 x20_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 96))) s =
                 x21_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 88))) s =
                 x22_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 80))) s =
                 x23_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s =
                 x24_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 64))) s =
                 x25_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 56))) s =
                 x26_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s =
                 x27_0 /\
               ~bit 0 (read X0 s) /\
               read X28 s = x28_0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv P cfg
                 conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
               s2n_drv_peer_writes pc conn s /\
               s2n_drv_measure conn g s = n)
          (\s. (?h' g1.
                  heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  tls_cont P cfg g g1 /\ tls_rd_shape g g1 /\
                  s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                    cipv kv
                    P cfg conn recvf sendf rctx sctx io iol inpf outpf live h'
                      g1 s /\
                  s2n_drv_measure conn g1 s < n /\
                  read SP s = word_sub stackpointer (word 128) /\
                  read X29 s = word_sub stackpointer (word 128) /\
                  read X28 s = x28_0 /\
                  read X19 s = conn /\ read X21 s = blocked /\
                  read X22 s = word(pc + data_tls13_handshakes) /\
                  read X23 s = word(pc + 1138688) /\
                  read X24 s = word(pc + data_tls13_state_machine + 504) /\
                  read X25 s = word(pc + data_tls13_state_machine) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 128))) s
                    =
                    x29_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 120))) s
                    =
                    returnaddress /\
                  read (memory :> bytes64 (word_sub stackpointer (word 112))) s
                    =
                    x19_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 104))) s
                    =
                    x20_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 96))) s
                    =
                    x21_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s
                    =
                    x22_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s
                    =
                    x23_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s
                    =
                    x24_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s
                    =
                    x25_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 56))) s
                    =
                    x26_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s
                    =
                    x27_0 /\
                  (read PC s = word(pc + s2n_negotiate_impl + 84) /\
                   read X6 s = word_zx(read (memory :> bytes32 (word_add conn
                     (word s2n_connection__handshake__handshake_type))) s) /\
                   read W7 s = read (memory :> bytes32 (word_add conn
                     (word s2n_connection__handshake__state_machine))) s /\
                   ~bit 0 (read X0 s) /\ ~tls_in_done P cfg g1 \/
                   read PC s = word(pc + s2n_negotiate_impl + 328) /\
                   read X6 s = word_zx(read (memory :> bytes32 (word_add conn
                     (word s2n_connection__handshake__handshake_type))) s) /\
                   read W7 s = read (memory :> bytes32 (word_add conn
                     (word s2n_connection__handshake__state_machine))) s /\
                   bit 0 (read X0 s) /\ tls_in_done P cfg g1)) \/
               (read PC s = returnaddress /\ read SP s = stackpointer /\
                read X29 s = x29_0 /\ read X30 s = returnaddress /\
                read X19 s = x19_0 /\ read X20 s = x20_0 /\
                read X21 s = x21_0 /\ read X22 s = x22_0 /\
                read X23 s = x23_0 /\ read X24 s = x24_0 /\
                read X25 s = x25_0 /\ read X26 s = x26_0 /\
                read X27 s = x27_0 /\ read X28 s = x28_0 /\
                ?h' g' oc.
                  s2n_drv_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                    cipv kv P
        cfg fair_r fair_w conn recvf sendf rctx sctx blocked tlsb eloc io iol
        inpf outpf heap_repr live h' g g' oc s /\
                  (oc = OcBlockedRead \/ oc = OcFailed)) \/
               s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s \/
               s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_NEGOTIATE_IMPL_TAIL_GCC13_O2_STMT =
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
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num).
     s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_negotiate_impl + 328) /\
               read SP s = word_sub stackpointer (word 128) /\
               read X29 s = word_sub stackpointer (word 128) /\
               read X19 s = conn /\ read X21 s = blocked /\
               read X22 s = word(pc + data_tls13_handshakes) /\
               read X23 s = word(pc + 1138688) /\
               read X24 s = word(pc + data_tls13_state_machine + 504) /\
               read X25 s = word(pc + data_tls13_state_machine) /\
               read X6 s = word_zx(read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s) /\
               read W7 s = read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__state_machine))) s /\
               read (memory :> bytes64 (word_sub stackpointer (word 128))) s =
                 x29_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 120))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_sub stackpointer (word 112))) s =
                 x19_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 104))) s =
                 x20_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 96))) s =
                 x21_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 88))) s =
                 x22_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 80))) s =
                 x23_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s =
                 x24_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 64))) s =
                 x25_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 56))) s =
                 x26_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s =
                 x27_0 /\
               bit 0 (read X0 s) /\
               read X28 s = x28_0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv P cfg
                 conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
               tls_in_done P cfg g)
          (\s. (read PC s = returnaddress /\ read SP s = stackpointer /\
                read X29 s = x29_0 /\ read X30 s = returnaddress /\
                read X19 s = x19_0 /\ read X20 s = x20_0 /\
                read X21 s = x21_0 /\ read X22 s = x22_0 /\
                read X23 s = x23_0 /\ read X24 s = x24_0 /\
                read X25 s = x25_0 /\ read X26 s = x26_0 /\
                read X27 s = x27_0 /\ read X28 s = x28_0 /\
                ?h' g' oc.
                  s2n_drv_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                    cipv kv P
        cfg fair_r fair_w conn recvf sendf rctx sctx blocked tlsb eloc io iol
        inpf outpf heap_repr live h' g g' oc s /\
                  (oc = OcDone \/ oc = OcBlockedWrite \/ oc = OcFailed)) \/
               s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;


let () =
  List.iter (fun (n,t) ->
      if frees t <> [] then failwith ("s2n_negotiate_impl: " ^ n ^ " has
        frees");
      let tvs = map dest_vartype (type_vars_in_term t) in
      if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"]
         <> [] then
        failwith ("s2n_negotiate_impl: " ^ n ^ " has invented type variables"))
   ["S2N_NEGOTIATE_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT",
     S2N_NEGOTIATE_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;
    "S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2_STMT",
     S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2_STMT;
    "S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2_STMT",
     S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2_STMT;
    "S2N_NEGOTIATE_IMPL_READ_GCC13_O2_STMT",
     S2N_NEGOTIATE_IMPL_READ_GCC13_O2_STMT;
    "S2N_NEGOTIATE_IMPL_TAIL_GCC13_O2_STMT",
     S2N_NEGOTIATE_IMPL_TAIL_GCC13_O2_STMT];;

let S2N_NEGOTIATE_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_NEGOTIATE_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2 =
  assume_spec S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2_STMT;;
let S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2 =
  assume_spec S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2_STMT;;
let S2N_NEGOTIATE_IMPL_READ_GCC13_O2 =
  assume_spec S2N_NEGOTIATE_IMPL_READ_GCC13_O2_STMT;;
let S2N_NEGOTIATE_IMPL_TAIL_GCC13_O2 =
  assume_spec S2N_NEGOTIATE_IMPL_TAIL_GCC13_O2_STMT;;
