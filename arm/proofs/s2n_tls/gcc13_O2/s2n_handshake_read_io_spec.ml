(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_read_io(conn) in the image (the static function of          *)
(* s2n_handshake_io.c that s2n_negotiate_impl calls to read from the peer)   *)
(* reads ONE record from the connection and processes it according to its    *)
(* type; its result is 0 or -1. A connection with QUIC enabled reads a       *)
(* handshake message through s2n_quic_read_handshake_message (the            *)
(* configuration of the statements has QUIC off). Otherwise                  *)
(* s2n_read_full_record(conn, &type, &sslv2) reads the 5 bytes of the header *)
(* into header_in and the fragment into in through the receive callback (the *)
(* bytes of a partial record from an earlier call are in header_in and in    *)
(* buffer_in), until the record is complete, and removes the protection of   *)
(* the record (the null cipher before the ServerHello, the AEAD of the       *)
(* client's handshake traffic key after it). A failure of it ends the call   *)
(* with -1 (an error of the type blocked, S2N_ERR_IO_BLOCKED, keeps the      *)
(* partial record for the next call). The event checkpoint is sent. Then:    *)
(*                                                                           *)
(* a record whose first byte has the bit 7 set (isSSLv2, read in every       *)
(* state) is an SSL 2.0 ClientHello: its type must be 1 and the current      *)
(* message of the state machine the ClientHello, else the call fails; the    *)
(* bytes after the two-byte header are hashed and moved to handshake.io, and *)
(* the handler of the current entry of the state machine is called, the      *)
(* record is wiped and the message number advanced: the server then goes on  *)
(* with a TLS 1.2 handshake (the exit class X0 of the design, 3.3: a record  *)
(* that starts with a byte of 128 or more);                                  *)
(*                                                                           *)
(* a handshake record (type 22) of length 0 is an error; otherwise           *)
(* s2n_handshake_message_process processes the messages of the fragment and  *)
(* its result (0 or -1) is the result of the call;                           *)
(*                                                                           *)
(* a change_cipher_spec record (type 20): before the TLS 1.3 state machine   *)
(* is in use the current entry of the table must be one that the peer        *)
(* writes, and for the TLS 1.3 machine any position is accepted; the         *)
(* fragment must be one byte, which is copied to handshake.io (after the     *)
(* bytes of an incomplete message that are there) and checked by the         *)
(* change_cipher_spec handler of the table (s2n_basic_ccs_recv: its first    *)
(* byte must be 1: the first byte of handshake.io, so that a fragment of a   *)
(* ClientHello, whose first byte is 1, passes the check: the exit class X8); *)
(* handshake.io and the record are wiped (a fragment of a message is lost),  *)
(* and if the current entry of the table is a change_cipher_spec of the peer *)
(* the message number advances;                                              *)
(*                                                                           *)
(* an alert record (type 21): s2n_process_alert_fragment (the fragment must  *)
(* be 2 bytes; an alert of the description user_canceled is ignored after    *)
(* the real ServerHello, any other closes the connection with an error),     *)
(* then the record is wiped; an application data record (type 23) is an      *)
(* error (early data and renegotiation are guarded off); any other record    *)
(* type is an error.                                                         *)
(*                                                                           *)
(* The statement is for the call from the loop of s2n_negotiate_impl at a    *)
(* position where the server waits for the client (the state of A.2 after    *)
(* the trace is S_START or S_WAIT_FINISHED), with everything written already *)
(* sent (the loop flushes before it reads: the bytes sent are those of the   *)
(* records written) and nothing in flight, from the invariant inside a call  *)
(* (s2n_drv_head). The postcondition (s2n_drv_rd_post) has three outcomes:   *)
(* the record was read and processed (result 0: the invariant at the next    *)
(* head, tls_cont, and tls_rd_shape: ri grows by the record and tr by the    *)
(* events that it carries, the shared secret, the records written and the    *)
(* bytes sent do not change and at least one byte of input was consumed);    *)
(* the call is blocked on read (result -1, s2n_errno IO_BLOCKED, errno 11:   *)
(* the partial record is kept, tls_step with the outcome blocked on read,    *)
(* the trace and the records read are those of the call); the call failed    *)
(* (result -1, an error that is not of the type blocked: tls_step with the   *)
(* outcome failed). A record that starts with a byte of 128 or more (X0) and *)
(* a change_cipher_spec record that drops a fragment of a ClientHello (X8)   *)
(* leave through s2n_drv_escape, as does the exit of a ClientHello that a    *)
(* handler found in a class X1 to X6 (the handlers, called through           *)
(* s2n_handshake_message_process, only know the invariant at their call:     *)
(* toplevel_handlers.ml).                                                    *)
(*                                                                           *)
(* The window of the statement is 130832 bytes (the frame of                 *)
(* s2n_negotiate_impl, 128 bytes, below its 130960) and the handlers are     *)
(* called with n = 130624. The callbacks use at most 120000 bytes of stack.  *)
(* The hypotheses on the handlers are s2n_drv_hyps_rio: the repaired         *)
(* contracts (s2n_hsl_defs.ml) of the receive handlers (the ClientHello, the *)
(* client's Finished: each with its foot ft_ch, ft_cfin and the hypothesis   *)
(* that the foot holds at the states of the call, toplevel_drivers.ml) and   *)
(* of the receive of the change_cipher_spec record. It writes the stack      *)
(* window, the thread-local block, the region of AWS-LC, the callbacks'      *)
(* region, errno and the regions of the allocator, not *blocked.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_read_io"; "libs2n_tls_size"];;

let S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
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
   g.
     s2n_srv_env_hyp pc imp sk 130832 cbw stackpointer tlsb ea el ev ka kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     cbw <= 120000 /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_rio 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_read_io) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv P cfg
                 conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
               tls_in_wait P cfg g /\ tls_g_S g = tls_g_wire P g)
          (\s. (read PC s = returnaddress /\
                ?g'. s2n_drv_rd_post pc imp hs12 sm12 pkv ka kl mds mdr blkv
                       aeadv cipv kv P cfg fair_r fair_w conn recvf sendf rctx
                       sctx tlsb eloc io iol inpf outpf heap_repr live g g' s)
                         \/
               s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130832)),sk + 130832);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;


let () =
  List.iter (fun (n,t) ->
      if frees t <> [] then failwith ("s2n_handshake_read_io: " ^ n ^ " has
        frees");
      let tvs = map dest_vartype (type_vars_in_term t) in
      if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"]
         <> [] then
        failwith ("s2n_handshake_read_io: " ^ n ^ " has invented type
          variables"))
   ["S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT",
     S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT];;

let S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
