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
(* position where the server waits for the client (tls_srv_reads: the state  *)
(* of A.2 after the trace is S_START or S_WAIT_FINISHED, nothing is in       *)
(* flight, and no change_cipher_spec record is owed after a                  *)
(* HelloRetryRequest: the position of the loop at which the peer writes;     *)
(* s2n_handshake_message_process, which this function calls, needs all       *)
(* three), with everything written already sent (the loop flushes before it  *)
(* reads: the bytes sent are those of the records written), from the         *)
(* invariant inside a call (s2n_drv_head). The postcondition                 *)
(* (s2n_drv_rd_post) has three outcomes: the record was read and processed   *)
(* (result 0: the invariant at the next head, tls_cont, and tls_rd_shape: ri *)
(* grows by the record and tr by the events that it carries, the shared      *)
(* secret, the records written and the bytes sent do not change and at least *)
(* one byte of input was consumed); the call is blocked on read (result -1,  *)
(* s2n_errno IO_BLOCKED, errno 11: the partial record is kept, tls_step with *)
(* the outcome blocked on read, the trace and the records read are those of  *)
(* the call); the call failed (result -1, an error that is not of the type   *)
(* blocked: tls_step with the outcome failed). A record that starts with a   *)
(* byte of 128 or more (X0) and a change_cipher_spec record that drops a     *)
(* fragment of a ClientHello (X8) leave through s2n_drv_escape, as does the  *)
(* exit of a ClientHello that a handler found in a class X1 to X6 (the       *)
(* handlers, called through s2n_handshake_message_process, only know the     *)
(* invariant at their call: toplevel_handlers.ml). A record whose length     *)
(* field is above the size of buffer_in, 16384 (X11), leaves through         *)
(* s2n_drv_escape too, as soon as its header has been read: the receive path *)
(* would grow buffer_in, which the statements of the receive functions       *)
(* exclude.                                                                  *)
(*                                                                           *)
(* A handler or s2n_finish_read that s2n_handshake_message_process calls and *)
(* that returns a failure leaves through s2n_drv_ufail                       *)
(* (toplevel_drivers.ml): the state right after that call, in the body of    *)
(* that function, where the claim ends (the statements of the callees do not *)
(* give the error code). The disjunct is that of the statement of that       *)
(* function, with the entry ghost state of this one (S2N_DRV_UFAIL_CONT).    *)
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
(* the states that are not returns nothing is claimed about them.            *)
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
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0.
     s2n_srv_env_hyp pc imp sk 130832 cbw stackpointer tlsb ea el ev ka kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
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
               read X29 s = x29_0 /\ read X19 s = x19_0 /\
               read X20 s = x20_0 /\ read X21 s = x21_0 /\
               read X22 s = x22_0 /\ read X23 s = x23_0 /\
               read X24 s = x24_0 /\ read X25 s = x25_0 /\
               read X26 s = x26_0 /\ read X27 s = x27_0 /\
               read X28 s = x28_0 /\
               read X0 s = conn /\ read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv P cfg
                 conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
               tls_srv_reads P cfg g /\ tls_g_S g = tls_g_wire P g)
          (\s. (read PC s = returnaddress /\ read SP s = stackpointer /\
                read X29 s = x29_0 /\ read X30 s = returnaddress /\
                read X19 s = x19_0 /\ read X20 s = x20_0 /\
                read X21 s = x21_0 /\ read X22 s = x22_0 /\
                read X23 s = x23_0 /\ read X24 s = x24_0 /\
                read X25 s = x25_0 /\ read X26 s = x26_0 /\
                read X27 s = x27_0 /\ read X28 s = x28_0 /\
                ?g'. s2n_drv_rd_post pc imp hs12 sm12 pkv ka kl mds mdr blkv
                       aeadv cipv kv P cfg fair_r fair_w conn recvf sendf rctx
                       sctx tlsb eloc io iol inpf outpf heap_repr live g g' s)
                         \/
               s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s \/
               s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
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
