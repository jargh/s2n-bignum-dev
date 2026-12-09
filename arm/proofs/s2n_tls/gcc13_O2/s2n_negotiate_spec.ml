(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_negotiate(conn, blocked) in the image is the wrapper that the         *)
(* application calls to drive the handshake of a connection. If conn is NULL *)
(* the error S2N_ERR_NULL is reported and the result is -1. If the flag      *)
(* negotiate_in_use (the byte at conn+4114) is set, the error                *)
(* S2N_ERR_REENTRANCY is reported and the result is -1. Otherwise it sets    *)
(* the flag, reads the clock (s2n_default_monotonic_clock; a failure of it   *)
(* is the result -1, with the flag still set, and s2n_errno as it was), and  *)
(* on the first call (start_time at conn+4256 is 0) stores the reading as    *)
(* the start time and sends the event checkpoint. It calls                   *)
(* s2n_negotiate_impl(conn, blocked) and keeps its result r. Then it frees   *)
(* the buffers in and out if they are dynamic                                *)
(* (s2n_connection_dynamic_free_in_buffer and _out_buffer: nothing for the   *)
(* configuration of the statements, whose buffers are not dynamic), reads    *)
(* the clock again and adds the time since the first reading to the total    *)
(* (conn+4248); if any of these fails the result is -1 (with the flag still  *)
(* set). If r is not 0 (the handshake failed or is blocked) and the error    *)
(* s2n_errno is not of the type blocked and the connection has a             *)
(* configuration, it stores the end time (conn+4264) and the error           *)
(* (conn+4272) in the handshake event that is embedded in the connection     *)
(* (conn+4216), fills the event (s2n_event_handshake_populate) and sends it  *)
(* (s2n_event_handshake_send), keeping the thread-local copies of the error  *)
(* and of the debug information; if r is 0 it stores the end time, fills and *)
(* sends the event and sends the event checkpoint. Then it clears the flag   *)
(* and returns r. The events do nothing when the configuration has no        *)
(* callback (s2n_cfg_ok).                                                    *)
(*                                                                           *)
(* The statement is S2N_NEGOTIATE_STEP_STMT of toplevel_stmt.ml (one call    *)
(* from the invariant between calls, s2n_srv_inv, to the postcondition       *)
(* s2n_neg_post: the step tls_step of the ghost state with its outcome done, *)
(* blocked, failed or exit) with the following differences, which are        *)
(* repairs and are explained in the report that comes with these files: (1)  *)
(* the postcondition of the failed outcome of s2n_neg_post also holds of the *)
(* exits of the wrapper itself (the flag still set: the result -1 with       *)
(* s2n_errno IO_BLOCKED, left by a blocked call of the driver, is a failure  *)
(* when the clock fails after it), see toplevel_stmt.ml; (2) the exit        *)
(* classes leave the statement through s2n_drv_escape (toplevel_drivers.ml): *)
(* the state in which the exit predicate holds of the bytes read and sent    *)
(* satisfies the postcondition at any PC, since the code goes on in a way    *)
(* that no spec of this image describes (a TLS 1.2 handshake, or the echo of *)
(* bytes of the client); (3) the callbacks use at most 120000 of the 131072  *)
(* bytes of the stack window, and the first message of the TLS 1.2 tables is *)
(* the ClientHello (s2n_drv_t12); (4) the handlers appear as hypotheses      *)
(* (s2n_drv_hyps_impl: the repaired contracts of s2n_hsl_defs.ml, with a     *)
(* foot ft_* for each message handler and the hypothesis that it holds at    *)
(* the states of the call, toplevel_drivers.ml): the statement is proved     *)
(* from that of s2n_negotiate_impl (s2n_negotiate_impl_spec.ml) and the      *)
(* callees of the wrapper, and the contracts are discharged by the lifts of  *)
(* the proofs of the handlers.                                               *)
(*                                                                           *)
(* Two more states leave the statement without a claim after them            *)
(* (toplevel_drivers.ml): s2n_drv_wfail, the instruction of                  *)
(* s2n_negotiate_impl at which it has found that the error of a pass of its  *)
(* write path is not of the type blocked (the extra s2n_handshake_read_io    *)
(* that follows is from a state that the invariant does not describe), and   *)
(* s2n_drv_wfail2, the state right after the call of the driver when it has  *)
(* returned a failure (the connection is not described: the frees of the     *)
(* buffers and the events of the wrapper follow pointers in it), so that the *)
(* return of the wrapper after a failed driver is not claimed. The failures  *)
(* of the wrapper itself (its clock readings, the frees and the events after *)
(* a driver that returned done or blocked) stay claimed. The blocked         *)
(* outcomes of s2n_neg_post do not say what the libc errno is: the second    *)
(* reading of the clock may have changed it, and the application reads       *)
(* s2n_errno.                                                                *)
(*                                                                           *)
(* A third kind of state leaves the statement too: s2n_drv_ufail, the state  *)
(* right after a call, in the body of a driver, of a callee that returned a  *)
(* failure and whose statement does not give the error code (the handler of  *)
(* a message, s2n_finish_read: the sites are listed in toplevel_drivers.ml). *)
(* The error blocks that follow read s2n_errno, so that the failed clause of *)
(* the postcondition is not proved after them.                               *)
(*                                                                           *)
(* The wrapper writes the flag, the timing fields and the event of the       *)
(* connection (conn+4114, conn+4216 to conn+4280), which no part of the      *)
(* invariant reads except the flag: s2n_srv_inv has it 0, s2n_drv_inv        *)
(* (toplevel_drivers.ml, the invariant that s2n_negotiate_impl has at its    *)
(* call) has it 1.                                                           *)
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
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_negotiate"; "libs2n_tls_size"];;

let S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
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
     s2n_srv_env_hyp pc imp sk 131072 cbw stackpointer tlsb ea el ev ka kl conn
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
               read PC s = word(pc + s2n_negotiate) /\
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
               s2n_srv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g
                   s)
          (\s. (read PC s = returnaddress /\ read SP s = stackpointer /\
                read X29 s = x29_0 /\ read X30 s = returnaddress /\
                read X19 s = x19_0 /\ read X20 s = x20_0 /\
                read X21 s = x21_0 /\ read X22 s = x22_0 /\
                read X23 s = x23_0 /\ read X24 s = x24_0 /\
                read X25 s = x25_0 /\ read X26 s = x26_0 /\
                read X27 s = x27_0 /\ read X28 s = x28_0 /\
                ?h' g' oc.
                  s2n_neg_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                    cipv kv P cfg fair_r fair_w conn recvf sendf rctx sctx
                    blocked tlsb eloc io iol inpf outpf heap_repr live h' g g'
                    oc s) \/
               s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s \/
               s2n_drv_wfail pc tlsb P cfg fair_r fair_w io iol inpf outpf
                 g s \/
               s2n_drv_wfail2 pc tlsb P cfg fair_r fair_w io iol inpf outpf
                 g s \/
               s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             131072)),sk + 131072);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;


let () =
  List.iter (fun (n,t) ->
      if frees t <> [] then failwith ("s2n_negotiate: " ^ n ^ " has frees");
      let tvs = map dest_vartype (type_vars_in_term t) in
      if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"]
         <> [] then
        failwith ("s2n_negotiate: " ^ n ^ " has invented type variables"))
   ["S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT",
     S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT];;

let S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
