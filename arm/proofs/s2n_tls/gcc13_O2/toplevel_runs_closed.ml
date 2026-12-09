(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BRIDGE FROM EXECUTIONS TO RUNS, on the statement of the function.     *)
(*                                                                           *)
(* S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT (s2n_negotiate_spec. *)
(* ml) says that the machine code of s2n_negotiate, started from a state     *)
(* that satisfies the invariant between two calls, reaches in every          *)
(* execution a state in which the call has returned with the postcondition   *)
(* s2n_neg_post (the step of the abstract machine, tls_step, with its        *)
(* outcome) or a state of the escape of the exit classes (s2n_drv_escape of  *)
(* toplevel_drivers.ml: the bytes read and sent are in a class that the      *)
(* model leaves out, and the statement claims nothing more), or one of the  *)
(* two states after a failure that no statement describes (s2n_drv_wfail:   *)
(* the driver has found that the error of its write path is not of the type *)
(* blocked, and goes on with one more read; s2n_drv_wfail2: the state right *)
(* after the call of the driver when it has returned a failure), or the     *)
(* state right after a failed call of a callee of the drivers whose         *)
(* statement does not give the error code (s2n_drv_ufail).                  *)
(*                                                                           *)
(* S2N_RUNS_CLOSED_NEG_STMT says what that makes of the runs (s2n_runs of    *)
(* toplevel_stmt.ml): from a state of a run, at which the application has    *)
(* set up a call and the last call was blocked, every execution of the       *)
(* machine reaches either the return of the call with the postcondition and, *)
(* if the outcome is done or blocked, again a state of the run, or an escape *)
(* state, or one of the two states after a failure (wfail, wfail2), at which *)
(* the run ends (no claim is made about any later return).                   *)
(* A failed call ends the run too. S2N_RUNS_CLOSED_NEG proves it from the    *)
(* statement of the function: the claim about executions is that statement   *)
(* (proved from its callees, TOPLEVEL_DESIGN.md) with H-APP and H-INIT (the  *)
(* rules of the runs).                                                       *)
(*                                                                           *)
(* It replaces S2N_RUNS_CLOSED_STMT and S2N_RUNS_CLOSED of toplevel_stmt.ml, *)
(* which are about S2N_NEGOTIATE_STEP_STMT: that statement has the exit      *)
(* classes at the return (OcExit of tls_step), which the code does not meet  *)
(* (it goes on in a TLS 1.2 handshake or echoes bytes of the client), and    *)
(* it is not the statement of any function of the image; it is only history. *)
(* The statement has three more hypotheses than the old one, all about the   *)
(* environment: the callbacks use at most 120000 bytes of the stack window,  *)
(* the first message of the TLS 1.2 tables is the ClientHello (s2n_drv_t12:  *)
(* a fact about the tables of the image, which the statement of the function *)
(* needs for its first iteration) and the contracts of the handlers          *)
(* (s2n_drv_hyps_impl, with the foot ft_* of each message handler), which    *)
(* the lifts of the handlers discharge.                                      *)
(*                                                                           *)
(* The statement has the registers of the call too: the ghosts x19_0 to      *)
(* x28_0 and x29_0 are the values of X19 to X28 and X29 at the call (the     *)
(* state s of the run), and the return disjunct, like that of the statement  *)
(* of the function, says that at the return SP, X30 and those registers are  *)
(* those of the call (S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT:  *)
(* the frame of that statement lets the callee-saved registers change, since *)
(* its escape and failure disjuncts hold inside the call).                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_stmt.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_spec.ml";;

let S2N_RUNS_CLOSED_NEG_STMT =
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
   oc g (s:armstate) x29_0 x19_0 x20_0 x21_0 x22_0 x23_0
     x24_0 x25_0 x26_0 x27_0 x28_0.
     s2n_srv_env_lib pc imp sk 131072 cbw tlsb ea el ev ka kl conn io
       iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions
         align
       heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL
       OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo
       dhv dho rko ro tl tt /\
     s2n_srv_env_stack pc sk 131072 stackpointer tlsb ea el ka kl blocked io
       iol eloc regions /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka
       kl conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx
       inpf outpf intr regions align heap_repr live alloc free mdr mo
       mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv
       kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt
       P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin /\
     s2n_runs pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf outpf
       heap_repr live
       (s2n_srv_env_lib pc imp sk 131072 cbw tlsb ea el ev ka kl conn
          io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
            regions align
          heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao aeads
          SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps
          xv xo dhv dho rko ro tl tt)
       oc g h s /\
     (oc = OcBlockedRead \/ oc = OcBlockedWrite) /\
     aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
     read PC s = word(pc + s2n_negotiate) /\
     read X30 s = returnaddress /\
     read SP s = stackpointer /\
     read X29 s = x29_0 /\ read X19 s = x19_0 /\
     read X20 s = x20_0 /\ read X21 s = x21_0 /\
     read X22 s = x22_0 /\ read X23 s = x23_0 /\
     read X24 s = x24_0 /\ read X25 s = x25_0 /\
     read X26 s = x26_0 /\ read X27 s = x27_0 /\
     read X28 s = x28_0 /\
     read X0 s = conn /\ read X1 s = blocked /\
     read (memory :> bytes(ea,el)) s = ev
     ==> eventually arm
          (\s'. (read PC s' = returnaddress /\ read SP s' = stackpointer /\
                 read X29 s' = x29_0 /\ read X30 s' = returnaddress /\
                 read X19 s' = x19_0 /\ read X20 s' = x20_0 /\
                 read X21 s' = x21_0 /\ read X22 s' = x22_0 /\
                 read X23 s' = x23_0 /\ read X24 s' = x24_0 /\
                 read X25 s' = x25_0 /\ read X26 s' = x26_0 /\
                 read X27 s' = x27_0 /\ read X28 s' = x28_0 /\
                 ?h' g' oc'.
                   s2n_neg_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                     cipv kv P cfg fair_r fair_w conn recvf sendf rctx sctx
                     blocked tlsb eloc io iol inpf outpf heap_repr live h' g
                     g' oc' s' /\
                   ((oc' = OcDone \/ oc' = OcBlockedRead \/
                     oc' = OcBlockedWrite)
                    ==> s2n_runs pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                      cipv kv P cfg fair_r fair_w
                          conn recvf sendf rctx sctx tlsb eloc io iol
                          inpf outpf heap_repr live
                          (s2n_srv_env_lib pc imp sk 131072 cbw tlsb ea el ev
                             ka kl conn io iol eloc fair_r fair_w recvf sendf
                             rctx sctx inpf outpf intr regions align
                             heap_repr live alloc free mdr mo mds H HL aeadv
                             blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv
                             kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv
                             dho rko ro tl tt)
                          oc' g' h' s')) \/
                s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s' \/
                s2n_drv_wfail pc tlsb P cfg fair_r fair_w io iol inpf outpf
                  g s' \/
                s2n_drv_wfail2 pc tlsb P cfg fair_r fair_w io iol inpf outpf
                  g s' \/
                s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s')
          s`;;

let () =
  List.iter (fun (n,t) ->
      if frees t <> [] then failwith ("toplevel_runs_closed.ml: " ^ n ^
                                      " has frees");
      let tvs = map dest_vartype (type_vars_in_term t) in
      if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"]
         <> [] then
        failwith ("toplevel_runs_closed.ml: " ^ n ^
                  " has invented type variables"))
   ["S2N_RUNS_CLOSED_NEG_STMT",S2N_RUNS_CLOSED_NEG_STMT];;

(* ------------------------------------------------------------------------- *)
(* The proof: the run lemma gives the invariant and the environment at the   *)
(* state of the run; the statement of the function gives the disjunction;    *)
(* the first disjunct is a state of the run again (the third rule of         *)
(* s2n_runs), the second is the escape.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_RUNS_CLOSED_NEG = prove
 (mk_imp(S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
         S2N_RUNS_CLOSED_NEG_STMT),
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_RUNS_LEMMA) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) then MP_TAC(SPEC_ALL th) else NO_TAC) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[s2n_srv_env_hyp] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN
  DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EVENTUALLY_MONO_GEN THEN
  X_GEN_TAC `s':armstate` THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC (K ALL_TAC)) THENL
   [DISJ1_TAC THEN
    FIRST_ASSUM(fun th ->
      let cs = CONJUNCTS th in
      if length cs > 1 && is_exists(concl(last cs))
      then MAP_EVERY ASSUME_TAC (butlast cs) THEN
           X_CHOOSE_THEN `h':H` (X_CHOOSE_THEN `g':tls_ghost`
             (X_CHOOSE_THEN `oc':tls_oc` ASSUME_TAC)) (last cs)
      else NO_TAC) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MAP_EVERY EXISTS_TAC [`h':H`; `g':tls_ghost`; `oc':tls_oc`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(el 2 (CONJUNCTS s2n_runs_RULES)) THEN
    MAP_EVERY EXISTS_TAC [`blocked:int64`; `oc:tls_oc`; `g:tls_ghost`;
                          `h:H`; `s:armstate`] THEN
    ASM_REWRITE_TAC[];
    DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
