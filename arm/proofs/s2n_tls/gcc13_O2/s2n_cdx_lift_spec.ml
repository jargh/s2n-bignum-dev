(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The narrow contract of a recv callback with a second region, and its      *)
(* lifting to the generalized contract.                                      *)
(*                                                                           *)
(* WHY. The narrow contract s2n_extension_recv_recv_contract_gcc13_O2 of     *)
(* s2n_extension_recv_spec.ml has one region (ea,el), with contents ev, for  *)
(* everything that a callback reads outside the connection: the              *)
(* configuration, the security policy and its tables, the GOT slots and the  *)
(* data of the library. The generalized contract                             *)
(* (s2n_extension_recv_recv_gcontract_gcc13_O2 of                            *)
(* s2n_extension_recv_gen_spec.ml) has three: (ea,el) for the contracts of   *)
(* the library functions (tls_get_addr, memmove, memset, memcmp), the second *)
(* region (xa,xl) with contents xv, for the structures that the callback     *)
(* reads through the connection (in the chain of the ClientHello it is the   *)
(* configuration, a block of the allocator that is carved out of its model), *)
(* and the data segment of the library, (word(pc +                           *)
(* libs2n_data),libs2n_data_size), with contents dv. In a state of the       *)
(* generalized contract (ea,el) is apart from the data segment, so a lemma   *)
(* whose hypotheses say that the configuration, a GOT slot or a table of the *)
(* library is contained in (ea,el), as those of                              *)
(* s2n_contracts_discharged_*.ml do (GAP-NARROW), cannot be used there: its  *)
(* hypotheses are false.                                                     *)
(*                                                                           *)
(* THE CONTRACT s2n_cdx_recv_contract_gcc13_O2 is the narrow contract with   *)
(* the second region (xa,xl) (contents xv) and the data segment (contents    *)
(* dv) among the regions that the callback does not change, apart from the   *)
(* callback's stack, the thread-local block, the connection and the stuffer, *)
(* as in the generalized contract. A lemma for it says what the callback     *)
(* reads outside the connection by hypotheses of three kinds:                *)
(* - the GOT slots and the data of the library, which are in the data        *)
(*   segment: facts about every state with the data segment dv               *)
(*   (s2n_cdx_state_gcc13_O2);                                               *)
(* - the configuration, in the second region (or, if it is a static object,  *)
(*   in the data segment or the image): s2n_cdx_env_gcc13_O2 pc xa xl r says *)
(*   that the structure r lies in the image, in the data segment or in       *)
(*   (xa,xl) (that gives its apartness from the callback's stack), and the   *)
(*   facts about its fields are about every state with the second region xv; *)
(* - the security policy and its tables (the preferences, the curves, ...),  *)
(*   static objects of the library in its image (read-only data) or its data *)
(*   segment (or in the second region): the same predicate and facts         *)
(*   (s2n_cdx_state_gcc13_O2 has the image loaded as well).                  *)
(* The region (ea,el) stays for the contracts of the library functions.      *)
(*                                                                           *)
(* THE LIFT S2N_CDX_NARROW_LIFT is S2N_ERG_NARROW_LIFT of                    *)
(* s2n_extension_recv_gen_spec.ml for this contract: a callback that meets   *)
(* it for a region (conn + wo,wl) of the connection (disjoint from the 9     *)
(* bytes of the bitmaps and from the table of the parsed extensions) meets   *)
(* the generalized contract, for every allocator model, state of AWS-LC and  *)
(* decoder, with the outcome relations R and E that say what the narrow      *)
(* contract fixes (the callback has the result b, writes the contents cw' of *)
(* its region and fails with the error err, and leaves AWS-LC's region as it *)
(* is); the second region and the data segment are passed on to the          *)
(* generalized contract (S2N_ERG_NARROW_LIFT ignores them). The files        *)
(* s2n_contracts_discharged_cdx_<name>.ml restate the lemmas for the narrow  *)
(* contract, and s2n_contracts_discharged_cdx.ml lifts them.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* A structure that a callback reads lies in the image, in the data segment  *)
(* of the library or in the second region.                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_cdx_env_gcc13_O2 = new_definition
 `s2n_cdx_env_gcc13_O2 (pc:num) (xa:int64) (xl:num) (r:int64#num) <=>
    contained r (word pc,libs2n_size) \/
    contained r (word(pc + libs2n_data),libs2n_data_size) \/
    contained r (xa,xl)`;;

(* ------------------------------------------------------------------------- *)
(* The states that fix the contents of the structures that a callback reads: *)
(* the image is loaded, the data segment of the library has the contents dv  *)
(* and the second region the contents xv. The lemmas of the callbacks say    *)
(* what the callbacks read as facts about every such state.                  *)
(* ------------------------------------------------------------------------- *)

let s2n_cdx_state_gcc13_O2 = new_definition
 `s2n_cdx_state_gcc13_O2 (pc:num) (xa:int64) (xl:num) (xv:num) (dv:num)
    (s:armstate) <=>
    aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
    read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s = dv /\
    read (memory :> bytes(xa,xl)) s = xv`;;

(* ------------------------------------------------------------------------- *)
(* The narrow contract of a recv callback at f with the second region.       *)
(* ------------------------------------------------------------------------- *)

let s2n_cdx_recv_contract_gcc13_O2 = new_definition
 `s2n_cdx_recv_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (xa:int64) (xl:num) (xv:num)
    (dv:num) (conn:int64) (cc:num) (wa:int64) (wl:num) (cw:num) (d:byte list)
    (b:bool) (cw':num) (err:num) <=>
  !stuffer bdata bsize rc wc hwm fl returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(stuffer = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val bdata + val bsize < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
          tlsb,libs2n_tls_size; conn,s2n_connection_size; wa,wl;
          stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl; conn,s2n_connection_size; wa,wl; stuffer,40;
          bdata,val bsize] /\
     ALL (nonoverlapping (wa,wl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl; stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl; conn,s2n_connection_size; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl; conn,s2n_connection_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = stuffer /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes(wa,wl)) s = cw /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = d /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv)
          (\s. read PC s = returnaddress /\
               (bit 31 (read W0 s) <=> ~b) /\
               (~b
                ==> read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word err) /\
               read (memory :> bytes(wa,wl)) s = cw')
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(wa,wl);
                      memory :> bytes(word_add stuffer (word 24),13);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The lifting lemma (proved in s2n_cdx_lift_proof.ml).                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CDX_NARROW_LIFT_STMT =
 `!f pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions align
   (heap_repr:H->armstate->bool) live alloc free conn cc wo wl d b cw' err.
    allocator_model regions align heap_repr live alloc free /\
    wo + wl <= s2n_connection_size /\
    (wo + wl <= 80 \/ 89 <= wo) /\ (wo + wl <= 2808 \/ 3512 <= wo) /\
    s2n_cdx_recv_contract_gcc13_O2 f 512 pc tga mmf msf tlsb ea el ev xa xl
     xv dv conn cc (word_add conn (word wo)) wl
     (s2n_elp_bytes_gcc13_O2 cc wo wl) d b cw' err
    ==> s2n_extension_recv_recv_gcontract_gcc13_O2 f 65536 pc tga mmf msf
         tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live conn cc d
         (\m c' m'. b /\ c' = s2n_elp_put_gcc13_O2 cc wo wl cw' /\ m' = m)
         (\m e m'. ~b /\ e = err /\ m' = m)`;;

let S2N_CDX_NARROW_LIFT = assume_spec S2N_CDX_NARROW_LIFT_STMT;;
