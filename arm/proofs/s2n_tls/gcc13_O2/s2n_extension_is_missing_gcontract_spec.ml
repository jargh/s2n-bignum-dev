(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The generalized contract of the if_missing callbacks of the extension     *)
(* types, with a second region and the data segment of the library.          *)
(*                                                                           *)
(* WHY. The contract s2n_extension_is_missing_if_missing_contract_gcc13_O2   *)
(* of s2n_extension_is_missing_spec.ml fixes the contents of the connection  *)
(* (cc), of the region (wa,wl) that the callback may write (cw) and of the   *)
(* region (ea,el) that the contracts of the library functions use (ev), and  *)
(* nothing else. A callback that reads something else (the function of the   *)
(* extension quic_transport_parameters reads the flags word of the           *)
(* configuration, which the connection points to; the function of            *)
(* renegotiation_info reads, on its failure path, the test flag of the data  *)
(* segment of the library) has an outcome that is not a function of these    *)
(* contents, so that no values of the result b, of the contents cw' and of   *)
(* the error err make the contract true, and the contract cannot be met for  *)
(* such callbacks in a state in which the configuration is not in (ea,el)    *)
(* (the configuration is a block of the allocator, kept apart from the       *)
(* region of the library contracts).                                         *)
(*                                                                           *)
(* THE CONTRACT s2n_extension_is_missing_if_missing_gcontract_gcc13_O2 is    *)
(* the old one with the second region (xa,xl), contents xv (in the chain of  *)
(* the ClientHello, the block of the configuration), and the data segment of *)
(* the library, (word(pc + libs2n_data),libs2n_data_size) with contents dv,  *)
(* among the memory that is fixed by the precondition and that the callback  *)
(* does not change, apart from the stack of the callback, the thread-local   *)
(* block, the connection and the region (wa,wl), as in                       *)
(* s2n_cdx_recv_contract_gcc13_O2 of s2n_cdx_lift_spec.ml and in the         *)
(* generalized contract of the recv callbacks                                *)
(* (s2n_extension_recv_recv_gcontract_gcc13_O2): called with conn in x0,     *)
(* from the bytes cc of the connection, cw of the region (wa,wl) of it that  *)
(* the callback may write, ev of (ea,el), xv of (xa,xl) and dv of the data   *)
(* segment, the callback returns a negative value (bit 31 of w0) exactly if  *)
(* b is false, with s2n_errno set to err in that case, and leaves cw' in the *)
(* region; it may change only the region, s2n-tls's thread-local variables   *)
(* and n bytes of stack, which does not contain the address 0. The result,   *)
(* the contents and the error may depend on xv and dv: a lemma for a         *)
(* callback says what it reads outside the connection by facts about every   *)
(* state with these contents, as the lemmas for s2n_cdx_recv_contract_       *)
(* gcc13_O2 do (s2n_cdx_state_gcc13_O2, s2n_cdx_env_gcc13_O2).               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["libs2n_data"; "libs2n_data_size"; "libs2n_size"; "libs2n_tls_size";
   "s2n_connection_size"; "got_tls_get_addr"; "got_memmove"; "got_memset";
   "data_s_s2n_stack_traces_enabled"; "tls_s2n_errno"];;

let s2n_extension_is_missing_if_missing_gcontract_gcc13_O2 = new_definition
 `s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (xa:int64) (xl:num) (xv:num)
    (dv:num) (conn:int64) (cc:num) (wa:int64) (wl:num) (cw:num) (b:bool)
    (cw':num) (err:num) <=>
  !returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
          tlsb,libs2n_tls_size; conn,s2n_connection_size; wa,wl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl; conn,s2n_connection_size; wa,wl] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl] /\
     ALL (nonoverlapping (wa,wl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes(wa,wl)) s = cw /\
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
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;
