(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_try_delete_session_cache(conn) in the image (the local copy that      *)
(* s2n_negotiate_impl calls, with the connection in x0, on its error exits): *)
(* removes the session of the struct s2n_connection at conn from the cache   *)
(* of its configuration when the connection may be cached. The function has  *)
(* no result.                                                                *)
(*                                                                           *)
(*  - If conn is NULL the error S2N_ERR_NULL is reported (s2n_errno and the  *)
(*    debug information are set) and s2n_calculate_stacktrace is called as a *)
(*    tail call.                                                             *)
(*  - Otherwise it calls s2n_allowed_to_cache_connection(conn) (see its      *)
(*    spec). If the result is positive the function makes a tail call of the *)
(*    cache delete callback of the configuration (the pointer at             *)
(*    s2n_config__cache_delete, with the context at s2n_config__cache_       *)
(*    delete_data) with the connection, that context, the session id of the  *)
(*    connection (at s2n_connection__session_id) and its length (the byte at *)
(*    s2n_connection__session_id_len). If the result is not positive it      *)
(*    returns.                                                               *)
(*                                                                           *)
(* The statement is for the configuration of the scope of the top-level      *)
(* theorem, in which the session cache is off: conn and the configuration    *)
(* cfg of the connection (the pointer at s2n_connection__config) are not     *)
(* NULL, and the flag use_session_cache of the configuration (bit 3 of the   *)
(* byte fflags at s2n_config__use_session_cache) is clear. Then              *)
(* s2n_allowed_to_cache_connection returns 0, whatever the type of client    *)
(* authentication is, and the function returns having changed only the       *)
(* registers of the ABI and the stack window of n bytes below the stack      *)
(* pointer, which holds its own frame of 32 bytes and the 80 bytes of the    *)
(* frame of s2n_allowed_to_cache_connection (so n is at least 112). The      *)
(* thread-local variables are not written (no error is reported there).      *)
(* Where the invariant of the top-level statement (toplevel_mem.ml) gives    *)
(* the facts: conn is not NULL (s2n_srv_env_lib), cfg is not NULL            *)
(* (s2n_cfg_rel: ~(config = word 0)) and the flag fflags is clear            *)
(* (s2n_cfg_ok: ~bit 3 of the byte at s2n_config__use_session_cache); the    *)
(* apartness of conn from the stack window is s2n_srv_apart_stack's (conn is *)
(* a block of the regions of the allocator, s2n_srv_heap), that of the       *)
(* configuration is not stated by the invariant (it has to be derived by the *)
(* caller, as for every function that reads the configuration).              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_allowed_to_cache_connection_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_try_delete_session_cache"; "s2n_connection__config";
   "s2n_config__use_session_cache"; "s2n_connection_size";
   "s2n_config_size"];;

let S2N_TRY_DELETE_SESSION_CACHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cfg fflags n pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     112 <= n /\ ~(conn = word 0) /\ ~(cfg = word 0) /\ ~bit 3 fflags /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size;
          cfg,s2n_config_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_try_delete_session_cache) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               read (memory :> bytes8(word_add cfg
                      (word s2n_config__use_session_cache))) s = fflags /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n)])`;;

let S2N_TRY_DELETE_SESSION_CACHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TRY_DELETE_SESSION_CACHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
