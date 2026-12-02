(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_call_secret_callbacks(conn, secret, secret_type) in the image: passes *)
(* a TLS 1.3 secret to the callbacks of the struct s2n_connection at conn.   *)
(* For a NULL conn or a NULL struct s2n_blob at secret (data sdata, 32-bit   *)
(* size ssize, bytes sb) it reports S2N_ERR_NULL and the result is -1. If    *)
(* the connection's secret callback scb (at s2n_connection__secret_cb) is    *)
(* not NULL and QUIC is enabled for the connection                           *)
(* (s2n_connection_is_quic_enabled_spec.ml: bit 2 of its byte qflags, or bit *)
(* 1 of the byte fflags of its configuration config) or the library runs its *)
(* unit tests (bit 0 of the byte u of s2n_in_unit_test_spec.ml), it calls    *)
(* scb with the context of the callback (at                                  *)
(* s2n_connection__secret_cb_context), conn, the 32-bit type stype, sdata    *)
(* and the size modulo 256; if scb returns a negative 32-bit value the       *)
(* result is -1. Then it logs the secret with s2n_key_log_tls13_secret (see  *)
(* its spec; its result ignored) and the result is 0.                        *)
(*                                                                           *)
(* The secret callback is the contract hypothesis                            *)
(* s2n_secret_cb_contract_gcc13_O2 below, for the type and the bytes of the  *)
(* call: it returns a result in x0, changing only a region (fr,frl) of its   *)
(* own and at most sk bytes of stack; the key log callback is that of        *)
(* s2n_key_log_tls13_secret_spec.ml. The statement makes the assumptions of  *)
(* that spec (the size of the secret below 80, the allocation of the line,   *)
(* the allocator). After the call the allocator is in a state with the live  *)
(* blocks of h, which keep their contents. The function uses 48 bytes of     *)
(* stack for its frame and, below it, at most sk + 560 bytes for its         *)
(* callees.                                                                  *)
(*                                                                           *)
(* s2n_call_secret_callbacks_xcontract_gcc13_O2 below is the corrected       *)
(* contract for callers (the contract                                        *)
(* s2n_call_secret_callbacks_contract_gcc13_O2 of the earlier statements of  *)
(* s2n_derive_exporter_master_secret and s2n_tls13_derive_secret fixed none  *)
(* of the memory that the code reads): the statement with its hypotheses     *)
(* about the image, the allocator and the library functions taken out as     *)
(* parameters; S2N_CALL_SECRET_CALLBACKS_XCONTRACT_GCC13_O2 of               *)
(* s2n_call_secret_callbacks_proof.ml derives it from the theorem.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_in_unit_test_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_log_tls13_secret_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_call_secret_callbacks"; "s2n_connection__secret_cb";
   "s2n_connection__secret_cb_context"; "s2n_connection__config";
   "data_s2n_in_unit_test_value"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The contract of a secret callback at f, using at most n bytes of stack,   *)
(* for the type t and the bytes b of the secret: called with a context ctx,  *)
(* a connection conn, the type, a pointer data to b and the length of b      *)
(* modulo 256 in x0 to x4, it returns a result r in x0 (any value) having    *)
(* changed only a region (fr,frl) of its own and n bytes of stack, relying   *)
(* on the region (ea,el) of fixed contents ev.                               *)
(* ------------------------------------------------------------------------- *)

let s2n_secret_cb_contract_gcc13_O2 = new_definition
 `s2n_secret_cb_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (ea:int64) (el:num) (ev:num) (fr:int64)
    (frl:num) (t:int32) (b:byte list) <=>
  !ctx conn data returnaddress stackpointer.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; ea,el; fr,frl; data,LENGTH b] /\
     ALL (nonoverlapping (fr,frl)) [word pc,libs2n_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ctx /\ read X1 s = conn /\ read W2 s = t /\
               read X3 s = data /\ read X4 s = word(LENGTH b MOD 256) /\
               read (memory :> bytelist(data,LENGTH b)) s = b /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(fr,frl);
                      memory :> bytes(word_sub stackpointer (word n),n)])`;;

(* ------------------------------------------------------------------------- *)
(* Whether the secret callback is called: it is not NULL and QUIC is enabled *)
(* or the library runs its unit tests.                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_scb_called_gcc13_O2 = new_definition
 `s2n_scb_called_gcc13_O2 (scb:int64) (qflags:byte) (config:int64)
                          (fflags:byte) (u:byte) <=>
    ~(scb = word 0) /\
    (bit 2 qflags \/ ~(config = word 0) /\ bit 1 fflags \/ bit 0 u)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CALL_SECRET_CALLBACKS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn secret stype scb sctx qflags config fflags u kcb kctx cr sdata ssize
   sb h cont p h1 pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga msf mmf tlsb
   ea el ev fr frl.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\ memmove_contract mmf ea el ev /\
     (~(scb = word 0)
      ==> s2n_secret_cb_contract_gcc13_O2 scb sk pc ea el ev fr frl
            stype sb) /\
     (~(kcb = word 0)
      ==> s2n_key_log_cb_contract_gcc13_O2 kcb sk pc ea el ev fr frl
            (s2n_key_log_line_gcc13_O2 (val stype) cr sb)) /\
     val ssize < 80 /\
     alloc h (LENGTH(s2n_key_log_line_gcc13_O2 (val stype) cr sb)) =
     (p,h1) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 608)),sk + 608;
       fr,frl]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 608)),
                          sk + 608))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; fr,frl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (fr,frl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,1))
           [word_sub stackpointer (word(sk + 608)),sk + 608;
            tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (word_add conn (word s2n_connection__config),8))
           (APPEND regions
            [word_sub stackpointer (word(sk + 608)),sk + 608;
             tlsb,libs2n_tls_size; fr,frl]) /\
          ALL (nonoverlapping
                (word_add conn (word s2n_connection__secret_cb),16))
           [word_sub stackpointer (word(sk + 608)),sk + 608;
            tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping
                (word_add conn (word s2n_connection__client_hello__random),
                 32))
           (APPEND regions
            [word 0,1;
             word_sub stackpointer (word(sk + 608)),sk + 608;
             tlsb,libs2n_tls_size; fr,frl])) /\
     (~(conn = word 0) /\ ~(config = word 0)
      ==> ALL (nonoverlapping (config,1))
           [word_sub stackpointer (word(sk + 608)),sk + 608;
            tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (word_add config (word s2n_config__key_log_cb),
                               16))
           (APPEND regions
            [word_sub stackpointer (word(sk + 608)),sk + 608;
             tlsb,libs2n_tls_size; fr,frl])) /\
     (~(secret = word 0)
      ==> ALL (nonoverlapping (secret,12))
           (APPEND regions
            [word_sub stackpointer (word(sk + 608)),sk + 608;
             tlsb,libs2n_tls_size; fr,frl]) /\
          ALL (nonoverlapping (sdata,val ssize))
           (APPEND regions
            [word_sub stackpointer (word(sk + 608)),sk + 608;
             tlsb,libs2n_tls_size; fr,frl]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_call_secret_callbacks) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = secret /\ read W2 s = stype /\
               (~(conn = word 0)
                ==> read (memory :> bytes8 conn) s = qflags /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__secret_cb))) s = scb /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__secret_cb_context))) s =
                    sctx /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    read (memory :> bytelist(word_add conn
                           (word s2n_connection__client_hello__random),32))
                         s = cr) /\
               (~(conn = word 0) /\ ~(config = word 0)
                ==> read (memory :> bytes8 config) s = fflags /\
                    read (memory :> bytes64(word_add config
                           (word s2n_config__key_log_cb))) s = kcb /\
                    read (memory :> bytes64(word_add config
                           (word s2n_config__key_log_ctx))) s = kctx) /\
               (~(secret = word 0)
                ==> read (memory :> bytes64 secret) s = sdata /\
                    read (memory :> bytes32(word_add secret (word 8))) s =
                    ssize /\
                    read (memory :> bytelist(sdata,val ssize)) s = sb) /\
               read (memory :> bytes8(word(pc + data_s2n_in_unit_test_value)))
                    s = u /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               (?h'. heap_repr h' s /\ live h' = live h) /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if conn = word 0 \/ secret = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 \/
                  s2n_scb_called_gcc13_O2 scb qflags config fflags u /\
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer
                                       (word(sk + 608)),sk + 608);
                      memory :> bytes(fr,frl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_CALL_SECRET_CALLBACKS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CALL_SECRET_CALLBACKS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The corrected contract for callers: the statement above with its          *)
(* hypotheses about the image, the allocator and the library functions       *)
(* (aligned 4096 (word pc), the size of the image, allocator_model, and the  *)
(* contracts of malloc, free, __tls_get_addr, memset and memmove) taken out  *)
(* as parameters, and the rest (the callback contracts of the call, the      *)
(* allocation of the line and the separation facts) kept per call;           *)
(* S2N_CALL_SECRET_CALLBACKS_XCONTRACT_GCC13_O2 of                           *)
(* s2n_call_secret_callbacks_proof.ml derives it from the theorem.           *)
(* ------------------------------------------------------------------------- *)

let s2n_call_secret_callbacks_xcontract_gcc13_O2 =
  let env = [`pc:num`; `regions:(int64#num)list`; `align:num`;
             `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
             `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`;
             `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
             `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `fr:int64`;
             `frl:num`] in
  let vs,bod =
    strip_forall
     S2N_CALL_SECRET_CALLBACKS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let ant,con = dest_imp bod in
  let is_env h =
    match strip_comb h with
      Const(c,_),_ ->
        mem c ["aligned"; "<="; "allocator_model"; "malloc_contract";
               "free_contract"; "tls_get_addr_contract"; "memset_contract";
               "memmove_contract"] &&
        not(h = `aligned 16 (stackpointer:int64)`)
    | _ -> false in
  let hs = filter (not o is_env) (conjuncts ant) in
  let inner = filter (fun v -> not(mem v env)) vs in
  let rhs = list_mk_forall(inner,mk_imp(list_mk_conj hs,con)) in
  let c = mk_var("s2n_call_secret_callbacks_xcontract_gcc13_O2",
                 itlist (fun v ty -> mk_fun_ty (type_of v) ty) env `:bool`) in
  new_definition(mk_eq(list_mk_comb(c,env),rhs));;
