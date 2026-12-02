(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_key_log_tls13_secret(conn, secret, secret_type) in the image: logs a  *)
(* TLS 1.3 secret in the NSS key log format through the key log callback of  *)
(* the configuration of the struct s2n_connection at conn. For a NULL conn,  *)
(* a NULL configuration (the pointer config at s2n_connection__config) or a  *)
(* NULL struct s2n_blob at secret (data sdata, 32-bit size ssize, bytes sb)  *)
(* it reports S2N_ERR_NULL and the result is -1. If the callback kcb (at     *)
(* s2n_config__key_log_cb) is NULL, or the 32-bit type stype is above 5, the *)
(* result is 0 and nothing is logged. Otherwise the line is the label of the *)
(* type (s2n_key_log_label_gcc13_O2 below, with its space), the hexadecimal  *)
(* encoding (s2n_stuffer_write_hex_spec.ml) of the 32 bytes cr of the client *)
(* random (at s2n_connection__client_hello__random), a space and the         *)
(* encoding of sb: the code gives a stuffer on its stack a new block of the  *)
(* length of the line modulo 256 (s2n_stuffer_alloc), writes the label       *)
(* (copied from the image to the stack), the two encodings and the space,    *)
(* takes the line (s2n_stuffer_raw_read) and calls kcb with the context of   *)
(* the callback (at s2n_config__key_log_ctx), conn, the line and its length; *)
(* then it frees the stuffer (s2n_stuffer_free, its result ignored). The     *)
(* result is 0, or -1 if the allocation fails.                               *)
(*                                                                           *)
(* The callback is the contract hypothesis s2n_key_log_cb_contract_gcc13_O2  *)
(* below, for the line of the call: it returns, changing only a region       *)
(* (fr,frl) of its own and at most sk bytes of stack (the bound of the       *)
(* library functions). The statement assumes the size of the secret below    *)
(* 80, so that the line is shorter than 256 bytes (the code keeps the length *)
(* in 8 bits; a longer line would not fit in its block and the logging would *)
(* fail with -1), and that alloc h (LENGTH line) = (p,h1) for the allocator  *)
(* as in s2n_stuffer_alloc_spec.ml. After the call the allocator is in a     *)
(* state h' with the live blocks of h, which keep their contents (the block  *)
(* of the line is freed). The connection, the configuration, the secret and  *)
(* its bytes and the callback's region are apart from the owned regions. The *)
(* function uses 352 bytes of stack for its frame and, below it, at most sk  *)
(* + 208 bytes for its callees and the callback.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_hex_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_key_log_tls13_secret"; "s2n_connection__config";
   "s2n_config__key_log_cb"; "s2n_config__key_log_ctx";
   "s2n_connection__client_hello__random"; "S2N_ERR_NULL";
   "S2N_ERR_ALLOC"];;

(* ------------------------------------------------------------------------- *)
(* The label of a type (with the space after it) and the line logged for    *)
(* the type, the 32 bytes cr of the client random and the bytes sb of the    *)
(* secret.                                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_key_log_label_gcc13_O2 = new_definition
 `s2n_key_log_label_gcc13_O2 t =
    if t = 0 then tls_ascii "CLIENT_EARLY_TRAFFIC_SECRET "
    else if t = 1 then tls_ascii "CLIENT_HANDSHAKE_TRAFFIC_SECRET "
    else if t = 2 then tls_ascii "SERVER_HANDSHAKE_TRAFFIC_SECRET "
    else if t = 3 then tls_ascii "CLIENT_TRAFFIC_SECRET_0 "
    else if t = 4 then tls_ascii "SERVER_TRAFFIC_SECRET_0 "
    else tls_ascii "EXPORTER_SECRET "`;;

let s2n_key_log_line_gcc13_O2 = new_definition
 `s2n_key_log_line_gcc13_O2 t (cr:byte list) (sb:byte list) =
    APPEND (s2n_key_log_label_gcc13_O2 t)
     (APPEND (s2n_hex_gcc13_O2 cr) (CONS (word 32) (s2n_hex_gcc13_O2 sb)))`;;

(* ------------------------------------------------------------------------- *)
(* The contract of a key log callback at f, using at most n bytes of stack,  *)
(* for the line l: called with a context ctx, a connection conn, a pointer  *)
(* data to the bytes of l and their number in x0 to x3, it returns (it has  *)
(* no result that the code uses) having changed only a region (fr,frl) of    *)
(* its own and n bytes of stack, relying on the region (ea,el) of fixed      *)
(* contents ev (as the contracts of contracts.ml).                           *)
(* ------------------------------------------------------------------------- *)

let s2n_key_log_cb_contract_gcc13_O2 = new_definition
 `s2n_key_log_cb_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (ea:int64) (el:num) (ev:num) (fr:int64)
    (frl:num) (l:byte list) <=>
  !ctx conn data returnaddress stackpointer.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; ea,el; fr,frl; data,LENGTH l] /\
     ALL (nonoverlapping (fr,frl)) [word pc,libs2n_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ctx /\ read X1 s = conn /\ read X2 s = data /\
               read X3 s = word(LENGTH l) /\
               read (memory :> bytelist(data,LENGTH l)) s = l /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(fr,frl);
                      memory :> bytes(word_sub stackpointer (word n),n)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_KEY_LOG_TLS13_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn secret stype config kcb kctx cr sdata ssize sb h cont p h1 pc
   returnaddress stackpointer regions align (heap_repr:H->armstate->bool)
   live alloc free fm ff sk tga msf mmf tlsb ea el ev fr frl.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\ memmove_contract mmf ea el ev /\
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
       word_sub stackpointer (word(sk + 560)),sk + 560;
       fr,frl]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 560)),
                          sk + 560))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; fr,frl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (fr,frl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_add conn (word s2n_connection__config),8))
           (APPEND regions
            [word_sub stackpointer (word(sk + 560)),sk + 560;
             tlsb,libs2n_tls_size]) /\
          ALL (nonoverlapping
                (word_add conn (word s2n_connection__client_hello__random),
                 32))
           (APPEND regions
            [word 0,1;
             word_sub stackpointer (word(sk + 560)),sk + 560;
             tlsb,libs2n_tls_size])) /\
     (~(conn = word 0) /\ ~(config = word 0)
      ==> ALL (nonoverlapping (word_add config (word s2n_config__key_log_cb),
                               16))
           (APPEND regions
            [word_sub stackpointer (word(sk + 560)),sk + 560;
             tlsb,libs2n_tls_size])) /\
     (~(secret = word 0)
      ==> ALL (nonoverlapping (secret,12))
           (APPEND regions
            [word_sub stackpointer (word(sk + 560)),sk + 560;
             tlsb,libs2n_tls_size]) /\
          ALL (nonoverlapping (sdata,val ssize))
           (APPEND regions
            [word_sub stackpointer (word(sk + 560)),sk + 560;
             tlsb,libs2n_tls_size]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_key_log_tls13_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = secret /\ read W2 s = stype /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    read (memory :> bytelist(word_add conn
                           (word s2n_connection__client_hello__random),32))
                         s = cr) /\
               (~(conn = word 0) /\ ~(config = word 0)
                ==> read (memory :> bytes64(word_add config
                           (word s2n_config__key_log_cb))) s = kcb /\
                    read (memory :> bytes64(word_add config
                           (word s2n_config__key_log_ctx))) s = kctx) /\
               (~(secret = word 0)
                ==> read (memory :> bytes64 secret) s = sdata /\
                    read (memory :> bytes32(word_add secret (word 8))) s =
                    ssize /\
                    read (memory :> bytelist(sdata,val ssize)) s = sb) /\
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
               (if conn = word 0 \/ config = word 0 \/ secret = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if kcb = word 0 \/ 5 < val stype \/ ~(p = word 0) then
                  read X0 s = word 0
                else read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer
                                       (word(sk + 560)),sk + 560);
                      memory :> bytes(fr,frl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_KEY_LOG_TLS13_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_KEY_LOG_TLS13_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
