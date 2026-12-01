(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_x509_validator_wipe(validator) in the image, for the struct           *)
(* s2n_x509_validator at validator (see s2n_x509_validator_init_spec.ml; the *)
(* code does not test validator): if the store context ctx is not NULL it is *)
(* freed with X509_STORE_CTX_free and the field becomes NULL; if the         *)
(* certificate chain from the wire ch is not NULL it is freed with its       *)
(* certificates by OPENSSL_sk_pop_free_ex(ch, sk_X509_call_free_func,        *)
(* X509_free) (the address of X509_free read from the GOT slot               *)
(* got_globdat_X509_free); the trust store, skip_cert_validation,            *)
(* max_chain_depth, the chain and the state become 0; and if the CRL lookup  *)
(* list crl is not NULL it is released with s2n_array_free and the field     *)
(* becomes NULL (the code returns -1 and keeps the field if s2n_array_free   *)
(* fails, which the statement excludes). The result is 0. The other fields   *)
(* (check_stapled_ocsp, the validation info and cert_validation_cb_invoked)  *)
(* and the padding are not written (they are outside the frames).            *)
(*                                                                           *)
(* The AWS-LC functions have the contracts of                                *)
(* s2n_x509_validator_init_spec.ml as hypotheses: ctx is NULL or a store     *)
(* context and ch NULL or a stack of certificates of AWS-LC's region         *)
(* (ka,kl); both are gone afterwards and the other X.509 objects keep their  *)
(* values. Three statements:                                                 *)
(*                                                                           *)
(*  - _EMPTY: ctx, ch and crl NULL (as in a validator that is all zero): no  *)
(*    call and no hypothesis about the libraries; the function uses 32 bytes *)
(*    of stack;                                                              *)
(*  - _NO_CRL: crl NULL, no hypothesis about the allocator, and the          *)
(*    validator anywhere (also in a live block of the allocator); 32 bytes   *)
(*    of stack and the sk bytes of the AWS-LC functions below them;          *)
(*  - the general one: the CRL lookup list NULL or an array as               *)
(*    s2n_array_free_spec.ml covers (its memory blob v), the validator       *)
(*    outside the owned regions of the allocator, which ends in the state h' *)
(*    (the two blocks of the array freed), the other live blocks keeping     *)
(*    their contents cont; 32 bytes of stack and, below them, at most        *)
(*    sk + 144 bytes for the callees (s2n_array_free).                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_x509_validator_wipe"; "s2n_array_free"; "got_X509_STORE_CTX_free";
   "got_OPENSSL_sk_pop_free_ex"; "got_globdat_X509_free";
   "sk_X509_call_free_func_2"; "s2n_x509_validator__crl_lookup_list";
   "s2n_array_size"; "got_free"; "got_memset"; "data_s2n_mem_free_cb";
   "data_initialized"; "libs2n_data"; "libs2n_data_size"];;

(* ------------------------------------------------------------------------- *)
(* A validator with no objects (the store context, the chain and the CRL     *)
(* lookup list NULL, as in one that is all zero): no call, no hypothesis     *)
(* about the libraries, and only the fields and the 32 bytes of the frame    *)
(* change.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_X509_VALIDATOR_WIPE_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!validator pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     nonoverlapping (word_sub stackpointer (word 32),32)
                    (word pc,libs2n_size) /\
     ALL (nonoverlapping (validator,s2n_x509_validator_size))
      [word pc,libs2n_size; word_sub stackpointer (word 32),32]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_x509_validator_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = validator /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__store_ctx))) s = word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__cert_chain_from_wire))) s =
               word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__crl_lookup_list))) s = word 0)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__trust_store))) s = word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__store_ctx))) s = word 0 /\
               read (memory :> bytes8(word_add validator
                      (word s2n_x509_validator__skip_cert_validation))) s =
               word 0 /\
               read (memory :> bytes16(word_add validator
                      (word s2n_x509_validator__max_chain_depth))) s =
               word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__cert_chain_from_wire))) s =
               word 0 /\
               read (memory :> bytes32(word_add validator
                      (word s2n_x509_validator__state))) s = word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__crl_lookup_list))) s =
               word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(validator,17);
                      memory :> bytes(word_add validator (word 18),2);
                      memory :> bytes(word_add validator (word 24),12);
                      memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let S2N_X509_VALIDATOR_WIPE_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_X509_VALIDATOR_WIPE_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* A validator with no CRL lookup list: only the AWS-LC calls, no            *)
(* hypothesis about the allocator, and the validator may lie anywhere (for   *)
(* example in a live block of the allocator, as in a connection).            *)
(* ------------------------------------------------------------------------- *)

let S2N_X509_VALIDATOR_WIPE_NO_CRL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!validator ctx ch m pc returnaddress stackpointer cff pff xff sk ka kl
   (xv:num->int64->x509_obj option) (xo:num->K) ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     x509_store_ctx_free_contract cff ea el ev sk ka kl xv xo /\
     openssl_sk_pop_free_ex_contract pff ea el ev sk ka kl xv xo pc xff /\
     (ctx = word 0 \/ xv m ctx = SOME X509_store_ctx) /\
     (ch = word 0 \/ ?n. xv m ch = SOME(X509_cert_stack n)) /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (validator,s2n_x509_validator_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; ka,kl; word_sub stackpointer (word(sk + 32)),sk + 32]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_x509_validator_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = validator /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__store_ctx))) s = ctx /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__cert_chain_from_wire))) s =
               ch /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__crl_lookup_list))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_pop_free_ex)))
                    s = pff /\
               read (memory :> bytes64(word(pc + got_globdat_X509_free))) s =
               xff /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__trust_store))) s = word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__store_ctx))) s = word 0 /\
               read (memory :> bytes8(word_add validator
                      (word s2n_x509_validator__skip_cert_validation))) s =
               word 0 /\
               read (memory :> bytes16(word_add validator
                      (word s2n_x509_validator__max_chain_depth))) s =
               word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__cert_chain_from_wire))) s =
               word 0 /\
               read (memory :> bytes32(word_add validator
                      (word s2n_x509_validator__state))) s = word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__crl_lookup_list))) s =
               word 0 /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    x509_frame xv xo m [ctx; ch] m' /\
                    (~(ctx = word 0) ==> xv m' ctx = NONE) /\
                    (~(ch = word 0) ==> xv m' ch = NONE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if ctx = word 0 /\ ch = word 0
            then MAYCHANGE
                  [memory :> bytes(validator,17);
                   memory :> bytes(word_add validator (word 18),2);
                   memory :> bytes(word_add validator (word 24),12);
                   memory :> bytes(word_sub stackpointer (word 32),32)]
            else MAYCHANGE
                  [memory :> bytes(validator,17);
                   memory :> bytes(word_add validator (word 18),2);
                   memory :> bytes(word_add validator (word 24),12);
                   memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                   sk + 32);
                   memory :> bytes(ka,kl)]))`;;

let S2N_X509_VALIDATOR_WIPE_NO_CRL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_X509_VALIDATOR_WIPE_NO_CRL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The general case, with the release of the CRL lookup list; the validator  *)
(* lies outside the owned regions of the allocator.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_X509_VALIDATOR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!validator ctx ch crl v m h cont h' pc returnaddress stackpointer cff pff
   xff sk ka kl (xv:num->int64->x509_obj option) (xo:num->K) regions align
   (heap_repr:H->armstate->bool) live alloc free ff tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     x509_store_ctx_free_contract cff ea el ev sk ka kl xv xo /\
     openssl_sk_pop_free_ex_contract pff ea el ev sk ka kl xv xo pc xff /\
     (ctx = word 0 \/ xv m ctx = SOME X509_store_ctx) /\
     (ch = word 0 \/ ?n. xv m ch = SOME(X509_cert_stack n)) /\
     h' = (if crl = word 0 then h
           else if s2n_blobv_data v = word 0 then free h crl
           else free (free h (s2n_blobv_data v)) crl) /\
     (~(crl = word 0)
      ==> MEM (crl,s2n_array_size) (live h) /\
          s2n_blob_freeable (live h) v /\ ~(s2n_blobv_data v = crl)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 176)),sk + 176]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 176)),sk + 176))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (validator,s2n_x509_validator_size)) regions /\
     ALL (nonoverlapping (validator,s2n_x509_validator_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 176)),sk + 176]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_x509_validator_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = validator /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__store_ctx))) s = ctx /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__cert_chain_from_wire))) s =
               ch /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__crl_lookup_list))) s = crl /\
               (~(crl = word 0)
                ==> read (memory :> bytes(word_add crl (word s2n_array__mem),
                                          24)) s = v) /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_pop_free_ex)))
                    s = pff /\
               read (memory :> bytes64(word(pc + got_globdat_X509_free))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (if crl = word 0 then live h
                    else FILTER (\(q,n). ~(q = crl) /\
                                         ~(q = s2n_blobv_data v))
                                (live h)))
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__trust_store))) s = word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__store_ctx))) s = word 0 /\
               read (memory :> bytes8(word_add validator
                      (word s2n_x509_validator__skip_cert_validation))) s =
               word 0 /\
               read (memory :> bytes16(word_add validator
                      (word s2n_x509_validator__max_chain_depth))) s =
               word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__cert_chain_from_wire))) s =
               word 0 /\
               read (memory :> bytes32(word_add validator
                      (word s2n_x509_validator__state))) s = word 0 /\
               read (memory :> bytes64(word_add validator
                      (word s2n_x509_validator__crl_lookup_list))) s =
               word 0 /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     x509_frame xv xo m [ctx; ch] m' /\
                     (~(ctx = word 0) ==> xv m' ctx = NONE) /\
                     (~(ch = word 0) ==> xv m' ch = NONE)) /\
               heap_repr h' s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (if crl = word 0 then live h
                    else FILTER (\(q,n). ~(q = crl) /\
                                         ~(q = s2n_blobv_data v))
                                (live h)) /\
               (~(crl = word 0)
                ==> live h' =
                    FILTER (\(q,n). ~(q = crl) /\ ~(q = s2n_blobv_data v))
                           (live h)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if ctx = word 0 /\ ch = word 0 /\ crl = word 0
            then MAYCHANGE
                  [memory :> bytes(validator,17);
                   memory :> bytes(word_add validator (word 18),2);
                   memory :> bytes(word_add validator (word 24),12);
                   memory :> bytes(word_add validator (word 40),8);
                   memory :> bytes(word_sub stackpointer (word 32),32)]
            else MAYCHANGE
                  [memory :> bytes(validator,17);
                   memory :> bytes(word_add validator (word 18),2);
                   memory :> bytes(word_add validator (word 24),12);
                   memory :> bytes(word_add validator (word 40),8);
                   memory :> bytes(tlsb,libs2n_tls_size);
                   memory :> bytes(word_sub stackpointer (word(sk + 176)),
                                   sk + 176);
                   memory :> bytes(ka,kl)] ,,
                 MAYCHANGE (MAP (\r. memory :> bytes r) regions)))`;;

let S2N_X509_VALIDATOR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_X509_VALIDATOR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
