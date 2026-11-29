(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_pkey_size(pkey, size_out) in the image, for the struct s2n_pkey at    *)
(* pkey (as in s2n_pkey_evp_size_spec.ml) and the 32-bit unsigned at         *)
(* size_out: if pkey, its size function szfn (the pointer at s2n_pkey__size) *)
(* or size_out is NULL, the error S2N_ERR_NULL is reported and the result is *)
(* -1. Otherwise it calls szfn(pkey, size_out) and returns 0 if that returns *)
(* 0, and -1 otherwise. The size function of every key of this build is      *)
(* s2n_pkey_evp_size (s2n_pkey_evp_init sets it), which the precondition     *)
(* takes it to be when it is not NULL, so that with the AWS-LC key epk of    *)
(* the struct (with the key k) the outcome is that of s2n_pkey_evp_size:     *)
(* S2N_ERR_NULL for a NULL epk, S2N_ERR_SAFETY if the int ksz k of           *)
(* EVP_PKEY_size is not positive, and otherwise ksz k at size_out and the    *)
(* result 0. No object of AWS-LC changes. The function uses 16 bytes of      *)
(* stack for its frame, and s2n_pkey_evp_size sk + 32 below it.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_sign_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_evp_size_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_pkey_size"; "s2n_pkey_evp_size"; "s2n_pkey__size";
   "got_EVP_PKEY_size"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY"];;

let S2N_PKEY_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pkey out szfn epk k m pc returnaddress stackpointer tga szf sk ka kl
   (pkv:num->int64->num option) (ksz:num->int32) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_pkey_size_contract szf ea el ev sk ka kl pkv ksz /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(pkey = word 0)
      ==> nonoverlapping (pkey,16)
            (word_sub stackpointer (word(sk + 48)),sk + 48) /\
          (szfn = word 0 \/ szfn = word(pc + s2n_pkey_evp_size)) /\
          (~(epk = word 0) ==> pkv m epk = SOME k)) /\
     (~(out = word 0)
      ==> ALL (nonoverlapping (out,4))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 48)),sk + 48;
            tlsb,libs2n_tls_size; ea,el; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_pkey_size) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pkey /\ read X1 s = out /\
               (~(pkey = word 0)
                ==> read (memory :> bytes64 pkey) s = epk /\
                    read (memory :> bytes64(word_add pkey (word 8))) s =
                    szfn) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_size))) s =
               szf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if pkey = word 0 \/ szfn = word 0 \/ out = word 0 \/
                   epk = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ival(ksz k) <= &0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32 out) s = ksz k))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if pkey = word 0 \/ szfn = word 0 \/ out = word 0 \/
               epk = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,4)]))`;;

let S2N_PKEY_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PKEY_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
