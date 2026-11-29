(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_pkey_evp_size(pkey, size_out) in the image, the size function of the  *)
(* EVP implementation of s2n-tls's keys, for the struct s2n_pkey at pkey     *)
(* (48 bytes: the AWS-LC key EVP_PKEY at 0 and the pointers to the functions *)
(* size, sign, verify, encrypt and decrypt at 8, 16, 24, 32 and 40) and the  *)
(* 32-bit unsigned at size_out: if pkey, its AWS-LC key epk (the pointer at  *)
(* s2n_pkey__pkey) or size_out is NULL, the error S2N_ERR_NULL is reported   *)
(* and the result is -1. Otherwise EVP_PKEY_size (called through the PLT,    *)
(* with the contract of crypto_sign_contracts.ml as a hypothesis) gives the  *)
(* int ksz k for the key k of epk; if it is not positive the error           *)
(* S2N_ERR_SAFETY is reported and the result is -1, and otherwise it is      *)
(* stored at size_out and the result is 0. The size is the largest size of   *)
(* the signatures of the key. No object of AWS-LC changes. The function uses *)
(* 32 bytes of stack for its frame, and EVP_PKEY_size sk bytes below it.     *)
(*                                                                           *)
(* The layout of struct s2n_pkey, which offsets.ml does not have, is         *)
(* installed here (from gen_offsets.py with the structure added), except its *)
(* size, 48 bytes, since the name s2n_pkey_size is the address of the        *)
(* function s2n_pkey_size.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_sign_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of struct s2n_pkey (but not its size).                         *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_pkey__pkey",0;
  "s2n_pkey__pkey_size",8;
  "s2n_pkey__size",8;
  "s2n_pkey__size_size",8;
  "s2n_pkey__sign",16;
  "s2n_pkey__sign_size",8;
  "s2n_pkey__verify",24;
  "s2n_pkey__verify_size",8;
  "s2n_pkey__encrypt",32;
  "s2n_pkey__encrypt_size",8;
  "s2n_pkey__decrypt",40;
  "s2n_pkey__decrypt_size",8];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_pkey_evp_size"; "got_EVP_PKEY_size"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PKEY_EVP_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pkey out epk k m pc returnaddress stackpointer tga szf sk ka kl
   (pkv:num->int64->num option) (ksz:num->int32) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_pkey_size_contract szf ea el ev sk ka kl pkv ksz /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(pkey = word 0)
      ==> nonoverlapping (pkey,8)
            (word_sub stackpointer (word(sk + 32)),sk + 32) /\
          (~(epk = word 0) ==> pkv m epk = SOME k)) /\
     (~(out = word 0)
      ==> ALL (nonoverlapping (out,4))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 32)),sk + 32;
            tlsb,libs2n_tls_size; ea,el; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_pkey_evp_size) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pkey /\ read X1 s = out /\
               (~(pkey = word 0) ==> read (memory :> bytes64 pkey) s = epk) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_size))) s =
               szf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if pkey = word 0 \/ epk = word 0 \/ out = word 0 then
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
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                      sk + 32);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if pkey = word 0 \/ epk = word 0 \/ out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,4)]))`;;

let S2N_PKEY_EVP_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PKEY_EVP_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
