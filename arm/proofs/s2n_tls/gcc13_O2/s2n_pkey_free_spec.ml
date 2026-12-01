(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_pkey_free(pkey) in the image: for a NULL pkey the result is 0 and     *)
(* nothing changes. Otherwise, for the struct s2n_pkey at pkey (its AWS-LC   *)
(* key pointer epk at s2n_pkey__pkey, offset 0, whose layout                 *)
(* s2n_pkey_evp_size_spec.ml installs), if epk is not NULL it is freed with  *)
(* EVP_PKEY_free (called through the PLT, with the contract of               *)
(* crypto_kex_contracts.ml as a hypothesis) and the pointer becomes NULL;    *)
(* the result is 0. A key that is not NULL is a key of AWS-LC's region       *)
(* (ka,kl) (as EVP_PKEY_free requires); it is gone afterwards, and the other *)
(* objects of AWS-LC keep their values (evp_kex_frame at epk); with a NULL   *)
(* key the region is unchanged. For a pkey that is not NULL the function     *)
(* uses 32 bytes of stack for its frame, and EVP_PKEY_free the sk bytes      *)
(* below it; the frame is conditional on pkey being NULL.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_evp_size_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_pkey_free"; "s2n_pkey__pkey"; "got_EVP_PKEY_free"; "libs2n_data";
   "libs2n_data_size"];;

let () = assert (layout "s2n_pkey__pkey" = 0);;

let S2N_PKEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pkey epk m pc returnaddress stackpointer pff sk ka kl
   (kv:num->int64->kex_obj option) (ko:num->K) ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(pkey = word 0)
      ==> ALL (nonoverlapping (pkey,8))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 32)),sk + 32; ea,el; ka,kl] /\
          (epk = word 0 \/ ?v. kv m epk = SOME(Kex_pkey v)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_pkey_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pkey /\
               (~(pkey = word 0) ==> read (memory :> bytes64 pkey) s = epk) /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               (if pkey = word 0 then read (memory :> bytes(ka,kl)) s = m
                else
                  read (memory :> bytes64 pkey) s = word 0 /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_kex_frame kv ko m epk m' /\
                       (~(epk = word 0) ==> kv m' epk = NONE) /\
                       (epk = word 0 ==> m' = m)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if pkey = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 32)),sk + 32)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 32)),sk + 32);
                            memory :> bytes(pkey,8);
                            memory :> bytes(ka,kl)]))`;;

let S2N_PKEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PKEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
