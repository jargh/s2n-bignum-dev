(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_get_public_random_data(blob) in the image: the filling of the data of *)
(* the struct s2n_blob at blob (data pointer data at 0, 32-bit size size at  *)
(* 8) with random bytes from AWS-LC's generator for public randomness,       *)
(* RAND_public_bytes(data, size), called through the PLT with the contract   *)
(* below.                                                                    *)
(*                                                                           *)
(* For a NULL blob the result is -1, with no error report (the code returns  *)
(* at once). For a NULL data pointer the error S2N_ERR_NULL is reported and  *)
(* the result is -1. Otherwise the generator is called: if it succeeds (its *)
(* int result is 1) the result is 0 and the size bytes at data are random   *)
(* bytes rnd, which the generator chose (an existential: principle 5 of      *)
(* CRYPTO_CONTRACTS.md); if it fails the error S2N_ERR_RANDOM is reported    *)
(* and the result is -1. In both cases the generator may have changed the    *)
(* region (ka,kl) of AWS-LC (its state is there) and the data, but no other  *)
(* object of AWS-LC (a decoder ko of the region, as in                       *)
(* crypto_kex_contracts.ml, keeps its value).                                *)
(*                                                                           *)
(* The function uses 16 bytes of stack for its frame and, below it, the sk   *)
(* bytes that the generator may use.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_get_public_random_data"; "got_RAND_public_bytes";
   "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL"; "S2N_ERR_RANDOM"];;

(* ------------------------------------------------------------------------- *)
(* The contract of AWS-LC's RAND_public_bytes(buf, len), in the style of the *)
(* contracts of crypto_kex_contracts.ml: the function at f, with its code    *)
(* and constant data in the region (ea,el) of contents ev and its state in   *)
(* AWS-LC's region (ka,kl) of contents m, using up to sk bytes of stack      *)
(* below the stack pointer. Its int result r is 1 on success, and then the   *)
(* len bytes at buf are bytes rnd that the generator chose; it may fail (any *)
(* other result, with the bytes at buf changed arbitrarily). Either way the  *)
(* region (ka,kl) may change, but the abstract values of AWS-LC's objects,   *)
(* given by a decoder ko of the region's contents (which does not read the   *)
(* generator's state), stay the same. A real generator satisfies this with   *)
(* the bytes it produces, for any decoder that ignores its state.            *)
(* ------------------------------------------------------------------------- *)

let rand_public_bytes_contract = new_definition
 `rand_public_bytes_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (ko:num->K) <=>
    !buf len m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (buf,val len))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el]
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [buf; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         ko m' = ko m /\
                         (word_zx r:int32 = word 1
                          ==> ?rnd. LENGTH rnd = val len /\
                                    read (memory :> bytelist(buf,val len)) s =
                                    rnd))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(buf,val len)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_GET_PUBLIC_RANDOM_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!blob data size m pc returnaddress stackpointer tga rpf sk ka kl
   (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     rand_public_bytes_contract rpf ea el ev sk ka kl ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 16)),sk + 16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(blob = word 0)
      ==> nonoverlapping (blob,12)
           (word_sub stackpointer (word(sk + 16)),sk + 16) /\
          (~(data = word 0)
           ==> ALL (nonoverlapping (data,val size))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 word_sub stackpointer (word(sk + 16)),sk + 16; ea,el;
                 ka,kl]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_get_public_random_data) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = blob /\
               (~(blob = word 0)
                ==> read (memory :> bytes64 blob) s = data /\
                    read (memory :> bytes32(word_add blob (word 8))) s =
                    size) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_RAND_public_bytes))) s =
               rpf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if blob = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes(ka,kl)) s = m
                else if data = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       ko m' = ko m /\
                       (if read X0 s = word 0
                        then ?rnd. LENGTH rnd = val size /\
                                   read (memory :> bytelist(data,val size))
                                        s = rnd
                        else read X0 s = word 0xffffffff /\
                             read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                             word S2N_ERR_RANDOM)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 16)),
                                      sk + 16);
                      memory :> bytes(data,val size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_GET_PUBLIC_RANDOM_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_GET_PUBLIC_RANDOM_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
