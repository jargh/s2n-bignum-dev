(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_cipher_suite_from_iana(iana, len, out) in the image: the cipher suite *)
(* with a given IANA value. For a NULL out the error S2N_ERR_NULL is         *)
(* reported. Otherwise the 8 bytes at out (a pointer to a struct             *)
(* s2n_cipher_suite) become NULL, and the error S2N_ERR_NULL is reported for *)
(* a NULL iana and S2N_ERR_SAFETY for a length len other than 2. Otherwise   *)
(* the two bytes at iana are those of a 16-bit value v, most significant     *)
(* first, and the function looks v up in the table                           *)
(* data_s2n_all_cipher_suites of the writable data of the library: 36        *)
(* pointers, set by the loader's relocations, to the cipher suite structures *)
(* listed in s2n_all_cipher_suites_gcc13_O2 below, in the order of their    *)
(* IANA values (the two bytes at s2n_cipher_suite__iana_value), by a binary  *)
(* search that compares the two bytes at iana with those of an entry by      *)
(* memcmp, called through the PLT (its contract is below). If v is the IANA  *)
(* value of one of the 36 cipher suites, the pointer to its structure is     *)
(* stored at out and the result is 0 (the result of memcmp: only its low 32  *)
(* bits, in w0, are known); otherwise the error                              *)
(* S2N_ERR_CIPHER_NOT_SUPPORTED is reported. For an error the result is -1,  *)
(* after s2n_errno and the debug information are set and                    *)
(* s2n_calculate_stacktrace is called; s2n-tls's thread-local variables are  *)
(* written only then. The function uses 80 bytes of stack for its frame.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = ignore(layout "s2n_cipher_suite__iana_value");;

(* ------------------------------------------------------------------------- *)
(* The contract of memcmp(p, q, len), in the style of ../contracts.ml: for   *)
(* the len bytes x at p and the len bytes y at q, the result, an int in w0  *)
(* (the upper half of x0 is not specified), is zero if x = y, and otherwise  *)
(* it is not zero and has the sign of the difference of the first pair of    *)
(* bytes that differ, as unsigned numbers, the byte of x first: negative if  *)
(* the byte at index k of x is less than that of y, where k is the first     *)
(* index at which they differ. The two regions are only read.               *)
(* ------------------------------------------------------------------------- *)

let s2n_cipher_suite_from_iana_memcmp_contract = new_definition
 `s2n_cipher_suite_from_iana_memcmp_contract
    (f:int64) (ea:int64) (el:num) (ev:num) <=>
    !p q len x y returnaddress.
        ensures arm
         (\s. read PC s = f /\
              read X30 s = returnaddress /\
              C_ARGUMENTS [p; q; len] s /\
              read (memory :> bytes(ea,el)) s = ev /\
              read (memory :> bytelist(p,val len)) s = x /\
              read (memory :> bytelist(q,val len)) s = y)
         (\s. read PC s = returnaddress /\
              (x = y ==> read W0 s = word 0) /\
              (!k. k < val len /\ (!i. i < k ==> EL i x = EL i y) /\
                   ~(EL k x = EL k y)
                   ==> ~(read W0 s = word 0) /\
                       (ival(read W0 s) < &0 <=>
                        val(EL k x) < val(EL k y))))
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X18; X30])`;;

(* ------------------------------------------------------------------------- *)
(* The cipher suites of the table data_s2n_all_cipher_suites, in its order:  *)
(* the IANA value of each (the 16-bit value whose two bytes, the most        *)
(* significant first, are at s2n_cipher_suite__iana_value in its structure)  *)
(* and the address of its structure (struct s2n_cipher_suite, in the         *)
(* writable data), to which the loader sets the slot of the table. The       *)
(* values increase along the table, as the binary search needs (the proof   *)
(* checks it).                                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_all_cipher_suites_gcc13_O2 = new_definition
 `s2n_all_cipher_suites_gcc13_O2:(int16#num)list =
   [word 0x0004,data_s2n_rsa_with_rc4_128_md5;
    word 0x0005,data_s2n_rsa_with_rc4_128_sha;
    word 0x000a,data_s2n_rsa_with_3des_ede_cbc_sha;
    word 0x0016,data_s2n_dhe_rsa_with_3des_ede_cbc_sha;
    word 0x002f,data_s2n_rsa_with_aes_128_cbc_sha;
    word 0x0033,data_s2n_dhe_rsa_with_aes_128_cbc_sha;
    word 0x0035,data_s2n_rsa_with_aes_256_cbc_sha;
    word 0x0039,data_s2n_dhe_rsa_with_aes_256_cbc_sha;
    word 0x003c,data_s2n_rsa_with_aes_128_cbc_sha256;
    word 0x003d,data_s2n_rsa_with_aes_256_cbc_sha256;
    word 0x0067,data_s2n_dhe_rsa_with_aes_128_cbc_sha256;
    word 0x006b,data_s2n_dhe_rsa_with_aes_256_cbc_sha256;
    word 0x009c,data_s2n_rsa_with_aes_128_gcm_sha256;
    word 0x009d,data_s2n_rsa_with_aes_256_gcm_sha384;
    word 0x009e,data_s2n_dhe_rsa_with_aes_128_gcm_sha256;
    word 0x009f,data_s2n_dhe_rsa_with_aes_256_gcm_sha384;
    word 0x1301,data_s2n_tls13_aes_128_gcm_sha256;
    word 0x1302,data_s2n_tls13_aes_256_gcm_sha384;
    word 0x1303,data_s2n_tls13_chacha20_poly1305_sha256;
    word 0xc009,data_s2n_ecdhe_ecdsa_with_aes_128_cbc_sha;
    word 0xc00a,data_s2n_ecdhe_ecdsa_with_aes_256_cbc_sha;
    word 0xc011,data_s2n_ecdhe_rsa_with_rc4_128_sha;
    word 0xc012,data_s2n_ecdhe_rsa_with_3des_ede_cbc_sha;
    word 0xc013,data_s2n_ecdhe_rsa_with_aes_128_cbc_sha;
    word 0xc014,data_s2n_ecdhe_rsa_with_aes_256_cbc_sha;
    word 0xc023,data_s2n_ecdhe_ecdsa_with_aes_128_cbc_sha256;
    word 0xc024,data_s2n_ecdhe_ecdsa_with_aes_256_cbc_sha384;
    word 0xc027,data_s2n_ecdhe_rsa_with_aes_128_cbc_sha256;
    word 0xc028,data_s2n_ecdhe_rsa_with_aes_256_cbc_sha384;
    word 0xc02b,data_s2n_ecdhe_ecdsa_with_aes_128_gcm_sha256;
    word 0xc02c,data_s2n_ecdhe_ecdsa_with_aes_256_gcm_sha384;
    word 0xc02f,data_s2n_ecdhe_rsa_with_aes_128_gcm_sha256;
    word 0xc030,data_s2n_ecdhe_rsa_with_aes_256_gcm_sha384;
    word 0xcca8,data_s2n_ecdhe_rsa_with_chacha20_poly1305_sha256;
    word 0xcca9,data_s2n_ecdhe_ecdsa_with_chacha20_poly1305_sha256;
    word 0xccaa,data_s2n_dhe_rsa_with_chacha20_poly1305_sha256]`;;

(* ------------------------------------------------------------------------- *)
(* The statement. The pointers of the table and the IANA values of the       *)
(* structures are in the writable data of the library, which the stack       *)
(* frame and out must not overlap.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_CIPHER_SUITE_FROM_IANA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!iana len out v pc returnaddress stackpointer tga mcf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(out = word 0)
      ==> ALL (nonoverlapping (out,8))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size;
            ea,el]) /\
     (~(out = word 0) /\ ~(iana = word 0)
      ==> ALL (nonoverlapping (iana,2))
           [word_sub stackpointer (word 80),80; out,8])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_cipher_suite_from_iana) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [iana; len; out] s /\
               (!i. i < 36
                    ==> read (memory :> bytes64
                          (word(pc + data_s2n_all_cipher_suites + 8 * i))) s =
                        word(pc + SND(EL i s2n_all_cipher_suites_gcc13_O2)) /\
                        read (memory :> bytelist
                          (word(pc + SND(EL i s2n_all_cipher_suites_gcc13_O2) +
                                s2n_cipher_suite__iana_value),2)) s =
                        tls_u16(FST(EL i s2n_all_cipher_suites_gcc13_O2))) /\
               (~(iana = word 0)
                ==> read (memory :> bytelist(iana,2)) s = tls_u16 v) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if iana = word 0 then
                  read (memory :> bytes64 out) s = word 0 /\
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(len = word 2) then
                  read (memory :> bytes64 out) s = word 0 /\
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if MEM v (MAP FST s2n_all_cipher_suites_gcc13_O2) then
                  read (memory :> bytes64 out) s =
                  word(pc + ASSOC v s2n_all_cipher_suites_gcc13_O2) /\
                  read W0 s = word 0
                else
                  read (memory :> bytes64 out) s = word 0 /\
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_CIPHER_NOT_SUPPORTED))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80)] ,,
           (if out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if ~(iana = word 0) /\ len = word 2 /\
                    MEM v (MAP FST s2n_all_cipher_suites_gcc13_O2)
            then MAYCHANGE [memory :> bytes(out,8)]
            else MAYCHANGE [memory :> bytes(out,8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CIPHER_SUITE_FROM_IANA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CIPHER_SUITE_FROM_IANA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
