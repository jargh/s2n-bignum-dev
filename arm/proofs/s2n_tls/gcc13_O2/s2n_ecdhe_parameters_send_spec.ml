(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_ecdhe_parameters_send(params, out) in the image: the KeyShareEntry of *)
(* an ECDHE group (RFC 8446, 4.2.8) for the struct s2n_ecc_evp_params at     *)
(* params (the curve at 0, a struct s2n_ecc_named_curve with its 16-bit IANA *)
(* identifier iana at 0, its libcrypto NID nid at 4, its share size cs at 16 *)
(* and its generation function gk at 24; the key pointer at 8, NULL on       *)
(* entry), written to the struct s2n_stuffer at out (data bdata, size bsize, *)
(* write cursor wc, high water mark hwm and flags byte fl): the group iana   *)
(* and the share size as two 16-bit numbers (s2n_stuffer_write_uint16), and  *)
(* then the public value of a new key pair with s2n_ecdhe_send_public_key.   *)
(*                                                                           *)
(* If params, the curve or out is NULL, the error S2N_ERR_NULL is reported;  *)
(* if gk is NULL, the error S2N_ERR_ECDHE_GEN_KEY (after the 4 bytes of the  *)
(* numbers); the result is then -1 and AWS-LC's region is unchanged.         *)
(* Otherwise, with pk the key pointer after the generation and m' the        *)
(* contents of AWS-LC's region at the end, no object other than pk changes   *)
(* (evp_kex_frame at pk), pk is NULL or a new key, and the result is 0 if    *)
(* the generation and the writing succeed: then, for the private key k       *)
(* chosen by the generator, pk is a key pair of the group val nid, its       *)
(* encoding pub (val nid) k has the length cs, and the 4 + cs bytes after    *)
(* the old write cursor are tls_key_share_server (iana,pub (val nid) k) of   *)
(* common/tls13.ml (KeyShareServerHello: the group, then the key_exchange as *)
(* a vector with a length of two bytes); the write cursor advances by them   *)
(* and the high water mark becomes the larger of itself and the new cursor.  *)
(* Otherwise the result is -1 (with the error of the callee that failed).    *)
(*                                                                           *)
(* s2n_ecdhe_send_public_key(params, out) is not proved yet: its behaviour   *)
(* is stated below as a contract, an assumed theorem S2N_EPS_SEND_PUBLIC_KEY *)
(* of the same form as the statements of the proved functions: it generates  *)
(* the key pair with s2n_ecc_evp_generate_ephemeral_key, as the key pointer  *)
(* is NULL, and writes its public value with                                 *)
(* s2n_ecc_evp_write_params_point, with the results and errors of those      *)
(* functions.                                                                *)
(*                                                                           *)
(* The statements assume that the 4 + cs bytes fit after the write cursor    *)
(* (cs is not 0), the stuffer's data pointer is not NULL and its data do not *)
(* wrap around the end of the address space, that the generation function is *)
(* that of X25519 or of the NIST curves, and that the parameters, the curve, *)
(* the stuffer and its data are apart from what the callees write.           *)
(* s2n_ecdhe_parameters_send uses 32 bytes of stack for its frame and, below *)
(* it, sk + 224 bytes for its callees.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_generate_ephemeral_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_write_params_point_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ecdhe_parameters_send"; "s2n_ecdhe_send_public_key";
   "s2n_stuffer_write_uint16"; "s2n_ecc_evp_generate_key_x25519";
   "s2n_ecc_evp_generate_key_nist_curves"; "S2N_ERR_NULL";
   "S2N_ERR_ECDHE_GEN_KEY"];;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_ecdhe_send_public_key(params, out), for a NULL key    *)
(* pointer and an out that is not NULL (an assumed theorem until the         *)
(* function is proved). It uses 48 bytes of stack for its frame and, below   *)
(* it, those of its callees: sk + 224 bytes in all.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_EPS_SEND_PUBLIC_KEY_STMT =
 `!params out curve gk nid cs bdata bsize wc hwm fl m pc returnaddress
   stackpointer tga cnf pif scf pgf cxf kif kgf pff cff mmf gef osf sk ka kl
   (kv:num->int64->kex_obj option) (ko:num->K) (pub:num->num->byte list)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_pkey_ctx_new_id_contract cnf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract pif ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_contract scf ea el ev sk ka kl
      kv ko /\
     evp_pkey_paramgen_contract pgf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract kif ea el ev sk ka kl kv ko /\
     evp_pkey_keygen_contract kgf ea el ev sk ka kl kv ko /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     memmove_contract mmf ea el ev /\
     evp_pkey_get1_tls_encodedpoint_contract gef ea el ev sk ka kl kv ko pub /\
     openssl_free_contract osf ea el ev sk ka kl kv ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 224)),sk + 224))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ~(out = word 0) /\
     (~(params = word 0)
      ==> ALL (nonoverlapping (params,16))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 224)),sk + 224;
            tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          (~(curve = word 0)
           ==> ALL (nonoverlapping (curve,32))
                [word_sub stackpointer (word(sk + 224)),sk + 224;
                 tlsb,libs2n_tls_size; ka,kl; params,16] /\
               (~(gk = word 0)
                ==> gk = word(pc + s2n_ecc_evp_generate_key_x25519) \/
                    gk = word(pc + s2n_ecc_evp_generate_key_nist_curves)) /\
               ~(cs = word 0) /\ val wc + val cs <= val bsize /\
               ~(bdata = word 0) /\ val bdata + val bsize <= 2 EXP 64 /\
               ALL (nonoverlapping (out,40))
                [word pc,libs2n_size;
                 word(pc + libs2n_data),libs2n_data_size;
                 word_sub stackpointer (word(sk + 224)),sk + 224;
                 tlsb,libs2n_tls_size; ea,el; ka,kl; bdata,val bsize;
                 params,16] /\
               ALL (nonoverlapping (bdata,val bsize))
                [word pc,libs2n_size;
                 word(pc + libs2n_data),libs2n_data_size;
                 word_sub stackpointer (word(sk + 224)),sk + 224;
                 tlsb,libs2n_tls_size; ea,el; ka,kl; params,16; curve,32]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecdhe_send_public_key) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\ read X1 s = out /\
               (~(params = word 0)
                ==> read (memory :> bytes64 params) s = curve /\
                    read (memory :> bytes64(word_add params (word 8))) s =
                    word 0 /\
                    (~(curve = word 0)
                     ==> read (memory :> bytes32(word_add curve (word 4))) s =
                         nid /\
                         read (memory :> bytes8(word_add curve (word 16))) s =
                         cs /\
                         read (memory :> bytes64(word_add curve (word 24))) s =
                         gk)) /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new_id))) s =
               cnf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_paramgen_init))) s = pif /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid)))
                    s = scf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_paramgen))) s =
               pgf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
               cxf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_keygen_init))) s = kif /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_keygen))) s =
               kgf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_get1_tls_encodedpoint))) s =
               gef /\
               read (memory :> bytes64(word(pc + got_OPENSSL_free))) s = osf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if params = word 0 \/ curve = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else if gk = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ECDHE_GEN_KEY /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  ?pk m'. read (memory :> bytes64
                                 (word_add params (word 8))) s = pk /\
                          read (memory :> bytes(ka,kl)) s = m' /\
                          evp_kex_frame kv ko m pk m' /\
                          (~(pk = word 0)
                           ==> kv m pk = NONE /\
                               ?v. kv m' pk = SOME(Kex_pkey v)) /\
                          (if read X0 s = word 0
                           then ~(pk = word 0) /\
                                ?k. kv m' pk =
                                    SOME(Kex_pkey
                                          (Evp_pkey_pair (val nid) k)) /\
                                    LENGTH(pub (val nid) k) = val cs /\
                                    read (memory :> bytelist
                                           (word_add bdata (word(val wc)),
                                            val cs)) s =
                                    pub (val nid) k /\
                                    read (memory :> bytes32
                                           (word_add out (word 28))) s =
                                    word(val wc + val cs) /\
                                    read (memory :> bytes32
                                           (word_add out (word 32))) s =
                                    word(MAX (val hwm) (val wc + val cs))
                           else read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 224)),
                                      sk + 224);
                      memory :> bytes(word_add params (word 8),8);
                      memory :> bytes(word_add bdata (word(val wc)),val cs);
                      memory :> bytes(word_add out (word 28),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_EPS_SEND_PUBLIC_KEY = assume_spec S2N_EPS_SEND_PUBLIC_KEY_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement of s2n_ecdhe_parameters_send.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_ECDHE_PARAMETERS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!params out curve iana gk nid cs bdata bsize wc hwm fl m pc returnaddress
   stackpointer tga cnf pif scf pgf cxf kif kgf pff cff mmf gef osf sk ka kl
   (kv:num->int64->kex_obj option) (ko:num->K) (pub:num->num->byte list)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_pkey_ctx_new_id_contract cnf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract pif ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_contract scf ea el ev sk ka kl
      kv ko /\
     evp_pkey_paramgen_contract pgf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract kif ea el ev sk ka kl kv ko /\
     evp_pkey_keygen_contract kgf ea el ev sk ka kl kv ko /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     memmove_contract mmf ea el ev /\
     evp_pkey_get1_tls_encodedpoint_contract gef ea el ev sk ka kl kv ko pub /\
     openssl_free_contract osf ea el ev sk ka kl kv ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 256)),sk + 256))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(params = word 0)
      ==> ALL (nonoverlapping (params,16))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 256)),sk + 256;
            tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          (~(curve = word 0)
           ==> ALL (nonoverlapping (curve,32))
                [word_sub stackpointer (word(sk + 256)),sk + 256;
                 tlsb,libs2n_tls_size; ka,kl; params,16] /\
               (~(gk = word 0)
                ==> gk = word(pc + s2n_ecc_evp_generate_key_x25519) \/
                    gk = word(pc + s2n_ecc_evp_generate_key_nist_curves)) /\
               (~(out = word 0)
                ==> ~(cs = word 0) /\ val wc + 4 + val cs <= val bsize /\
                    ~(bdata = word 0) /\ val bdata + val bsize <= 2 EXP 64 /\
                    ALL (nonoverlapping (out,40))
                     [word pc,libs2n_size;
                      word(pc + libs2n_data),libs2n_data_size;
                      word_sub stackpointer (word(sk + 256)),sk + 256;
                      tlsb,libs2n_tls_size; ea,el; ka,kl; bdata,val bsize;
                      params,16; curve,32] /\
                    ALL (nonoverlapping (bdata,val bsize))
                     [word pc,libs2n_size;
                      word(pc + libs2n_data),libs2n_data_size;
                      word_sub stackpointer (word(sk + 256)),sk + 256;
                      tlsb,libs2n_tls_size; ea,el; ka,kl; params,16;
                      curve,32])))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecdhe_parameters_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\ read X1 s = out /\
               (~(params = word 0)
                ==> read (memory :> bytes64 params) s = curve /\
                    read (memory :> bytes64(word_add params (word 8))) s =
                    word 0 /\
                    (~(curve = word 0)
                     ==> read (memory :> bytes16 curve) s = iana /\
                         read (memory :> bytes32(word_add curve (word 4))) s =
                         nid /\
                         read (memory :> bytes8(word_add curve (word 16))) s =
                         cs /\
                         read (memory :> bytes64(word_add curve (word 24))) s =
                         gk)) /\
               (~(out = word 0)
                ==> read (memory :> bytes64 out) s = bdata /\
                    read (memory :> bytes32(word_add out (word 8))) s =
                    bsize /\
                    read (memory :> bytes32(word_add out (word 28))) s = wc /\
                    read (memory :> bytes32(word_add out (word 32))) s = hwm /\
                    read (memory :> bytes8(word_add out (word 36))) s = fl) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new_id))) s =
               cnf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_paramgen_init))) s = pif /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid)))
                    s = scf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_paramgen))) s =
               pgf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
               cxf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_keygen_init))) s = kif /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_keygen))) s =
               kgf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_get1_tls_encodedpoint))) s =
               gef /\
               read (memory :> bytes64(word(pc + got_OPENSSL_free))) s = osf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if params = word 0 \/ curve = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else if gk = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ECDHE_GEN_KEY /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  ?pk m'. read (memory :> bytes64
                                 (word_add params (word 8))) s = pk /\
                          read (memory :> bytes(ka,kl)) s = m' /\
                          evp_kex_frame kv ko m pk m' /\
                          (~(pk = word 0)
                           ==> kv m pk = NONE /\
                               ?v. kv m' pk = SOME(Kex_pkey v)) /\
                          (if read X0 s = word 0
                           then ~(pk = word 0) /\
                                ?k. kv m' pk =
                                    SOME(Kex_pkey
                                          (Evp_pkey_pair (val nid) k)) /\
                                    LENGTH(pub (val nid) k) = val cs /\
                                    read (memory :> bytelist
                                           (word_add bdata (word(val wc)),
                                            4 + val cs)) s =
                                    tls_key_share_server
                                     (iana,pub (val nid) k) /\
                                    read (memory :> bytes32
                                           (word_add out (word 28))) s =
                                    word(val wc + 4 + val cs) /\
                                    read (memory :> bytes32
                                           (word_add out (word 32))) s =
                                    word(MAX (val hwm) (val wc + 4 + val cs))
                           else read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 256)),
                                      sk + 256);
                      memory :> bytes(word_add params (word 8),8);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      4 + val cs);
                      memory :> bytes(word_add out (word 28),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_ECDHE_PARAMETERS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ECDHE_PARAMETERS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
