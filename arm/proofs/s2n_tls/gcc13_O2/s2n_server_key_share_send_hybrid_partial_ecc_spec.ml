(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_key_share_send_hybrid_partial_ecc(conn, out) in the image: the *)
(* elliptic-curve part of the key_exchange of the server's KeyShareEntry     *)
(* for a hybrid (ECDHE + KEM) group (RFC 8446, 4.2.8): for the struct        *)
(* s2n_ecc_evp_params at params = conn + s2n_kss_hpe_ecc (that of the        *)
(* server's KEM group parameters, kex_params.server_kem_group_params of the  *)
(* struct s2n_connection at conn, with the curve at 0 and the key pointer    *)
(* pk0 at 8), it generates the server's ephemeral key pair with              *)
(* s2n_ecc_evp_generate_ephemeral_key and writes its public value with       *)
(* s2n_ecc_evp_write_params_point to the struct s2n_stuffer at out (as in    *)
(* those functions' statements: the curve's libcrypto NID nid at 4, its      *)
(* share size cs at 16 and its generation function gk at 24; the stuffer's   *)
(* data bdata, size bsize, write cursor wc and high water mark hwm). The     *)
(* bytes are written with no length of their own.                            *)
(*                                                                           *)
(* If conn, out or the curve is NULL, the error S2N_ERR_NULL is reported;    *)
(* if a key exists already (pk0 is not NULL) or gk is NULL, the error        *)
(* S2N_ERR_ECDHE_GEN_KEY; the result is then -1 and AWS-LC's region is       *)
(* unchanged. Otherwise, with pk the key pointer after the generation and    *)
(* m' the contents of AWS-LC's region at the end, no object other than pk    *)
(* changes (evp_kex_frame at pk), pk is NULL or a new key, and the result is *)
(* 0 if the generation and the writing succeed: then, for the private key k  *)
(* chosen by the generator, pk is a key pair of the group val nid, the       *)
(* encoding pub (val nid) k of its public key has the length cs, and the cs  *)
(* bytes after the old write cursor are that encoding, with the cursor       *)
(* advanced by cs and the high water mark the larger of itself and the new   *)
(* cursor. Otherwise the result is -1 (with the error of the callee that     *)
(* failed, which the statement does not specify).                            *)
(*                                                                           *)
(* The statement has the hypotheses of the callees' statements: the          *)
(* generation function of the curve is that of X25519 or of the NIST curves, *)
(* the share size is not 0 and fits after the write cursor of the stuffer,   *)
(* whose data pointer is not NULL and does not wrap around the end of the    *)
(* address space; the parameters, the curve, the stuffer and its data are    *)
(* apart from what the callees write. It uses sk + 208 bytes of stack: 32    *)
(* for its frame and, below it, those of the callees.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_generate_ephemeral_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_write_params_point_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Short names for the fields of the server's KEM group parameters in the    *)
(* connection: the struct s2n_ecc_evp_params, its curve and its key.         *)
(* ------------------------------------------------------------------------- *)

install_layout
 ["s2n_kss_hpe_ecc",
  layout "s2n_connection__kex_params__server_kem_group_params__ecc_params";
  "s2n_kss_hpe_curve",
  layout("s2n_connection__kex_params__server_kem_group_params__ecc_params" ^
         "__negotiated_curve");
  "s2n_kss_hpe_pkey",
  layout("s2n_connection__kex_params__server_kem_group_params__ecc_params" ^
         "__evp_pkey")];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_key_share_send_hybrid_partial_ecc";
   "s2n_ecc_evp_generate_ephemeral_key"; "s2n_ecc_evp_write_params_point";
   "s2n_ecc_evp_generate_key_x25519"; "s2n_ecc_evp_generate_key_nist_curves";
   "S2N_ERR_NULL"; "S2N_ERR_ECDHE_GEN_KEY"];;

let () = assert (layout "s2n_kss_hpe_ecc" = 752 &&
                 layout "s2n_kss_hpe_curve" = 752 &&
                 layout "s2n_kss_hpe_pkey" = 760);;

let S2N_SERVER_KEY_SHARE_SEND_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out curve pk0 gk nid cs bdata bsize wc hwm fl m pc returnaddress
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
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 208)),sk + 208))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_add conn (word s2n_kss_hpe_ecc),16))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 208)),sk + 208;
            tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          (~(curve = word 0)
           ==> ALL (nonoverlapping (curve,32))
                [word_sub stackpointer (word(sk + 208)),sk + 208;
                 tlsb,libs2n_tls_size; ka,kl;
                 word_add conn (word s2n_kss_hpe_ecc),16] /\
               (pk0 = word 0 /\ ~(gk = word 0)
                ==> gk = word(pc + s2n_ecc_evp_generate_key_x25519) \/
                    gk = word(pc + s2n_ecc_evp_generate_key_nist_curves)) /\
               (~(out = word 0)
                ==> ~(cs = word 0) /\ val wc + val cs <= val bsize /\
                    ~(bdata = word 0) /\ val bdata + val bsize <= 2 EXP 64 /\
                    ALL (nonoverlapping (out,40))
                     [word pc,libs2n_size;
                      word(pc + libs2n_data),libs2n_data_size;
                      word_sub stackpointer (word(sk + 208)),sk + 208;
                      tlsb,libs2n_tls_size; ea,el; ka,kl; bdata,val bsize;
                      word_add conn (word s2n_kss_hpe_ecc),16] /\
                    ALL (nonoverlapping (bdata,val bsize))
                     [word pc,libs2n_size;
                      word(pc + libs2n_data),libs2n_data_size;
                      word_sub stackpointer (word(sk + 208)),sk + 208;
                      tlsb,libs2n_tls_size; ea,el; ka,kl;
                      word_add conn (word s2n_kss_hpe_ecc),16; curve,32])))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_server_key_share_send_hybrid_partial_ecc) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_kss_hpe_curve))) s = curve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_hpe_pkey))) s = pk0 /\
                    (~(curve = word 0)
                     ==> read (memory :> bytes32(word_add curve (word 4))) s =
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
               (if conn = word 0 \/ out = word 0 \/ curve = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else if ~(pk0 = word 0) \/ gk = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ECDHE_GEN_KEY /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  ?pk m'. read (memory :> bytes64(word_add conn
                                 (word s2n_kss_hpe_pkey))) s = pk /\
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
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 208)),
                                      sk + 208);
                      memory :> bytes(word_add conn (word s2n_kss_hpe_pkey),8);
                      memory :> bytes(word_add bdata (word(val wc)),val cs);
                      memory :> bytes(word_add out (word 28),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SERVER_KEY_SHARE_SEND_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_KEY_SHARE_SEND_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
