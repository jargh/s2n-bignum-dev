(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_wipe_all_keyshares(conn) in the image (an assumed          *)
(* contract, not proved): for a NULL conn the error S2N_ERR_NULL is reported *)
(* and the result is -1. Otherwise it frees the key shares of the            *)
(* connection's key exchange parameters: with s2n_ecc_evp_params_free, the   *)
(* keys (EVP_PKEY) of the server's and the client's ECDHE parameters (k1 and *)
(* k2, at s2n_wak_sekey and s2n_wak_cekey), and with s2n_kem_group_free, for *)
(* the server's and then the client's KEM group parameters, the private key, *)
(* the public key and the shared secret of the KEM (the blobs b2, b1, b3 and *)
(* b5, b4, b6, with s2n_free_or_wipe) and the key of the group's curve (k3   *)
(* and k4). Each key that is not NULL is freed with EVP_PKEY_free and its    *)
(* field becomes NULL; each blob that owns memory is zeroed and its block    *)
(* freed, and its 24 bytes become 0; the result is 0.                        *)
(*                                                                           *)
(* The statement covers the keys and blobs as s2n-tls makes them: each key   *)
(* NULL or a key of AWS-LC's region (ka,kl), the keys different              *)
(* (s2n_evp_keys_freeable), and each blob empty (a NULL data pointer with    *)
(* sizes 0) or a growable blob whose memory is the live block                *)
(* (data,allocated) of the allocator, with a size at most the allocated size *)
(* (s2n_blob_freeable), the blocks of different blobs different              *)
(* (s2n_blobs_distinct). The other keys of (ka,kl) keep their values         *)
(* (s2n_evp_keys_frame), the allocator ends with the live blocks of h other  *)
(* than those of the blobs, which keep their contents, and the fields of the *)
(* parameters that are not written keep their values. The function uses 32   *)
(* bytes of stack for its frame and, below it, the stack of its callees (at  *)
(* most sk + 112 bytes: that of s2n_free_or_wipe below the 32 bytes of       *)
(* s2n_kem_group_free, and the window of EVP_PKEY_free).                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_or_wipe_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_wipe_all_keyshares"; "s2n_ecc_evp_params_free";
   "s2n_kem_group_free"; "s2n_free_or_wipe"; "got_EVP_PKEY_free";
   "got_free"; "got_memset"; "data_s2n_mem_free_cb"; "data_initialized";
   "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The fields of a struct s2n_blob from the number v of its 24 bytes (as in  *)
(* s2n_alloc_spec.ml: data at 0, size at 8, allocated at 12, the flags byte  *)
(* at 16), and the blobs that s2n_free and s2n_free_or_wipe release without  *)
(* failing: a NULL data pointer with size and allocated size 0 (an empty     *)
(* blob), or a growable blob whose memory is a live block (data,allocated)   *)
(* of nonzero size of the allocator, with the size at most the allocated     *)
(* size.                                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_blobv_data = new_definition
 `s2n_blobv_data (v:num) = word(v MOD 2 EXP 64):int64`;;

let s2n_blobv_size = new_definition
 `s2n_blobv_size (v:num) = word(v DIV 2 EXP 64 MOD 2 EXP 32):int32`;;

let s2n_blobv_alloc = new_definition
 `s2n_blobv_alloc (v:num) = word(v DIV 2 EXP 96 MOD 2 EXP 32):int32`;;

let s2n_blobv_flags = new_definition
 `s2n_blobv_flags (v:num) = word(v DIV 2 EXP 128 MOD 2 EXP 8):byte`;;

let s2n_blob_freeable = new_definition
 `s2n_blob_freeable (live:(int64#num)list) (v:num) <=>
    (s2n_blobv_data v = word 0
     ==> s2n_blobv_size v = word 0 /\ s2n_blobv_alloc v = word 0) /\
    (~(s2n_blobv_data v = word 0)
     ==> bit 0 (s2n_blobv_flags v) /\ ~(s2n_blobv_alloc v = word 0) /\
         MEM (s2n_blobv_data v,val(s2n_blobv_alloc v)) live /\
         val(s2n_blobv_size v) <= val(s2n_blobv_alloc v))`;;

(* Different blobs own different blocks                                      *)

let s2n_blobs_distinct = new_definition
 `s2n_blobs_distinct (vs:num list) <=>
    PAIRWISE (\v w. s2n_blobv_data v = word 0 \/
                    ~(s2n_blobv_data v = s2n_blobv_data w)) vs`;;

(* The keys of AWS-LC (EVP_PKEY) that EVP_PKEY_free can free one after the   *)
(* other (each NULL or a key, the keys different), and the change of the     *)
(* region (ka,kl) from m to m' when they are freed: the keys are gone, and   *)
(* nothing else changes.                                                     *)

let s2n_evp_keys_freeable = new_definition
 `s2n_evp_keys_freeable (kv:num->int64->kex_obj option) m (ks:int64 list) <=>
    ALL (\q. q = word 0 \/ ?v. kv m q = SOME(Kex_pkey v)) ks /\
    PAIRWISE (\p q. p = word 0 \/ ~(p = q)) ks`;;

let s2n_evp_keys_frame = new_definition
 `s2n_evp_keys_frame (kv:num->int64->kex_obj option) (ko:num->K) m
                     (ks:int64 list) m' <=>
    (!q. ~(q = word 0) /\ ~MEM q ks ==> kv m' q = kv m q) /\ ko m' = ko m /\
    ALL (\q. ~(q = word 0) ==> kv m' q = NONE) ks`;;

(* ------------------------------------------------------------------------- *)
(* The four keys and the six blobs of the KEM parameters in the connection's *)
(* kex_params, relative to the connection (offsets.ml has them with names    *)
(* too long for a line).                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_wak_kp f = layout("s2n_connection__kex_params__" ^ f);;

install_layout
 ["s2n_wak_sekey", s2n_wak_kp "server_ecc_evp_params__evp_pkey";
  "s2n_wak_cekey", s2n_wak_kp "client_ecc_evp_params__evp_pkey";
  "s2n_wak_skkey", s2n_wak_kp "server_kem_group_params__ecc_params__evp_pkey";
  "s2n_wak_ckkey", s2n_wak_kp "client_kem_group_params__ecc_params__evp_pkey";
  "s2n_wak_spub", s2n_wak_kp "server_kem_group_params__kem_params__public_key";
  "s2n_wak_spriv",
  s2n_wak_kp "server_kem_group_params__kem_params__private_key";
  "s2n_wak_sss",
  s2n_wak_kp "server_kem_group_params__kem_params__shared_secret";
  "s2n_wak_cpub", s2n_wak_kp "client_kem_group_params__kem_params__public_key";
  "s2n_wak_cpriv",
  s2n_wak_kp "client_kem_group_params__kem_params__private_key";
  "s2n_wak_css",
  s2n_wak_kp "client_kem_group_params__kem_params__shared_secret"];;

let () = assert
 (map layout ["s2n_wak_sekey"; "s2n_wak_cekey"; "s2n_wak_skkey";
              "s2n_wak_ckkey"; "s2n_wak_spub"; "s2n_wak_spriv";
              "s2n_wak_sss"; "s2n_wak_cpub"; "s2n_wak_cpriv"; "s2n_wak_css"] =
  [608; 656; 760; 864; 680; 704; 728; 784; 808; 832]);;

let S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn k1 k2 k3 k4 b1 b2 b3 b4 b5 b6 m h cont pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf
   pff ka kl (kv:num->int64->kex_obj option) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_add conn (word s2n_connection__kex_params),
                               s2n_connection__kex_params_size)) regions /\
          ALL (nonoverlapping (word_add conn (word s2n_connection__kex_params),
                               s2n_connection__kex_params_size))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size; ka,kl;
            word_sub stackpointer (word(sk + 144)),sk + 144] /\
          s2n_evp_keys_freeable kv m [k1; k2; k3; k4] /\
          ALL (s2n_blob_freeable (live h)) [b1; b2; b3; b4; b5; b6] /\
          s2n_blobs_distinct [b1; b2; b3; b4; b5; b6])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_wipe_all_keyshares) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_wak_sekey))) s = k1 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_wak_cekey))) s = k2 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_wak_skkey))) s = k3 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_wak_ckkey))) s = k4 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_spub),
                                          24)) s = b1 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_spriv),
                                          24)) s = b2 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_sss),
                                          24)) s = b3 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_cpub),
                                          24)) s = b4 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_cpriv),
                                          24)) s = b5 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_css),
                                          24)) s = b6) /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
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
                   (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                             [b1; b2; b3; b4; b5; b6]))
                           (live h)))
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                                [b1; b2; b3; b4; b5; b6]))
                              (live h))
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_wak_sekey))) s = word 0 /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_wak_cekey))) s = word 0 /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_wak_skkey))) s = word 0 /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_wak_ckkey))) s = word 0 /\
                  read (memory :> bytes(word_add conn (word s2n_wak_spub),24))
                       s = (if s2n_blobv_data b1 = word 0 then b1 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_wak_spriv),24))
                       s = (if s2n_blobv_data b2 = word 0 then b2 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_wak_sss),24))
                       s = (if s2n_blobv_data b3 = word 0 then b3 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_wak_cpub),24))
                       s = (if s2n_blobv_data b4 = word 0 then b4 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_wak_cpriv),24))
                       s = (if s2n_blobv_data b5 = word 0 then b5 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_wak_css),24))
                       s = (if s2n_blobv_data b6 = word 0 then b6 else 0) /\
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_evp_keys_frame kv ko m [k1; k2; k3; k4] m') /\
                  (?h'. heap_repr h' s /\
                        live h' =
                        FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                                 [b1; b2; b3; b4; b5; b6]))
                               (live h) /\
                        ALL (\blk. read (memory :> bytes blk) s = cont blk)
                            (live h'))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 144)),sk + 144)]
            else MAYCHANGE [memory :> bytes(word_add conn
                                              (word s2n_wak_sekey),8);
                            memory :> bytes(word_add conn
                                              (word s2n_wak_cekey),8);
                            memory :> bytes(word_add conn
                                              (word s2n_wak_skkey),8);
                            memory :> bytes(word_add conn
                                              (word s2n_wak_ckkey),8);
                            memory :> bytes(word_add conn
                                             (word s2n_wak_spub),24);
                            memory :> bytes(word_add conn
                                             (word s2n_wak_spriv),24);
                            memory :> bytes(word_add conn
                                             (word s2n_wak_sss),24);
                            memory :> bytes(word_add conn
                                             (word s2n_wak_cpub),24);
                            memory :> bytes(word_add conn
                                             (word s2n_wak_cpriv),24);
                            memory :> bytes(word_add conn
                                             (word s2n_wak_css),24);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 144)),sk + 144)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
