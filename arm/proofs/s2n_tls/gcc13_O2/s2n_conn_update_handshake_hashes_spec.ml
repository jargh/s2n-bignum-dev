(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_conn_update_handshake_hashes(conn, data) in the image adds the bytes  *)
(* of the struct s2n_blob at data (the val bsize bytes d at its data pointer *)
(* bdata, bsize being its 32-bit size) to the transcript hashes that the     *)
(* struct s2n_connection at conn requires: the hash states of the handshake  *)
(* hashes hs (the pointer at s2n_connection__handshake__hashes). If conn,    *)
(* data or hs is NULL the error S2N_ERR_NULL is reported and the result is   *)
(* -1. Otherwise, for the algorithms a from 1 to 6 (MD5 to SHA-512), in that *)
(* order but with MD5_SHA1 (7) after SHA-1, it asks                          *)
(* s2n_handshake_is_hash_required whether a is required, that is, whether    *)
(* the byte rq a of the array at                                             *)
(* s2n_connection__handshake__required_hash_algs is not 0, and if so absorbs *)
(* d into the state of a with s2n_hash_update; the state of MD5_SHA1 absorbs *)
(* d if both MD5 and SHA-1 are required (its own byte is not read). The      *)
(* states that absorb d are those of the algorithms a with                   *)
(* s2n_conn_hash_updated_gcc13_O2 rq a below. If an update fails (in AWS-LC, *)
(* S2N_ERR_HASH_UPDATE_FAILED) the result is -1 at once; otherwise the       *)
(* result is 0. The workspace is not touched.                                *)
(*                                                                           *)
(* With the handshake hashes as in s2n_handshake_hashes_new_spec.ml, the     *)
(* state of each algorithm a from 1 to 7 consistent with (a, bss a): on      *)
(* success each state that absorbs d is consistent with (a, APPEND (bss a)   *)
(* d), the others and the workspace are unchanged, and the contexts other    *)
(* than the eight of the hashes keep their relations; on failure the eight   *)
(* contexts are still contexts (s2n_handshake_hashes_live_gcc13_O2, so that  *)
(* the hashes can be freed) and the other contexts keep their relations. The *)
(* statement assumes that no state's number of bytes would overflow (as      *)
(* s2n_hash_update would report), that bdata is not NULL unless bsize is 0,  *)
(* and that the bytes read are apart from the memory written. It has the     *)
(* relocated slot of the update function in the table data_s2n_evp_hash and  *)
(* the contracts of EVP_MD_CTX_md and EVP_DigestUpdate as preconditions. The *)
(* function uses 48 bytes of stack for its frame, and s2n_hash_update        *)
(* sk + 80 below it.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_hash_required_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_conn_update_handshake_hashes"; "s2n_handshake_is_hash_required";
   "s2n_hash_update"; "s2n_evp_hash_update"; "data_s2n_evp_hash";
   "s2n_hash__update"; "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate";
   "s2n_connection__handshake__hashes";
   "s2n_connection__handshake__required_hash_algs";
   "s2n_connection__handshake"; "S2N_ERR_NULL";
   "S2N_ERR_HASH_UPDATE_FAILED"];;

(* ------------------------------------------------------------------------- *)
(* The algorithms whose states absorb the bytes, for the bytes rq a of the   *)
(* array of required algorithms.                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_conn_hash_updated_gcc13_O2 = new_definition
 `s2n_conn_hash_updated_gcc13_O2 (rq:num->byte) a <=>
    (1 <= a /\ a <= 6 /\ ~(rq a = word 0)) \/
    (a = 7 /\ ~(rq 1 = word 0) /\ ~(rq 2 = word 0))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONN_UPDATE_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn data bdata bsize d hs rq ctx bss wa wr mds m pc returnaddress
   stackpointer tga mdf duf sk ka kl (mdr:num->int64->num->byte list->bool)
   (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 128)),sk + 128))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(conn = word 0) /\ ~(data = word 0)
      ==> ALL (nonoverlapping
                (word_sub stackpointer (word(sk + 128)),sk + 128))
           [word_add conn (word s2n_connection__handshake__hashes),8;
            word_add conn
             (word s2n_connection__handshake__required_hash_algs),9;
            data,16] /\
          (~(hs = word 0)
           ==> ALL (nonoverlapping (word_sub stackpointer (word(sk + 128)),
                                    sk + 128))
                [hs,s2n_handshake_hashes_size; bdata,val bsize] /\
               ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 tlsb,libs2n_tls_size; ea,el; ka,kl;
                 word_add conn
                  (word s2n_connection__handshake__required_hash_algs),9;
                 data,16; bdata,val bsize] /\
               ALL (nonoverlapping
                     (word_add conn
                       (word s2n_connection__handshake__required_hash_algs),9))
                [word pc,libs2n_size; tlsb,libs2n_tls_size; ka,kl] /\
               ALL (nonoverlapping (data,16))
                [word pc,libs2n_size; tlsb,libs2n_tls_size; ka,kl] /\
               ALL (nonoverlapping (bdata,val bsize))
                [tlsb,libs2n_tls_size; ka,kl] /\
               val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
               (~(bsize = word 0) ==> ~(bdata = word 0)) /\
               ALL (\a. LENGTH(bss a) + val bsize < 2 EXP 64)
                   [1; 2; 3; 4; 5; 6; 7]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_conn_update_handshake_hashes) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = data /\
               (~(conn = word 0) /\ ~(data = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__handshake__hashes))) s =
                    hs /\
                    (~(hs = word 0)
                     ==> read (memory :> bytes64 data) s = bdata /\
                         read (memory :> bytes32(word_add data (word 8))) s =
                         bsize /\
                         read (memory :> bytelist(bdata,val bsize)) s = d /\
                         ALL (\a. read (memory :> bytes8
                               (word_add conn
                 (word(s2n_connection__handshake__required_hash_algs + a))))
                               s = rq a)
                             [1; 2; 3; 4; 5; 6] /\
                         s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss
                           wa wr s)) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ data = word 0 \/ hs = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx
                          (\a. if s2n_conn_hash_updated_gcc13_O2 rq a
                               then APPEND (bss a) d else bss a) wa wr s /\
                        s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                          (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m') \/
                  (read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_UPDATE_FAILED /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_handshake_hashes_live_gcc13_O2 pc mdr m' hs ctx
                          s /\
                        s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                          (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 128)),
                                      sk + 128)] ,,
           (if conn = word 0 \/ data = word 0 \/ hs = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(hs,392);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CONN_UPDATE_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONN_UPDATE_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
