(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_transcript_update(conn) in the image adds the current       *)
(* handshake message, the bytes of the stuffer handshake.io of the struct    *)
(* s2n_connection at conn (at s2n_connection__handshake__io) up to its write *)
(* cursor, to the transcript hashes of the connection. If conn is NULL the   *)
(* error S2N_ERR_NULL is reported and the result is -1. Otherwise it copies  *)
(* the stuffer into its frame, rewinds the copy's read cursor                *)
(* (s2n_stuffer_reread) and takes a pointer to the wc bytes before the write *)
(* cursor wc (s2n_stuffer_raw_read): if the stuffer's data pointer iodata is *)
(* NULL that pointer is NULL and the error S2N_ERR_NULL is reported (result  *)
(* -1). Otherwise a blob of the wc bytes d at iodata (s2n_blob_init) is      *)
(* given to s2n_conn_update_handshake_hashes (see                            *)
(* s2n_conn_update_handshake_hashes_spec.ml), whose results are those of the *)
(* function: with the handshake hashes as in                                 *)
(* s2n_handshake_hashes_new_spec.ml and the bytes rq a of the array at       *)
(* s2n_connection__handshake__required_hash_algs, on success the result is 0 *)
(* and the state of each algorithm a with s2n_conn_hash_updated_gcc13_O2 rq  *)
(* a has absorbed d (APPEND (bss a) d), the other states and the workspace   *)
(* being unchanged; if AWS-LC fails the error is S2N_ERR_HASH_UPDATE_FAILED, *)
(* the result -1, and the eight contexts are still contexts. The contexts    *)
(* other than the eight of the hashes keep their relations.                  *)
(*                                                                           *)
(* The statement assumes, as for s2n_conn_update_handshake_hashes, that no   *)
(* state's number of bytes would overflow, and that the memory read is apart *)
(* from the memory written; the stuffer's other fields may be anything (the  *)
(* code does not check the stuffer, whose debug-only invariants are not      *)
(* tested in this build), and that the stack is not at NULL (the blob in the *)
(* frame is tested for NULL). It has the relocated slot of the update        *)
(* function in the table data_s2n_evp_hash and the contracts of              *)
(* EVP_MD_CTX_md and EVP_DigestUpdate as preconditions. The function uses    *)
(* 112 bytes of stack for its frame and, below it, 48 bytes for              *)
(* s2n_stuffer_reread and s2n_stuffer_raw_read, 16 for s2n_blob_init and     *)
(* sk + 128 for s2n_conn_update_handshake_hashes.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reread_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_update_handshake_hashes_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_transcript_update"; "s2n_stuffer_reread";
   "s2n_stuffer_raw_read"; "s2n_blob_init";
   "s2n_conn_update_handshake_hashes"; "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__hashes";
   "s2n_connection__handshake__required_hash_algs"; "data_s2n_evp_hash";
   "s2n_hash__update"; "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate";
   "S2N_ERR_NULL"; "S2N_ERR_HASH_UPDATE_FAILED"];;

let S2N_HANDSHAKE_TRANSCRIPT_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn iodata wc d hs rq ctx bss wa wr mds m pc returnaddress stackpointer
   tga mdf duf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 240)),sk + 240))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping
                (word_sub stackpointer (word(sk + 240)),sk + 240))
           [word_add conn (word s2n_connection__handshake__io),40;
            word_add conn (word s2n_connection__handshake__hashes),8;
            word_add conn
             (word s2n_connection__handshake__required_hash_algs),9] /\
          (~(iodata = word 0)
           ==> ALL (nonoverlapping
                     (word_sub stackpointer (word(sk + 240)),sk + 240))
                [hs,s2n_handshake_hashes_size; iodata,val wc] /\
               ~(hs = word 0) /\
               nonoverlapping
                (word_add conn (word s2n_connection__handshake__hashes),8)
                (tlsb,libs2n_tls_size) /\
               ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 tlsb,libs2n_tls_size; ea,el; ka,kl;
                 word_add conn
                  (word s2n_connection__handshake__required_hash_algs),9;
                 iodata,val wc] /\
               ALL (nonoverlapping
                     (word_add conn
                       (word s2n_connection__handshake__required_hash_algs),9))
                [word pc,libs2n_size; tlsb,libs2n_tls_size; ka,kl] /\
               ALL (nonoverlapping (iodata,val wc))
                [tlsb,libs2n_tls_size; ka,kl] /\
               val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
               ALL (\a. LENGTH(bss a) + val wc < 2 EXP 64)
                   [1; 2; 3; 4; 5; 6; 7]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_transcript_update) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
                    iodata /\
                    read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
                    wc /\
                    (~(iodata = word 0)
                     ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__handshake__hashes))) s =
                         hs /\
                         read (memory :> bytelist(iodata,val wc)) s = d /\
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
               (if conn = word 0 \/ iodata = word 0 then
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
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 240)),
                                      sk + 240)] ,,
           (if conn = word 0 \/ iodata = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(hs,392);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_HANDSHAKE_TRANSCRIPT_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_TRANSCRIPT_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
