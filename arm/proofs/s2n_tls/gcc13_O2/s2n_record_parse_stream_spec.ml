(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_record_parse_stream(cipher_suite, conn, header, implicit_iv, mac,     *)
(* sequence_number, session_key) in the image removes the protection of a    *)
(* record with a stream cipher and its MAC, here for the null cipher and the *)
(* null MAC of the records read before keys are established (the record     *)
(* algorithm s2n_record_alg_null of the initial crypto parameters), for the  *)
(* cipher suite at cs, the struct s2n_connection at conn, the struct         *)
(* s2n_record_header at h (see s2n_tls13_aead_aad_init_spec.ml: the content  *)
(* type t, the version v and the length len of the record), the struct      *)
(* s2n_hmac_state at mac and the 8-byte sequence number seq at seqp (in      *)
(* network byte order). The record's body ct, its len bytes, is at the start *)
(* of the blob (data idata, size isize) of the stuffer in of the connection, *)
(* with read cursor 0 and write cursor iwc. The record algorithm ra of the   *)
(* suite has the cipher c, whose stream decrypt function (at                 *)
(* s2n_cipher__io__stream__decrypt) is s2n_stream_cipher_null_endecrypt, as  *)
(* for s2n_null_cipher, and mac is a state of the HMAC algorithm 0           *)
(* (S2N_HMAC_NONE) with some key mkey (s2n_hmac_keyed_gcc13_O2 of            *)
(* s2n_hmac_new_spec.ml), as s2n_hmac_init makes it for the null MAC. The    *)
(* function:                                                                 *)
(*                                                                           *)
(*  - takes the len bytes of in with s2n_stuffer_raw_read (its read cursor   *)
(*    becomes len and its tainted flag, bit 2 of the byte at                 *)
(*    s2n_connection__in__tainted, is set) as the blob en;                   *)
(*  - gets the length of the MAC with s2n_hmac_digest_size (0 for the        *)
(*    algorithm 0), so the payload is all len bytes;                         *)
(*  - decrypts en in place with the cipher's decrypt function                *)
(*    s2n_stream_cipher_null_endecrypt, which for its input as its output    *)
(*    only compares the sizes and returns 0;                                 *)
(*  - computes the MAC of RFC 5246, 6.2.3.1 with s2n_hmac_reset and          *)
(*    s2n_hmac_update over seq, t, v and the length of the payload (2 bytes  *)
(*    each, with s2n_hmac_update_u16), increments the sequence number with   *)
(*    s2n_increment_sequence_number (if it wraps around, seq was 2^64 - 1,   *)
(*    the error S2N_ERR_RECORD_LIMIT is reported and the result is -1), and  *)
(*    updates the MAC with the payload (s2n_hmac_update reports              *)
(*    S2N_ERR_INTEGER_OVERFLOW for more than 17535 bytes; the result is then *)
(*    -1);                                                                   *)
(*  - writes the MAC with s2n_hmac_digest (no bytes for the algorithm 0) and *)
(*    compares it with the last 0 bytes of the record with                   *)
(*    s2n_hmac_digest_verify, which accepts;                                 *)
(*  - sets the read cursor of in back to 0 (s2n_stuffer_reread), removes the *)
(*    bytes of in after the payload with s2n_stuffer_wipe_n (overwritten     *)
(*    with 0x77; the count is the bytes in the stuffer less the payload, by  *)
(*    s2n_sub_overflow), sets the 32-bit in_status of the connection to 1    *)
(*    and returns 0.                                                         *)
(*                                                                           *)
(* So after a successful parse in holds exactly the record's body ct (read   *)
(* cursor 0, write cursor len), the sequence number is incremented,          *)
(* in_status is 1, and the MAC state has its key again (with the AWS-LC      *)
(* contexts of its inner and outer hash states changed, s2n_hmac_frame); of  *)
(* the connection only these fields and the tainted flag of in have changed. *)
(* The outcome is s2n_record_parse_stream_result_gcc13_O2 below, for the     *)
(* result r and the contents M of the memory at the return; for the two      *)
(* errors it states the error code, the sequence number and in_status only.  *)
(* The MAC of RFC 5246 is not part of TLS 1.3 (RFC 8446, 5.1: records before *)
(* the keys are established are TLSPlaintext, with no protection); with the  *)
(* null MAC it adds no bytes and accepts any record, so the plaintext is the *)
(* record's fragment. Nothing here limits the length of a plaintext record  *)
(* to 2^14 (RFC 8446, 5.1); s2n_hmac_update rejects only payloads above      *)
(* 17535 bytes, after the sequence number has been incremented.              *)
(*                                                                           *)
(* The statement assumes the null cipher and the null MAC (other stream      *)
(* ciphers and MACs are not covered), a protocol version other than SSLv3    *)
(* (30, whose MAC omits the version), the invariants of a valid stuffer for  *)
(* in (and a data pointer that is not NULL), that in holds the record (read *)
(* cursor 0, len <= iwc), and that the regions are disjoint. It has the      *)
(* contracts of crypto_contracts.ml for the digest functions of AWS-LC that  *)
(* the HMAC functions call as hypotheses, and the relocated slots of the     *)
(* functions of s2n_evp_hash as preconditions, as the theorems of those      *)
(* functions do. It uses 208 bytes of stack for its frame and 4192 more for  *)
(* its callees, for AWS-LC functions that use at most sk <= 4032 bytes (the  *)
(* HMAC functions need sk + 160).                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_aead_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_reset_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_verify_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_increment_sequence_number_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reread_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sub_overflow_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_n_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The field of struct s2n_cipher for the decrypt function of a stream       *)
(* cipher (from gen_offsets.py with the structure added).                    *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_cipher__io__stream__decrypt",8;
  "s2n_cipher__io__stream__decrypt_size",8];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_record_parse_stream"; "s2n_stream_cipher_null_endecrypt";
   "s2n_hmac_update_u16"; "s2n_connection_size"; "s2n_connection__in";
   "s2n_connection__in__blob__size"; "s2n_connection__in__read_cursor";
   "s2n_connection__in__write_cursor"; "s2n_connection__in__tainted";
   "s2n_connection__actual_protocol_version"; "s2n_connection__in_status";
   "s2n_cipher_suite_size"; "s2n_cipher_suite__record_alg";
   "s2n_record_algorithm_size"; "s2n_cipher_size"; "data_s2n_evp_hash";
   "s2n_hash__copy"; "s2n_hash__update"; "s2n_hash__digest";
   "s2n_evp_hash_copy"; "s2n_evp_hash_update"; "s2n_evp_hash_digest";
   "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_size"; "got_EVP_DigestFinal_ex";
   "got_EVP_DigestFinalXOF"; "got_EVP_MD_CTX_copy_ex";
   "got_EVP_DigestUpdate"; "got_memset"; "libs2n_data"; "libs2n_data_size";
   "S2N_ERR_RECORD_LIMIT"; "S2N_ERR_INTEGER_OVERFLOW"];;

(* ------------------------------------------------------------------------- *)
(* The outcome of the function, for the result r (the 64-bit x0) and the     *)
(* contents M of the memory when it returns: the sequence number is          *)
(* incremented, and then the errors of the increment and of the size of the  *)
(* payload (with in_status unchanged), or success: AWS-LC's region has new   *)
(* contents m' in which the contexts of mac other than its inner and outer   *)
(* ones keep their relations, the MAC state has its key, and in holds the    *)
(* record's body.                                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_record_parse_stream_result_gcc13_O2 = new_definition
 `s2n_record_parse_stream_result_gcc13_O2
    (pc:num) (conn:int64) (tlsb:int64) (seqp:int64) (idata:int64)
    (iwc:int32) (ifl:byte) (isv:int32) (seq:byte list) (len:int16)
    (ct:byte list) (mac:int64) (ictx:int64) (ikctx:int64) (octx:int64)
    (okctx:int64) (mkey:byte list) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (H:num->byte list->byte list)
    (ko:num->K) (m:num) (ka:int64) (kl:num) (r:int64) (M:int64->byte) <=>
    read (bytelist(seqp,8)) M = tls_uint 8 (tls_num seq + 1) /\
    (if ~(tls_num seq + 1 < 2 EXP 64) then
       r = word 0xffffffff /\
       read (bytes32(word_add tlsb (word tls_s2n_errno))) M =
       word S2N_ERR_RECORD_LIMIT /\
       read (bytes32(word_add conn (word s2n_connection__in_status))) M = isv
     else if 17535 < val len then
       r = word 0xffffffff /\
       read (bytes32(word_add tlsb (word tls_s2n_errno))) M =
       word S2N_ERR_INTEGER_OVERFLOW /\
       read (bytes32(word_add conn (word s2n_connection__in_status))) M = isv
     else
       r = word 0 /\
       (?m'. read (bytes(ka,kl)) M = m' /\
             s2n_hmac_frame mdr ko m [ictx; octx] m' /\
             (!s. read memory s = M
                  ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m' mac ictx ikctx
                        octx okctx 0 mkey s)) /\
       read (bytes32(word_add conn
              (word s2n_connection__in__read_cursor))) M = word 0 /\
       read (bytes32(word_add conn
              (word s2n_connection__in__write_cursor))) M = word(val len) /\
       read (bytes8(word_add conn (word s2n_connection__in__tainted))) M =
       word_or ifl (word 4) /\
       read (bytelist(idata,val len)) M = ct /\
       read (bytelist(word_add idata (word(val len)),val iwc - val len)) M =
       REPLICATE (val iwc - val len) (word 0x77) /\
       read (bytes32(word_add conn (word s2n_connection__in_status))) M =
       word 1)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_PARSE_STREAM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!cs conn h ivp mac seqp key ra c t v len idata isize iwc ifl apv isv seq
   ct ictx ikctx octx okctx mkey mds (H:num->byte list->byte list) HL m pc
   returnaddress stackpointer tga msf mdf szf fnf xff cpf duf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     sk <= 4032 /\ ~(val apv = 30) /\ ~(h = word 0) /\ ~(seqp = word 0) /\
     ~(idata = word 0) /\ val len <= val iwc /\ val iwc <= val isize /\
     val idata + val isize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 4400),4400))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; conn,s2n_connection_size;
          idata,val isize; seqp,8; h,6; mac,432;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size; idata,val isize; seqp,8;
          h,6; mac,432; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; idata,val isize; seqp,8; h,6; mac,432;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size] /\
     ALL (nonoverlapping (idata,val isize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; seqp,8; h,6; mac,432; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size] /\
     ALL (nonoverlapping (seqp,8))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; h,6; mac,432; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size] /\
     ALL (nonoverlapping (mac,432))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; h,6; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; h,6; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_record_parse_stream) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [cs; conn; h; ivp; mac; seqp; key] s /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes64(word_add c
                      (word s2n_cipher__io__stream__decrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               read (memory :> bytes8 h) s = t /\
               read (memory :> bytes16(word_add h (word 2))) s = v /\
               read (memory :> bytes16(word_add h (word 4))) s = len /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = idata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__read_cursor))) s = word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__write_cursor))) s = iwc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__tainted))) s = ifl /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in_status))) s = isv /\
               read (memory :> bytelist(seqp,8)) s = seq /\
               read (memory :> bytelist(idata,val len)) s = ct /\
               s2n_hmac_keyed_gcc13_O2 pc mds mdr H m mac ictx ikctx octx
                 okctx 0 mkey s /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               s2n_record_parse_stream_result_gcc13_O2 pc conn tlsb seqp idata
                iwc ifl isv seq len ct mac ictx ikctx octx okctx mkey mds mdr
                H ko m ka kl (read X0 s) (read memory s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4400),4400);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in__read_cursor),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in__tainted),1);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in_status),4);
                      memory :> bytes(idata,val isize);
                      memory :> bytes(seqp,8);
                      memory :> bytes(mac,432);
                      memory :> bytes(ka,kl)])`;;

let S2N_RECORD_PARSE_STREAM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECORD_PARSE_STREAM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
