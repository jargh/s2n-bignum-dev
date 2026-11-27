(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_cert_status_request_recv(conn, extension) in the image: the    *)
(* receipt by a server of the status_request extension of a ClientHello      *)
(* (RFC 6066, 8: a CertificateStatusRequest, the status_type, 1 for ocsp,    *)
(* followed for ocsp by an OCSPStatusRequest, a vector of responder IDs and  *)
(* a vector of request extensions, each with a length of 2 bytes), whose     *)
(* data are the bytes l between the read and write cursors of the struct     *)
(* s2n_stuffer at extension (as in s2n_stuffer_read_bytes_spec.ml), for the  *)
(* struct s2n_connection at conn. If l has fewer than 5 bytes (the size of   *)
(* the smallest OCSP request), the extension is ignored: nothing is read and *)
(* the result is 0. Otherwise the function reads the status_type, the first  *)
(* byte of l, with s2n_stuffer_read_uint8, and if it is 1 it sets the 32-bit *)
(* field s2n_connection__status_type of the connection to 1 (OCSP); the      *)
(* rest of the request is not read, and the result is 0. The decoder         *)
(* s2n_get_status_request_gcc13_O2 below gives this in the style of          *)
(* common/tls13.ml: SOME(ocsp,r) with ocsp true if OCSP is recorded and r    *)
(* the bytes left after those read; it never fails.                          *)
(*                                                                           *)
(* The relation with RFC 6066 (the syntax of an OCSP request is defined      *)
(* below with its decoder, to move to common/tls13.ml; the RFC defines no    *)
(* syntax for the other types): OCSP is recorded exactly for the data of at  *)
(* least 5 bytes whose first byte is 1, whatever follows, so for every OCSP  *)
(* request that the RFC's decoder accepts, but also for malformed ones       *)
(* (RFC lemma, and LAX for an example); the data ignored because they are    *)
(* too short are not OCSP requests (SHORT). Data of other types are ignored  *)
(* too.                                                                      *)
(*                                                                           *)
(* The function uses 48 bytes of stack for its frame and 80 more for         *)
(* s2n_stuffer_read_uint8. It reads the cursors of the stuffer without       *)
(* testing extension for NULL, and writes the field of conn without testing  *)
(* conn, so the statement assumes that they are not NULL; it also assumes    *)
(* the invariants of a valid stuffer that s2n_stuffer_read_uint8 needs, and  *)
(* that the data of its blob are not NULL (otherwise s2n_stuffer_read_uint8  *)
(* fails after advancing the cursor).                                        *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;

let () = ignore(layout "s2n_connection__status_type");;

(* ------------------------------------------------------------------------- *)
(* The syntax of RFC 6066, 8, for the status_type ocsp (1): the encoding of  *)
(* an OCSPStatusRequest with the responder IDs rs (each a vector of at least *)
(* one byte, in a vector of at most 2 EXP 16 - 1 bytes) and the bytes e of   *)
(* the request_extensions, its conditions and its decoder, in the style of   *)
(* common/tls13.ml (to move there).                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_csr_tls_ocsp_status_request = define
 `s2n_csr_tls_ocsp_status_request (rs:(byte list)list,e:byte list) =
    CONS (word 1)
     (APPEND (tls_vector 2 (tls_list (tls_vector 2) rs)) (tls_vector 2 e))`;;

let s2n_csr_tls_ocsp_status_request_wf = define
 `s2n_csr_tls_ocsp_status_request_wf (rs:(byte list)list,e:byte list) <=>
    ALL (tls_bounded 1 (2 EXP 16 - 1)) rs /\
    tls_bounded 0 (2 EXP 16 - 1) (tls_list (tls_vector 2) rs) /\
    tls_bounded 0 (2 EXP 16 - 1) e`;;

let s2n_csr_tls_get_ocsp_status_request = new_definition
 `s2n_csr_tls_get_ocsp_status_request l =
    tls_bind (tls_get_u8 l)
     (\t r. if t = word 1 then
              tls_bind (tls_get_vector_of 2 0 (2 EXP 16 - 1)
                         (tls_get_vector 2 1 (2 EXP 16 - 1)) r)
               (\rs r. tls_bind (tls_get_vector 2 0 (2 EXP 16 - 1) r)
                        (\e r. SOME((rs,e),r)))
            else NONE)`;;

let S2N_CSR_TLS_DECODES_GET_OCSP_STATUS_REQUEST = prove
 (`tls_decodes s2n_csr_tls_get_ocsp_status_request
    s2n_csr_tls_ocsp_status_request s2n_csr_tls_ocsp_status_request_wf`,
  let lth = prove
   (`tls_decodes
      (tls_get_vector_of 2 0 (2 EXP 16 - 1)
        (tls_get_vector 2 1 (2 EXP 16 - 1)))
      (\rs. tls_vector 2 (tls_list (tls_vector 2) rs))
      (\rs. ALL (tls_bounded 1 (2 EXP 16 - 1)) rs /\
            tls_bounded 0 (2 EXP 16 - 1) (tls_list (tls_vector 2) rs))`,
    MATCH_MP_TAC TLS_DECODES_GET_VECTOR_OF THEN
    SIMP_TAC[TLS_DECODES_GET_VECTOR; ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`]
    THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL; LENGTH_TLS_VECTOR] THEN ARITH_TAC)
  and vth = MATCH_MP TLS_DECODES_GET_VECTOR
     (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`) in
  REWRITE_TAC[tls_decodes; FORALL_PAIR_THM;
              s2n_csr_tls_get_ocsp_status_request;
              s2n_csr_tls_ocsp_status_request;
              s2n_csr_tls_ocsp_status_request_wf; TLS_BIND_EQ_SOME] THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes; APPEND] TLS_DECODES_GET_U8] THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; option_DISTINCT;
              TAUT `(if p then q else F) <=> p /\ q`] THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME; BETA_RULE(REWRITE_RULE[tls_decodes] lth);
              REWRITE_RULE[tls_decodes] vth; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[APPEND; GSYM APPEND_ASSOC; CONS_11] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* What the function does, as a decoder: data shorter than 5 bytes are left  *)
(* unread (OCSP not recorded); otherwise the first byte is read, and OCSP is *)
(* recorded if it is 1.                                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_get_status_request_gcc13_O2 = new_definition
 `s2n_get_status_request_gcc13_O2 (l:byte list) =
    if LENGTH l < 5 then SOME(F,l)
    else tls_bind (tls_get_u8 l) (\t r. SOME((t = word 1),r))`;;

(* ------------------------------------------------------------------------- *)
(* SOME: the decoder never fails; OCSP is recorded exactly for the data of   *)
(* at least 5 bytes that start with 1. RFC: for every OCSP request that the  *)
(* RFC's decoder accepts, OCSP is recorded and the rest of the request is    *)
(* left unread. SHORT: data of fewer than 5 bytes are not OCSP requests.     *)
(* LAX: some data for which OCSP is recorded are rejected by the RFC's       *)
(* decoder (here a request_extensions vector longer than the bytes left).    *)
(* ------------------------------------------------------------------------- *)

let S2N_GET_STATUS_REQUEST_GCC13_O2_SOME = prove
 (`!l. s2n_get_status_request_gcc13_O2 l =
       SOME((5 <= LENGTH l /\ HD l = word 1),
            (if LENGTH l < 5 then l else TL l))`,
  GEN_TAC THEN REWRITE_TAC[s2n_get_status_request_gcc13_O2] THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 5` THEN
  ASM_REWRITE_TAC[GSYM NOT_LT] THEN
  SUBGOAL_THEN `~(l:byte list = [])` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[tls_get_u8; tls_bind]]);;

let S2N_GET_STATUS_REQUEST_GCC13_O2_RFC = prove
 (`!l x r.
     s2n_csr_tls_get_ocsp_status_request l = SOME(x,r)
     ==> s2n_get_status_request_gcc13_O2 l =
         SOME(T,APPEND (TL(s2n_csr_tls_ocsp_status_request x)) r)`,
  REWRITE_TAC[REWRITE_RULE[tls_decodes]
    S2N_CSR_TLS_DECODES_GET_OCSP_STATUS_REQUEST] THEN
  REWRITE_TAC[FORALL_PAIR_THM; s2n_csr_tls_ocsp_status_request] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_GET_STATUS_REQUEST_GCC13_O2_SOME; APPEND; HD; TL;
                  LENGTH; LENGTH_APPEND; LENGTH_TLS_VECTOR] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[ARITH_RULE `~(SUC((2 + a) + (2 + b) + c) < 5)`] THEN
  ARITH_TAC);;

let S2N_GET_STATUS_REQUEST_GCC13_O2_SHORT = prove
 (`!l. LENGTH l < 5 ==> s2n_csr_tls_get_ocsp_status_request l = NONE`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `s2n_csr_tls_get_ocsp_status_request l` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_GET_STATUS_REQUEST_GCC13_O2_RFC) THEN
  ASM_REWRITE_TAC[S2N_GET_STATUS_REQUEST_GCC13_O2_SOME; option_INJ;
                  PAIR_EQ; option_DISTINCT] THEN
  ASM_ARITH_TAC);;

(* Evaluation of the RFC's decoder on explicit lists of bytes.               *)

let S2N_CSR_SUB_LIST_CONV =
  let cths = CONJUNCTS SUB_LIST_CLAUSES in
  let c0 = el 0 cths and c1 = el 1 cths and c2 = el 2 cths
  and c3 = el 3 cths in
  let rec conv tm =
    (GEN_REWRITE_CONV I [c0; c1] ORELSEC
     (LAND_CONV(LAND_CONV num_CONV) THENC GEN_REWRITE_CONV I [c2] THENC
      conv) ORELSEC
     (LAND_CONV(RAND_CONV num_CONV) THENC GEN_REWRITE_CONV I [c3] THENC
      RAND_CONV conv)) tm in
  fun tm -> match tm with
     Comb(Comb(Const("SUB_LIST",_),_),_) -> conv tm
   | _ -> failwith "S2N_CSR_SUB_LIST_CONV";;

let S2N_CSR_EVAL_CONV =
  let base = [s2n_csr_tls_get_ocsp_status_request; tls_get_u8; NOT_CONS_NIL;
              HD; TL; tls_get_vector_of; tls_get_vector; tls_get_uint;
              tls_get_bytes; tls_num; REVERSE; APPEND; num_of_bytelist;
              tls_get_list; tls_bind; LE_0; LENGTH] in
  REPEATC(CHANGED_CONV(REWRITE_CONV base THENC
     TOP_DEPTH_CONV S2N_CSR_SUB_LIST_CONV THENC
     DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)));;

let S2N_GET_STATUS_REQUEST_GCC13_O2_LAX = prove
 (`s2n_get_status_request_gcc13_O2 [word 1; word 0; word 0; word 0; word 1] =
   SOME(T,[word 0; word 0; word 0; word 1]) /\
   s2n_csr_tls_get_ocsp_status_request
    [word 1; word 0; word 0; word 0; word 1] = NONE`,
  REWRITE_TAC[S2N_GET_STATUS_REQUEST_GCC13_O2_SOME] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
  REWRITE_TAC[HD; TL; ARITH] THEN
  CONV_TAC(LAND_CONV S2N_CSR_EVAL_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_CERT_STATUS_REQUEST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension st bdata bsize rc wc l pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(conn = word 0) /\ ~(extension = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 128),128))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (extension,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping
           (word_add conn (word s2n_connection__status_type),4))
         [word pc,libs2n_size; word_sub stackpointer (word 128),128;
          extension,40; tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_cert_status_request_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = extension /\
               read (memory :> bytes32
                      (word_add conn (word s2n_connection__status_type))) s =
               st /\
               read (memory :> bytes64 extension) s = bdata /\
               read (memory :> bytes32(word_add extension (word 8))) s =
               bsize /\
               read (memory :> bytes32(word_add extension (word 24))) s = rc /\
               read (memory :> bytes32(word_add extension (word 28))) s = wc /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               !ocsp r. s2n_get_status_request_gcc13_O2 l = SOME(ocsp,r)
                        ==> read (memory :> bytes32
                                   (word_add extension (word 24))) s =
                            word(val wc - LENGTH r) /\
                            read (memory :> bytes32
                                   (word_add conn
                                     (word s2n_connection__status_type))) s =
                            (if ocsp then word 1 else st))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 128),128);
                      memory :> bytes(word_add extension (word 24),4);
                      memory :> bytes(word_add conn
                                       (word s2n_connection__status_type),4);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_CLIENT_CERT_STATUS_REQUEST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_CERT_STATUS_REQUEST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
