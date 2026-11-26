(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_server_name_parse(extension, server_name) in the image: the    *)
(* decoding of the first name of the data of a server_name extension         *)
(* (RFC 6066, 3: a ServerNameList, a vector of names with a length of 2      *)
(* bytes, each a type, 0 for host_name, and for a host name a vector of its  *)
(* bytes with a length of 2 bytes) from the struct s2n_stuffer at extension  *)
(* (as in s2n_stuffer_init_spec.ml) into the struct s2n_blob at server_name  *)
(* (as in s2n_blob_init_spec.ml). With l the bytes of the stuffer between    *)
(* its read and write cursors, it reads the 2-byte length n of the list and  *)
(* checks only that n bytes are left; then it reads the type of the first    *)
(* name, which must be 0, and the 2-byte length of its bytes, which must be  *)
(* left; it takes these bytes h with s2n_stuffer_raw_read (which sets the    *)
(* tainted flag of the stuffer) and points the blob at them with             *)
(* s2n_blob_init. The other names of the list are not read, and the read     *)
(* cursor is left after h. The decoder s2n_get_server_name_gcc13_O2 below    *)
(* gives this in the style of common/tls13.ml: SOME(h,r) for the host name h *)
(* and the bytes r after it, NONE for an error. Its relation to RFC 6066     *)
(* (the lemmas after it): it accepts exactly the bytes that start with a     *)
(* 2-byte length of at most the bytes after it followed by the encoding of a *)
(* host name h (possibly empty, which the RFC excludes), whatever follows;   *)
(* for a list that the decoder tls_get_server_name_list of common/tls13.ml   *)
(* accepts, it gives the first name of the list.                             *)
(*                                                                           *)
(* The result is 0, or -1 on errors, with s2n_errno S2N_ERR_NULL for a NULL  *)
(* stuffer, S2N_ERR_STUFFER_OUT_OF_DATA if one of the reads finds too few    *)
(* bytes (s2n_server_name_out_of_data_gcc13_O2 below), and S2N_ERR_SAFETY    *)
(* for a list longer than the bytes left, a first name of another type or a  *)
(* host name longer than the bytes left. It uses 48 bytes of stack for its   *)
(* frame and 112 more for its callees. The statement assumes the invariants  *)
(* of a valid stuffer that the callees need, that the data of the blob of    *)
(* the stuffer are not NULL and end below the end of the address space (so   *)
(* that the pointer to h is not NULL), and that server_name is not NULL (for *)
(* a NULL server_name, s2n_blob_init fails after the reads, but its frame,   *)
(* 24 bytes at NULL, could include code).                                    *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The decoder of what the function accepts, and the condition for the error *)
(* S2N_ERR_STUFFER_OUT_OF_DATA (fewer than 2, 3 or 5 bytes for the three     *)
(* reads of numbers).                                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_get_server_name_gcc13_O2 = new_definition
 `s2n_get_server_name_gcc13_O2 l =
    tls_bind (tls_get_uint 2 l)
     (\n r. if LENGTH r < n then NONE
            else tls_bind (tls_get_u8 r)
                  (\t r. if t = word 0
                         then tls_get_vector 2 0 (2 EXP 16 - 1) r
                         else NONE))`;;

let s2n_server_name_out_of_data_gcc13_O2 = new_definition
 `s2n_server_name_out_of_data_gcc13_O2 (l:byte list) <=>
    LENGTH l < 2 \/
    ~(LENGTH l < 2 + tls_num(SUB_LIST(0,2) l)) /\
    (LENGTH l < 3 \/ EL 2 l = word 0 /\ LENGTH l < 5)`;;

(* ------------------------------------------------------------------------- *)
(* The relation with RFC 6066. SOME: the bytes accepted are a 2-byte length  *)
(* n of at most the bytes after it followed by the encoding tls_host_name h  *)
(* of a host name h (of fewer than 2 EXP 16 bytes), the result being h and   *)
(* the rest. RFC: for a ServerNameList hs that the RFC's decoder accepts,    *)
(* the result is the first name of hs and the encodings of the others        *)
(* followed by the rest.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_GET_SERVER_NAME_GCC13_O2_SOME = prove
 (`!l h r. s2n_get_server_name_gcc13_O2 l = SOME(h,r) <=>
           LENGTH h < 2 EXP 16 /\
           ?n. n < 2 EXP 16 /\ n <= 3 + LENGTH h + LENGTH r /\
               l = APPEND (tls_uint 2 n) (APPEND (tls_host_name h) r)`,
  let uth = REWRITE_RULE[tls_decodes] TLS_DECODES_GET_UINT
  and vth = REWRITE_RULE[tls_decodes] (MATCH_MP TLS_DECODES_GET_VECTOR
     (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`))
  and bth = REWRITE_RULE[tls_decodes; APPEND] TLS_DECODES_GET_U8 in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_get_server_name_gcc13_O2; TLS_BIND_EQ_SOME] THEN
  REWRITE_TAC[tls_host_name; tls_vector; APPEND; GSYM APPEND_ASSOC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `r0:byte list`] THEN
    REWRITE_TAC[uth] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; TLS_BIND_EQ_SOME] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; bth] THEN
    MAP_EVERY X_GEN_TAC [`t:byte`; `r1:byte list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; vth] THEN
    REWRITE_TAC[tls_bounded; tls_vector] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> is_var(lhs(concl th))))) THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LENGTH; LENGTH_APPEND; LENGTH_TLS_UINT]) THEN
    ASM_ARITH_TAC;
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`n:num`;
      `CONS (word 0:byte) (APPEND (tls_uint 2 (LENGTH(h:byte list)))
                           (APPEND h r))`] THEN
    ASM_REWRITE_TAC[uth; LENGTH; LENGTH_APPEND; LENGTH_TLS_UINT] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[TLS_BIND_EQ_SOME; bth] THEN
    MAP_EVERY EXISTS_TAC [`word 0:byte`;
      `APPEND (tls_uint 2 (LENGTH(h:byte list))) (APPEND h r)`] THEN
    REWRITE_TAC[vth; tls_bounded; tls_vector; GSYM APPEND_ASSOC] THEN
    ASM_ARITH_TAC]);;

let S2N_GET_SERVER_NAME_GCC13_O2_RFC = prove
 (`!l hs r.
     tls_get_server_name_list l = SOME(hs,r)
     ==> s2n_get_server_name_gcc13_O2 l =
         SOME(HD hs,APPEND (tls_list tls_host_name (TL hs)) r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_SERVER_NAME_LIST] THEN
  STRUCT_CASES_TAC(ISPEC `hs:(byte list)list` list_CASES) THEN
  REWRITE_TAC[tls_server_name_list_wf; tls_bounded; TLS_LIST_CLAUSES;
              LENGTH; ARITH] THEN
  REWRITE_TAC[ALL; HD; TL; S2N_GET_SERVER_NAME_GCC13_O2_SOME;
              tls_host_name_wf; tls_bounded] THEN
  REWRITE_TAC[tls_server_name_list; tls_vector; TLS_LIST_CLAUSES] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `LENGTH(APPEND (tls_host_name h) (tls_list tls_host_name t))` THEN
  REWRITE_TAC[GSYM APPEND_ASSOC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND; tls_host_name; LENGTH;
                              LENGTH_TLS_VECTOR]) THEN
  REWRITE_TAC[LENGTH_APPEND; tls_host_name; LENGTH; LENGTH_TLS_VECTOR] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_SERVER_NAME_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer blob bdata bsize rc wc fl l pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 160),160))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0)
      ==> ~(bdata = word 0) /\
          val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize < 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size] /\
          ~(blob = word 0) /\
          ALL (nonoverlapping (blob,24))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size;
            ea,el; stuffer,40; bdata,val bsize])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_server_name_parse) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = blob /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_get_server_name_gcc13_O2 l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(if s2n_server_name_out_of_data_gcc13_O2 l
                       then S2N_ERR_STUFFER_OUT_OF_DATA else S2N_ERR_SAFETY)
                else
                  !h r. s2n_get_server_name_gcc13_O2 l = SOME(h,r)
                        ==> read X0 s = word 0 /\
                            read (memory :> bytes32
                                   (word_add stuffer (word 24))) s =
                            word(val wc - LENGTH r) /\
                            read (memory :> bytes8
                                   (word_add stuffer (word 36))) s =
                            word_or fl (word 4) /\
                            read (memory :> bytelist
                                   (word_add bdata (word(val rc + 5)),
                                    LENGTH h)) s = h /\
                            read (memory :> bytes64 blob) s =
                            word_add bdata (word(val rc + 5)) /\
                            read (memory :> bytes32
                                   (word_add blob (word 8))) s =
                            word(LENGTH h) /\
                            read (memory :> bytes32(word_add blob (word 12)))
                                 s = word 0 /\
                            ~bit 0 (read (memory :> bytes8
                                           (word_add blob (word 16))) s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 160),160)] ,,
           (if stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(blob,24);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(word_add stuffer (word 36),1);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CLIENT_SERVER_NAME_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_SERVER_NAME_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
