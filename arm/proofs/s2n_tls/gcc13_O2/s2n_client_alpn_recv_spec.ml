(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_alpn_recv(conn, extension) in the image: the receipt by a      *)
(* server of the application_layer_protocol_negotiation extension of a       *)
(* ClientHello (RFC 7301, 3.1: a ProtocolNameList, a vector of ProtocolNames *)
(* with a length of 2 bytes; the syntax is in                                *)
(* s2n_protocol_preferences_read_spec.ml), whose data are the bytes l        *)
(* between the read and write cursors of the struct s2n_stuffer at extension *)
(* (as in s2n_stuffer_read_bytes_spec.ml), for the struct s2n_connection at  *)
(* conn. The server's protocols are the blob that                            *)
(* s2n_connection_get_protocol_preferences gives: the list of the connection *)
(* if its size osize is not 0, otherwise that of its configuration config    *)
(* (s2n_alpn_prefs_gcc13_O2 below); for a NULL conn or config the error      *)
(* S2N_ERR_NULL is reported. If the server's list (the psize bytes sv at     *)
(* pdata) is empty, the extension is ignored: the result is 0 and nothing is *)
(* read. Otherwise the function reads the 2-byte length n of the client's    *)
(* list with s2n_stuffer_read_uint16 (S2N_ERR_STUFFER_OUT_OF_DATA for fewer  *)
(* than 2 bytes); if n is larger than the bytes left, or at most 2, the list *)
(* is ignored (the result is 0, the read cursor after the length). Otherwise *)
(* it takes the n bytes cl of the list with s2n_stuffer_raw_read (which sets *)
(* the tainted flag of the stuffer), makes a blob of them (s2n_blob_init)    *)
(* and a stuffer of the server's list in its frame (s2n_stuffer_init and     *)
(* s2n_stuffer_skip_write), and the result is that of                        *)
(* s2n_select_server_preference_protocol (see its spec, a contract): -1 with *)
(* S2N_ERR_BAD_MESSAGE if a name cannot be read, otherwise 0, with the first *)
(* protocol of the server's list that the client's contains copied, with a   *)
(* NUL byte after it, to the 256 bytes at                                    *)
(* s2n_connection__application_protocol (the bytes after the NUL byte keep   *)
(* their values: s2n_alpn_protocol_gcc13_O2 of                               *)
(* s2n_select_server_preference_protocol_spec.ml), or none. Except where a   *)
(* protocol is chosen, the field keeps its contents ap. The decoder          *)
(* s2n_get_alpn_list_gcc13_O2 below gives the reading of the list:           *)
(* SOME(SOME cl,r) for the list cl taken and the bytes r after it,           *)
(* SOME(NONE,r) for a list ignored, NONE for the error.                      *)
(*                                                                           *)
(* The relation with RFC 7301 (the lemmas after the decoder): for a          *)
(* ProtocolNameList that the RFC's decoder accepts, the list is taken unless *)
(* it is 2 bytes long (a single name of one byte, which the RFC allows and   *)
(* the function ignores) (RFC), and the protocol chosen is then the first    *)
(* name of the server's list (if it is well formed) that is in the client's  *)
(* (SELECT_RFC). Lists that the RFC rejects are ignored if their length does *)
(* not fit or is below 3 (IGNORED), and otherwise rejected only if the scan  *)
(* for a server's name reaches a name that cannot be read: the client's list *)
(* is read only up to the name found. RFC 7301 (3.2) asks a server that      *)
(* supports none of the client's protocols to respond with a fatal           *)
(* no_application_protocol alert; here no protocol is chosen and the result  *)
(* is 0 (the caller decides).                                                *)
(*                                                                           *)
(* The function uses 128 bytes of stack for its frame and 336 more for its   *)
(* callees. The statement assumes that the stack does not contain the        *)
(* address 0 (the range word 0,1 in the list of ranges disjoint from it, as  *)
(* in s2n_realloc_spec.ml), so that the structures in the frame are not      *)
(* NULL; the invariants of a valid stuffer for the extension, with a         *)
(* non-NULL extension whose data are not NULL (as for the recv callbacks of  *)
(* s2n_extension_recv_spec.ml); that the data of the server's list are not   *)
(* NULL; that no data reach the end of the address space; and the contracts  *)
(* of memmove and memcmp for s2n_select_server_preference_protocol.          *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_preferences_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_select_server_preference_protocol_spec.ml";;

let () = ignore(layout "s2n_connection__application_protocol");;
let () = ignore(layout "s2n_connection__application_protocols_overridden");;
let () = ignore(layout "s2n_config__application_protocols");;

(* ------------------------------------------------------------------------- *)
(* The server's list (the blob of s2n_connection_get_protocol_preferences),  *)
(* and the reading of the client's list as a decoder.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_alpn_prefs_gcc13_O2 = new_definition
 `s2n_alpn_prefs_gcc13_O2 (conn:int64) (osize:int32) (config:int64) =
    if ~(osize = word 0)
    then word_add conn (word s2n_connection__application_protocols_overridden)
    else word_add config (word s2n_config__application_protocols)`;;

let s2n_get_alpn_list_gcc13_O2 = new_definition
 `s2n_get_alpn_list_gcc13_O2 l =
    tls_bind (tls_get_uint 2 l)
     (\n r. if LENGTH r < n \/ n <= 2 then SOME(NONE,r)
            else tls_bind (tls_get_bytes n r) (\b r. SOME(SOME b,r)))`;;

(* ------------------------------------------------------------------------- *)
(* The relation with RFC 7301. RFC: for a ProtocolNameList ps that the RFC's *)
(* decoder accepts, the bytes of its names are taken, unless they are only   *)
(* 2 bytes (one name of one byte), when the list is ignored. IGNORED: a      *)
(* length larger than the bytes left, or below 3, is ignored (the RFC's      *)
(* decoder rejects the lengths below 2 and larger than the bytes left).      *)
(* NONE: the error is for fewer than 2 bytes. SELECT_RFC: for a server's     *)
(* list and a client's list of well-formed names, the protocol chosen by     *)
(* s2n_select_server_preference_protocol is the first name of the server's   *)
(* list that is in the client's, or none (CONTAINS_RFC for one name).        *)
(* SELECT_LAX: the client's list is read only up to the name found, so bytes *)
(* after it, whatever they are, do not prevent the choice.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_ALPN_GET_NAME_APPEND = prove
 (`!p r. s2n_ppr_tls_protocol_name_wf p
         ==> s2n_ppr_tls_get_protocol_name
              (APPEND (s2n_ppr_tls_protocol_name p) r) = SOME(p,r)`,
  MESON_TAC[REWRITE_RULE[tls_decodes] S2N_PPR_TLS_DECODES_GET_PROTOCOL_NAME]);;

let S2N_ALPN_LENGTH_NAME = prove
 (`!p. LENGTH(s2n_ppr_tls_protocol_name p) = 1 + LENGTH p`,
  REWRITE_TAC[s2n_ppr_tls_protocol_name; LENGTH_TLS_VECTOR]);;

let S2N_ALPN_CONTAINS_RFC = prove
 (`!ps p k.
     ALL s2n_ppr_tls_protocol_name_wf ps /\
     LENGTH(tls_list s2n_ppr_tls_protocol_name ps) <= k
     ==> ?r. s2n_alpn_contains_gcc13_O2 k
              (tls_list s2n_ppr_tls_protocol_name ps) p = SOME(MEM p ps,r)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[TLS_LIST_CLAUSES; ALL; MEM] THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THEN
    REWRITE_TAC[s2n_alpn_contains_gcc13_O2] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:byte list`; `k:num`] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND; S2N_ALPN_LENGTH_NAME]) THEN
  SUBGOAL_THEN `?k'. k = SUC k'` (X_CHOOSE_THEN `k':num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `k - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_alpn_contains_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_ALPN_GET_NAME_APPEND; tls_bind] THEN
  REWRITE_TAC[GSYM LENGTH_EQ_NIL; LENGTH_APPEND; S2N_ALPN_LENGTH_NAME;
              ARITH_RULE `~((1 + a) + b = 0)`] THEN
  ASM_CASES_TAC `h:byte list = p` THEN ASM_REWRITE_TAC[] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:byte list`; `k':num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

let S2N_ALPN_SELECT_RFC = prove
 (`!ss ps k.
     ALL s2n_ppr_tls_protocol_name_wf ss /\
     ALL s2n_ppr_tls_protocol_name_wf ps /\
     LENGTH(tls_list s2n_ppr_tls_protocol_name ss) <= k
     ==> ?r. s2n_alpn_select_gcc13_O2 k
              (tls_list s2n_ppr_tls_protocol_name ss)
              (tls_list s2n_ppr_tls_protocol_name ps) =
             SOME((if FILTER (\p. MEM p ps) ss = [] then NONE
                   else SOME(HD(FILTER (\p. MEM p ps) ss))),r)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[TLS_LIST_CLAUSES; ALL; FILTER] THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THEN
    REWRITE_TAC[s2n_alpn_select_gcc13_O2] THEN DISCH_TAC THEN
    EXISTS_TAC `[]:byte list` THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`ps:(byte list)list`; `k:num`] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND; S2N_ALPN_LENGTH_NAME]) THEN
  SUBGOAL_THEN `?k'. k = SUC k'` (X_CHOOSE_THEN `k':num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `k - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_alpn_select_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_ALPN_GET_NAME_APPEND; tls_bind] THEN
  SUBGOAL_THEN `~(APPEND (s2n_ppr_tls_protocol_name h)
                         (tls_list s2n_ppr_tls_protocol_name t) = [])`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL; LENGTH_APPEND; S2N_ALPN_LENGTH_NAME] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`ps:(byte list)list`; `h:byte list`;
                `LENGTH(tls_list s2n_ppr_tls_protocol_name ps)`]
    S2N_ALPN_CONTAINS_RFC) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:byte list` SUBST1_TAC) THEN
  REWRITE_TAC[tls_bind] THEN
  ASM_CASES_TAC `MEM (h:byte list) ps` THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL; HD] THENL
   [EXISTS_TAC `tls_list s2n_ppr_tls_protocol_name t` THEN REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_ALPN_SELECT_LAX = prove
 (`!p rest.
     s2n_ppr_tls_protocol_name_wf p
     ==> s2n_alpn_select_gcc13_O2 (LENGTH(s2n_ppr_tls_protocol_name p))
          (s2n_ppr_tls_protocol_name p)
          (APPEND (s2n_ppr_tls_protocol_name p) rest) = SOME(SOME p,[])`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_ALPN_LENGTH_NAME; ARITH_RULE `1 + n = SUC n`] THEN
  REWRITE_TAC[s2n_alpn_select_gcc13_O2; GSYM LENGTH_EQ_NIL;
              S2N_ALPN_LENGTH_NAME; ARITH_RULE `~(1 + n = 0)`] THEN
  MP_TAC(SPECL [`p:byte list`; `[]:byte list`] S2N_ALPN_GET_NAME_APPEND) THEN
  ASM_REWRITE_TAC[APPEND_NIL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[tls_bind; LENGTH_APPEND; S2N_ALPN_LENGTH_NAME] THEN
  REWRITE_TAC[ARITH_RULE `(1 + n) + m = SUC(n + m)`] THEN
  REWRITE_TAC[s2n_alpn_contains_gcc13_O2; GSYM LENGTH_EQ_NIL; LENGTH_APPEND;
              S2N_ALPN_LENGTH_NAME; ARITH_RULE `~((1 + n) + m = 0)`] THEN
  ASM_SIMP_TAC[S2N_ALPN_GET_NAME_APPEND; tls_bind]);;

let S2N_ALPN_TLS_UINT2 = prove
 (`!n r. n < 2 EXP 16
         ==> tls_get_uint 2 (APPEND (tls_uint 2 n) r) = SOME(n,r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_UINT] THEN
  ASM_REWRITE_TAC[ARITH_RULE `256 EXP 2 = 2 EXP 16`]);;

let S2N_GET_ALPN_LIST_GCC13_O2_RFC = prove
 (`!l ps r.
     s2n_ppr_tls_get_protocol_name_list l = SOME(ps,r)
     ==> s2n_get_alpn_list_gcc13_O2 l =
         if LENGTH(tls_list s2n_ppr_tls_protocol_name ps) <= 2
         then SOME(NONE,APPEND (tls_list s2n_ppr_tls_protocol_name ps) r)
         else SOME(SOME(tls_list s2n_ppr_tls_protocol_name ps),r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes]
    S2N_PPR_TLS_DECODES_GET_PROTOCOL_NAME_LIST] THEN
  REWRITE_TAC[s2n_ppr_tls_protocol_name_list_wf; tls_bounded;
              s2n_ppr_tls_protocol_name_list; tls_vector] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  ABBREV_TAC `b = tls_list s2n_ppr_tls_protocol_name ps` THEN
  REWRITE_TAC[s2n_get_alpn_list_gcc13_O2; GSYM APPEND_ASSOC] THEN
  SUBGOAL_THEN `LENGTH(b:byte list) < 2 EXP 16` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_ALPN_TLS_UINT2; tls_bind]] THEN
  REWRITE_TAC[LENGTH_APPEND; ARITH_RULE `~(a + b < a)`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes; I_THM] TLS_DECODES_GET_BYTES] THEN
  SUBGOAL_THEN `tls_get_bytes (LENGTH b) (APPEND b r) = SOME(b:byte list,r)`
   (fun th -> REWRITE_TAC[th; tls_bind]) THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes; I_THM] TLS_DECODES_GET_BYTES]);;

let S2N_GET_ALPN_LIST_GCC13_O2_IGNORED = prove
 (`!l. 2 <= LENGTH l /\
       (LENGTH l < 2 + tls_num(SUB_LIST(0,2) l) \/
        tls_num(SUB_LIST(0,2) l) <= 2)
       ==> s2n_get_alpn_list_gcc13_O2 l =
           SOME(NONE,SUB_LIST(2,LENGTH l - 2) l) /\
           (LENGTH l < 2 + tls_num(SUB_LIST(0,2) l) \/
            tls_num(SUB_LIST(0,2) l) < 2
            ==> s2n_ppr_tls_get_protocol_name_list l = NONE)`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `tls_get_uint 2 l =
                SOME(tls_num(SUB_LIST(0,2) l),SUB_LIST(2,LENGTH l - 2) l)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tls_get_uint; tls_get_bytes; tls_bind]; ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_get_alpn_list_gcc13_O2; tls_bind; LENGTH_SUB_LIST;
                  MIN; LE_REFL] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `LENGTH(l:byte list) - 2 < tls_num(SUB_LIST(0,2) l) \/
                  tls_num(SUB_LIST(0,2) l) <= 2`
     (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  REWRITE_TAC[s2n_ppr_tls_get_protocol_name_list; tls_get_vector_of;
              tls_get_vector] THEN
  ASM_REWRITE_TAC[tls_bind] THEN
  COND_CASES_TAC THEN REWRITE_TAC[tls_bind] THEN
  REWRITE_TAC[tls_get_bytes; LENGTH_SUB_LIST; MIN; LE_REFL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[tls_bind] THEN ASM_ARITH_TAC);;

let S2N_GET_ALPN_LIST_GCC13_O2_NONE = prove
 (`!l. s2n_get_alpn_list_gcc13_O2 l = NONE <=> LENGTH l < 2`,
  GEN_TAC THEN REWRITE_TAC[s2n_get_alpn_list_gcc13_O2] THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2` THEN
  ASM_REWRITE_TAC[tls_get_uint; tls_get_bytes; GSYM NOT_LT; tls_bind] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  REWRITE_TAC[tls_get_bytes] THEN COND_CASES_TAC THEN
  REWRITE_TAC[tls_bind; option_DISTINCT] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_ALPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension osize config pdata psize sv ap bdata bsize rc wc fl l
   pc returnaddress stackpointer tga mmf mcf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     ~(extension = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 464),464))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (extension,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 464),464; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word_sub stackpointer (word 464),464; tlsb,libs2n_tls_size] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_add conn
                (word s2n_connection__application_protocols_overridden__size),
                4))
           [word_sub stackpointer (word 464),464] /\
          ALL (nonoverlapping (word_add conn (word s2n_connection__config),8))
           [word_sub stackpointer (word 464),464] /\
          (~(osize = word 0) \/ ~(config = word 0)
           ==> ~(pdata = word 0) /\ val pdata + val psize < 2 EXP 64 /\
               ~(word_add conn (word s2n_connection__application_protocol) =
                 word 0) /\
               ALL (nonoverlapping (s2n_alpn_prefs_gcc13_O2 conn osize config,
                                    24))
                [word 0,1; word_sub stackpointer (word 464),464;
                 tlsb,libs2n_tls_size; extension,40] /\
               ALL (nonoverlapping (pdata,val psize))
                [word_sub stackpointer (word 464),464; tlsb,libs2n_tls_size;
                 extension,40] /\
               ALL (nonoverlapping
                     (word_add conn
                       (word s2n_connection__application_protocol),256))
                [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
                 word(pc + got_memmove),8; word(pc + got_memcmp),8;
                 word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
                 word_sub stackpointer (word 464),464; tlsb,libs2n_tls_size;
                 extension,40; bdata,val bsize; pdata,val psize;
                 s2n_alpn_prefs_gcc13_O2 conn osize config,24]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_alpn_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = extension /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                     (word
                      s2n_connection__application_protocols_overridden__size)))
                    s = osize /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    (~(osize = word 0) \/ ~(config = word 0)
                     ==> read (memory :> bytes64
                               (s2n_alpn_prefs_gcc13_O2 conn osize config)) s =
                         pdata /\
                         read (memory :> bytes32(word_add
                                (s2n_alpn_prefs_gcc13_O2 conn osize config)
                                (word 8))) s = psize /\
                         read (memory :> bytelist(pdata,val psize)) s = sv /\
                         read (memory :> bytes(word_add conn
                                (word s2n_connection__application_protocol),
                                256)) s = ap)) /\
               read (memory :> bytes64 extension) s = bdata /\
               read (memory :> bytes32(word_add extension (word 8))) s =
               bsize /\
               read (memory :> bytes32(word_add extension (word 24))) s = rc /\
               read (memory :> bytes32(word_add extension (word 28))) s = wc /\
               read (memory :> bytes8(word_add extension (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ osize = word 0 /\ config = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if psize = word 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add extension (word 24))) s =
                  rc /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__application_protocol),256)) s =
                  ap
                else if s2n_get_alpn_list_gcc13_O2 l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__application_protocol),256)) s =
                  ap
                else
                  !x r.
                    s2n_get_alpn_list_gcc13_O2 l = SOME(x,r)
                    ==> read (memory :> bytes32
                               (word_add extension (word 24))) s =
                        word(val wc - LENGTH r) /\
                        (x = NONE
                         ==> read X0 s = word 0 /\
                             read (memory :> bytes(word_add conn
                                   (word s2n_connection__application_protocol),
                                   256)) s = ap) /\
                        (!cl. x = SOME cl
                              ==> read (memory :> bytes8
                                         (word_add extension (word 36))) s =
                                  word_or fl (word 4) /\
                                  (if s2n_alpn_select_gcc13_O2 (LENGTH sv)
                                       sv cl = NONE
                                   then
                                     read X0 s = word 0xffffffff /\
                                     read (memory :> bytes32(word_add tlsb
                                            (word tls_s2n_errno))) s =
                                     word S2N_ERR_BAD_MESSAGE /\
                                     read (memory :> bytes(word_add conn
                                       (word
                                         s2n_connection__application_protocol),
                                       256)) s = ap
                                   else
                                     read X0 s = word 0 /\
                                     !y r'.
                                       s2n_alpn_select_gcc13_O2 (LENGTH sv)
                                        sv cl = SOME(y,r')
                                       ==> (y = NONE
                                            ==> read (memory :> bytes(word_add
                                                  conn (word
                                         s2n_connection__application_protocol),
                                                  256)) s = ap) /\
                                           (!p. y = SOME p
                                                ==> read (memory :> bytelist
                                                      (word_add conn (word
                                         s2n_connection__application_protocol),
                                                       LENGTH p)) s = p /\
                                                    read (memory :> bytes8
                                                      (word_add conn (word(
                                         s2n_connection__application_protocol
                                                       + LENGTH p)))) s =
                                                    word 0 /\
                                                    read (memory :> bytes
                                                      (word_add conn (word
                                         s2n_connection__application_protocol),
                                                       256)) s =
                                                    s2n_alpn_protocol_gcc13_O2
                                                     ap p)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 464),464)] ,,
           (if conn = word 0 \/ osize = word 0 /\ config = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add extension (word 24),4);
                   memory :> bytes(word_add extension (word 36),1);
                   memory :> bytes(word_add conn
                     (word s2n_connection__application_protocol),256);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CLIENT_ALPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CLIENT_ALPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
