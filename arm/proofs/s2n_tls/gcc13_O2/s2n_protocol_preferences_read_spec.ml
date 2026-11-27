(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_protocol_preferences_read(protocol_preferences, protocol) in the      *)
(* image: the decoding of one ProtocolName (RFC 7301, 3.1: a vector of 1 to  *)
(* 255 bytes with a length of 1 byte) from the struct s2n_stuffer at         *)
(* protocol_preferences (as in s2n_stuffer_read_bytes_spec.ml) into the      *)
(* struct s2n_blob at protocol (as in s2n_blob_init_spec.ml), as in the      *)
(* lists of protocols of ALPN. If the stuffer or the blob is NULL, the error *)
(* S2N_ERR_NULL is reported. Otherwise, with l the bytes of the stuffer      *)
(* between its read and write cursors, the function reads the length n with  *)
(* s2n_stuffer_read_uint8 (S2N_ERR_STUFFER_OUT_OF_DATA if l is empty), then  *)
(* reports S2N_ERR_SAFETY if n is 0, takes the n bytes with                  *)
(* s2n_stuffer_raw_read (which sets the tainted flag of the stuffer; if      *)
(* fewer than n bytes are left it fails and the function reports             *)
(* S2N_ERR_NULL, the read cursor being after the length), and points the     *)
(* blob at them with s2n_blob_init. The result is 0, or -1 on errors.        *)
(*                                                                           *)
(* This is exactly the decoder of ProtocolName of RFC 7301, whose syntax is  *)
(* defined below (with that of ProtocolNameList, a vector of ProtocolNames   *)
(* of 2 to 2 EXP 16 - 1 bytes with a length of 2 bytes, for                  *)
(* s2n_client_alpn_recv_spec.ml), in the style of common/tls13.ml and to     *)
(* move there: the blob is set to the name p exactly if the decoder gives    *)
(* SOME(p,r), with the read cursor before the rest r, and the errors are the *)
(* cases where it gives NONE.                                                *)
(*                                                                           *)
(* The function uses 48 bytes of stack for its frame and 80 more for its     *)
(* callees. The statement assumes the invariants of a valid stuffer that the *)
(* callees need, and that the data of its blob are not NULL (otherwise       *)
(* s2n_stuffer_read_uint8 fails after advancing the cursor) and do not reach *)
(* the end of the address space (so that the pointer to the name is not      *)
(* NULL).                                                                    *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The syntax of RFC 7301, 3.1 (application_layer_protocol_negotiation), in  *)
(* the style of common/tls13.ml (to move there): ProtocolName, a vector of 1 *)
(* to 2 EXP 8 - 1 bytes, and ProtocolNameList, a vector of ProtocolNames of  *)
(* 2 to 2 EXP 16 - 1 bytes, with their decoders.                             *)
(* ------------------------------------------------------------------------- *)

let s2n_ppr_tls_protocol_name = new_definition
 `s2n_ppr_tls_protocol_name (p:byte list) = tls_vector 1 p`;;

let s2n_ppr_tls_protocol_name_wf = new_definition
 `s2n_ppr_tls_protocol_name_wf (p:byte list) <=>
    tls_bounded 1 (2 EXP 8 - 1) p`;;

let s2n_ppr_tls_protocol_name_list = new_definition
 `s2n_ppr_tls_protocol_name_list (ps:(byte list)list) =
    tls_vector 2 (tls_list s2n_ppr_tls_protocol_name ps)`;;

let s2n_ppr_tls_protocol_name_list_wf = new_definition
 `s2n_ppr_tls_protocol_name_list_wf (ps:(byte list)list) <=>
    ALL s2n_ppr_tls_protocol_name_wf ps /\
    tls_bounded 2 (2 EXP 16 - 1) (tls_list s2n_ppr_tls_protocol_name ps)`;;

let s2n_ppr_tls_get_protocol_name = new_definition
 `s2n_ppr_tls_get_protocol_name = tls_get_vector 1 1 (2 EXP 8 - 1)`;;

let s2n_ppr_tls_get_protocol_name_list = new_definition
 `s2n_ppr_tls_get_protocol_name_list =
    tls_get_vector_of 2 2 (2 EXP 16 - 1) s2n_ppr_tls_get_protocol_name`;;

let S2N_PPR_TLS_DECODES_GET_PROTOCOL_NAME = prove
 (`tls_decodes s2n_ppr_tls_get_protocol_name s2n_ppr_tls_protocol_name
               s2n_ppr_tls_protocol_name_wf`,
  TLS_DECODES_ALIAS_TAC
   [s2n_ppr_tls_get_protocol_name; s2n_ppr_tls_protocol_name;
    s2n_ppr_tls_protocol_name_wf]
   (MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 8 - 1 < 256 EXP 1`)));;

let S2N_PPR_TLS_DECODES_GET_PROTOCOL_NAME_LIST = prove
 (`tls_decodes s2n_ppr_tls_get_protocol_name_list
               s2n_ppr_tls_protocol_name_list
               s2n_ppr_tls_protocol_name_list_wf`,
  MP_TAC(ISPECL [`2`; `2`; `2 EXP 16 - 1`; `s2n_ppr_tls_get_protocol_name`;
                 `s2n_ppr_tls_protocol_name`; `s2n_ppr_tls_protocol_name_wf`]
         TLS_DECODES_GET_VECTOR_OF) THEN
  REWRITE_TAC[S2N_PPR_TLS_DECODES_GET_PROTOCOL_NAME] THEN
  ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[s2n_ppr_tls_protocol_name; GSYM LENGTH_EQ_NIL;
                LENGTH_TLS_VECTOR] THEN ARITH_TAC;
    DISCH_THEN(TLS_DECODES_ALIAS_TAC
     [s2n_ppr_tls_get_protocol_name_list; s2n_ppr_tls_protocol_name_list;
      s2n_ppr_tls_protocol_name_list_wf])]);;

(* ------------------------------------------------------------------------- *)
(* The cases of the decoder of ProtocolName: no byte, a length of 0, a       *)
(* length larger than the bytes after it (NONE), and the name otherwise.     *)
(* ------------------------------------------------------------------------- *)

let S2N_PPR_TLS_GET_PROTOCOL_NAME_CASES = prove
 (`!l. s2n_ppr_tls_get_protocol_name l =
       if l = [] then NONE
       else if HD l = word 0 then NONE
       else if LENGTH l < 1 + val(HD l) then NONE
       else SOME(SUB_LIST(1,val(HD l)) l,
                 SUB_LIST(1 + val(HD l),LENGTH l - (1 + val(HD l))) l)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_ppr_tls_get_protocol_name; tls_get_vector; tls_get_uint;
              tls_get_bytes; LENGTH; NOT_CONS_NIL; tls_bind; HD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `1 <= SUC n`; tls_bind] THEN
  REWRITE_TAC[num_CONV `1`; SUB_LIST_CLAUSES; tls_bind; HD; LENGTH] THEN
  REWRITE_TAC[tls_num; REVERSE; APPEND; num_of_bytelist; MULT_CLAUSES;
              ADD_CLAUSES; SUB_SUC; SUB_0; SUB_LIST_LENGTH; SUB_LIST_CLAUSES;
              LT_SUC; LENGTH_SUB_LIST; MIN; LE_REFL] THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN
  MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[ARITH_RULE `x < 2 EXP 8 ==> x <= 255`] THEN
  ASM_CASES_TAC `val(h:byte) = 0` THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(v = 0) ==> 1 <= v`; GSYM NOT_LT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer blob bdata bsize rc wc fl l pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 128),128))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0) /\ ~(blob = word 0)
      ==> ~(bdata = word 0) /\
          val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize < 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (blob,24))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
            ea,el; stuffer,40; bdata,val bsize])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_protocol_preferences_read) /\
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
               (if stuffer = word 0 \/ blob = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_ppr_tls_get_protocol_name l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(if l = [] then S2N_ERR_STUFFER_OUT_OF_DATA
                       else if HD l = word 0 then S2N_ERR_SAFETY
                       else S2N_ERR_NULL)
                else
                  !p r. s2n_ppr_tls_get_protocol_name l = SOME(p,r)
                        ==> read X0 s = word 0 /\
                            read (memory :> bytes32
                                   (word_add stuffer (word 24))) s =
                            word(val wc - LENGTH r) /\
                            read (memory :> bytes8
                                   (word_add stuffer (word 36))) s =
                            word_or fl (word 4) /\
                            read (memory :> bytes64 blob) s =
                            word_add bdata (word(val rc + 1)) /\
                            read (memory :> bytes32
                                   (word_add blob (word 8))) s =
                            word(LENGTH p) /\
                            read (memory :> bytes32(word_add blob (word 12)))
                                 s = word 0 /\
                            ~bit 0 (read (memory :> bytes8
                                           (word_add blob (word 16))) s) /\
                            read (memory :> bytelist
                                   (word_add bdata (word(val rc + 1)),
                                    LENGTH p)) s = p))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 128),128)] ,,
           (if stuffer = word 0 \/ blob = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(blob,24);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(word_add stuffer (word 36),1);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
