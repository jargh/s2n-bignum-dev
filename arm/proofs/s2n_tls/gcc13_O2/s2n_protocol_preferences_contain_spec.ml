(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_protocol_preferences_contain(protocol_preferences, protocol,          *)
(* contains) in the image: whether a list of application protocols of ALPN   *)
(* (RFC 7301, 3.1: a sequence of ProtocolNames, each a length byte and the   *)
(* name, as in s2n_protocol_preferences_read_spec.ml, without an outer       *)
(* length), the csize bytes cl at the data cdata of the struct s2n_blob at   *)
(* protocol_preferences (as in s2n_blob_init_spec.ml), contains the name p,  *)
(* the psize bytes at the data pdata of the struct s2n_blob at protocol. If  *)
(* contains is NULL, or (after false is stored at contains)                  *)
(* protocol_preferences or protocol is, the error S2N_ERR_NULL is reported   *)
(* and the result is -1. Otherwise the function makes a stuffer of the list  *)
(* in its frame (s2n_stuffer_init and s2n_stuffer_skip_write) and reads the  *)
(* names in turn with s2n_protocol_preferences_read, until the end of the    *)
(* list, or a name equal to p (of the same size, and memcmp, called through  *)
(* the PLT, gives 0), for which it stores true (1) at contains; the result   *)
(* is then 0 (in w0: on a match it is memcmp's int). If a name cannot be     *)
(* read first, the result is -1, contains stays false and s2n_errno is the   *)
(* error of s2n_protocol_preferences_read (S2N_ERR_SAFETY for a length of 0, *)
(* S2N_ERR_NULL for a length larger than the bytes left). The names after    *)
(* the one found are not read. The decoder s2n_ppc_contains_gcc13_O2 below   *)
(* gives this: NONE for the error, SOME(b,r) for the answer b, with r the    *)
(* bytes after the name found ([] at the end of the list).                   *)
(*                                                                           *)
(* The relation with RFC 7301 (S2N_PPC_CONTAINS_RFC): for a list that the    *)
(* RFC's decoder of the names of a ProtocolNameList (tls_get_list, as in     *)
(* s2n_ppr_tls_get_protocol_name_list) accepts, the answer is whether p is   *)
(* one of its names. A list that the decoder rejects has a name that cannot  *)
(* be read, which is an error unless p comes before it.                      *)
(*                                                                           *)
(* The function uses 112 bytes of stack for its frame and 128 more for its   *)
(* callees. The statement assumes that the stack does not contain the        *)
(* address 0 (the range word 0,1 among those disjoint from it, as in         *)
(* s2n_client_alpn_recv_spec.ml), so that the blob of a name in the frame is *)
(* not NULL; that the data of the list are not NULL unless it is empty and   *)
(* do not reach the end of the address space; and the contracts of memcmp    *)
(* (as in s2n_cipher_suite_from_iana_spec.ml) and of memmove, for the        *)
(* callees.                                                                  *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cipher_suite_from_iana_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_protocol_preferences_read_spec.ml";;

let () = ignore(layout "s2n_protocol_preferences_contain");;
let () = ignore(layout "got_memcmp");;

(* ------------------------------------------------------------------------- *)
(* The search as a decoder: s2n_ppc_contains_gcc13_O2 k l p reads the names  *)
(* of l (at most k of them, enough for k = LENGTH l) until p, giving         *)
(* SOME(T,r) if p is found (r the bytes after it), SOME(F,[]) at the end of  *)
(* l, and NONE if a name cannot be read first.                               *)
(* ------------------------------------------------------------------------- *)

let s2n_ppc_contains_gcc13_O2 = new_recursive_definition num_RECURSION
 `(s2n_ppc_contains_gcc13_O2 0 (l:byte list) (p:byte list) =
     if l = [] then SOME(F,l) else NONE) /\
  (s2n_ppc_contains_gcc13_O2 (SUC k) l p =
     if l = [] then SOME(F,l)
     else tls_bind (s2n_ppr_tls_get_protocol_name l)
           (\q r. if q = p then SOME(T,r)
                  else s2n_ppc_contains_gcc13_O2 k r p))`;;

(* ------------------------------------------------------------------------- *)
(* The relation with RFC 7301: for a list of names that the RFC's decoder    *)
(* tls_get_list (of the names of a ProtocolNameList) accepts, the answer is  *)
(* membership; the error is only for lists that it rejects.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_PPC_CONTAINS_RFC = prove
 (`!k l p ps r.
     tls_get_list k s2n_ppr_tls_get_protocol_name l = SOME(ps,r)
     ==> ?r'. s2n_ppc_contains_gcc13_O2 k l p = SOME(MEM p ps,r')`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_get_list; s2n_ppc_contains_gcc13_O2] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN REWRITE_TAC[MEM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN REWRITE_TAC[MEM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME; option_INJ; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:byte list` (X_CHOOSE_THEN `r0:byte list`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `qs:(byte list)list`
      (X_CHOOSE_THEN `r1:byte list` STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    rhs(concl th) = `ps:(byte list)list`)) THEN
  REWRITE_TAC[MEM] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`r0:byte list`; `p:byte list`; `qs:(byte list)list`; `r1:byte list`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `r2:byte list`) THEN
  ASM_CASES_TAC `q:byte list = p` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let S2N_PPC_CONTAINS_NONE = prove
 (`!k l p.
     s2n_ppc_contains_gcc13_O2 k l p = NONE
     ==> tls_get_list k s2n_ppr_tls_get_protocol_name l = NONE`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`k:num`; `l:byte list`; `p:byte list`]
    S2N_PPC_CONTAINS_RFC) THEN
  SPEC_TAC(`tls_get_list k s2n_ppr_tls_get_protocol_name l`,
           `m:((byte list)list#byte list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_INJ; PAIR_EQ] THEN
  MESON_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PROTOCOL_PREFERENCES_CONTAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!prefs protocol contains cdata csize cl pdata psize p
   pc returnaddress stackpointer tga mmf mcf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 240),240))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(contains = word 0)
      ==> ALL (nonoverlapping (contains,1))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memcmp),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size;
            ea,el]) /\
     (~(contains = word 0) /\ ~(prefs = word 0) /\ ~(protocol = word 0)
      ==> (cdata = word 0 ==> csize = word 0) /\
          val cdata + val csize < 2 EXP 64 /\
          ALL (nonoverlapping (prefs,24))
           [word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size;
            contains,1] /\
          ALL (nonoverlapping (protocol,24))
           [word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size;
            contains,1] /\
          ALL (nonoverlapping (cdata,val csize))
           [word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size;
            contains,1] /\
          ALL (nonoverlapping (pdata,val psize))
           [word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size;
            contains,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_protocol_preferences_contain) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = prefs /\ read X1 s = protocol /\
               read X2 s = contains /\
               read (memory :> bytes64 prefs) s = cdata /\
               read (memory :> bytes32(word_add prefs (word 8))) s = csize /\
               read (memory :> bytelist(cdata,val csize)) s = cl /\
               read (memory :> bytes64 protocol) s = pdata /\
               read (memory :> bytes32(word_add protocol (word 8))) s =
               psize /\
               read (memory :> bytelist(pdata,val psize)) s = p /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if contains = word 0 \/ prefs = word 0 \/ protocol = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  (~(contains = word 0)
                   ==> read (memory :> bytes8 contains) s = word 0)
                else if s2n_ppc_contains_gcc13_O2 (LENGTH cl) cl p = NONE then
                  read X0 s = word 0xffffffff /\
                  (read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s = word S2N_ERR_SAFETY \/
                   read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s = word S2N_ERR_NULL) /\
                  read (memory :> bytes8 contains) s = word 0
                else
                  read W0 s = word 0 /\
                  !b r. s2n_ppc_contains_gcc13_O2 (LENGTH cl) cl p = SOME(b,r)
                        ==> read (memory :> bytes8 contains) s =
                            (if b then word 1 else word 0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 240),240)] ,,
           (if contains = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(contains,1);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_PROTOCOL_PREFERENCES_CONTAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_PROTOCOL_PREFERENCES_CONTAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
