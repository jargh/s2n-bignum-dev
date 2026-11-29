(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_send_cert_chain_spec.ml.                      *)
(*                                                                           *)
(* The callees are used through corollaries of their theorems in which the   *)
(* write cursor is w0 + LENGTH pre for the bytes pre written so far from w0  *)
(* (and the high water mark the larger of the old one and it), so that the   *)
(* postcondition of one call has the form of the precondition of the next    *)
(* call and of the induction hypothesis. The loop over the certificates      *)
(* after the first one is S2N_SCC_LOOP, from the head of the loop to the     *)
(* return, proved by induction on the rest of the chain; the facts about the *)
(* chain, the list S2N_EXTENSION_LIST_EMPTY and the table of extension ids   *)
(* are carried as predicates of the state, with lemmas that the frame        *)
(* preserves them. The main proof does the NULL tests, the reservation and   *)
(* the first certificate (in TLS 1.3 with the list of the leaf,              *)
(* S2N_EXTENSION_LIST_CERTIFICATE, for which the bytes of the connection are *)
(* joined again from the fields of the stuffer when the stuffer is           *)
(* handshake.io), then uses the loop lemma.                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_send_cert_chain_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* ------------------------------------------------------------------------- *)
(* Basic lemmas: parts of byte regions, the fields of a stuffer, the bytes   *)
(* of the connection with the fields of the stuffer handshake.io.            *)
(* ------------------------------------------------------------------------- *)

let S2N_SCC_EXEC = S2N_TLS_GCC13_O2_EXEC
  ["s2n_send_cert_chain"; "plt_tls_get_addr"];;

let S2N_SCC_NONOVERLAPPING_0 = prove
 (`!(a:int64) b m. nonoverlapping (a,0) (b,m) /\ nonoverlapping (b,m) (a,0)`,
  REWRITE_TAC[NONOVERLAPPING; CONJUNCT1 LT]);;

let S2N_SCC_READ_PART = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_extension_send_bytes_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_SCC_VAL_BYTES = prove
 (`(!(a:int64) s. val(read (memory :> bytes32 a) s) =
                  read (memory :> bytes(a,4)) s) /\
   (!(a:int64) s. val(read (memory :> bytes8 a) s) =
                  read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; BYTES8_WBYTES;
              VAL_READ_WBYTES; DIMINDEX_32; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SCC_FIELDS9 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,9)) s =
     val(read (memory :> bytes32 a) s) +
     2 EXP 32 * val(read (memory :> bytes32(word_add a (word 4))) s) +
     2 EXP 64 * val(read (memory :> bytes8(word_add a (word 8))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_SCC_VAL_BYTES] THEN
  REWRITE_TAC[ARITH_RULE `9 = 4 + 4 + 1`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let S2N_SCC_PUT_SAME = prove
 (`!x k l.
     s2n_extension_send_put_gcc13_O2 x k l
      (s2n_extension_send_bytes_gcc13_O2 x k l) = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_put_gcc13_O2;
              s2n_extension_send_bytes_gcc13_O2; MOD_MOD_REFL] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; GSYM DIV_DIV] THEN
  ABBREV_TAC `A = 2 EXP (8 * k)` THEN ABBREV_TAC `B = 2 EXP (8 * l)` THEN
  SUBGOAL_THEN `~(A = 0) /\ ~(B = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:num`; `A:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = x DIV A` THEN ABBREV_TAC `r = x MOD A` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `B:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q2 = q DIV B` THEN ABBREV_TAC `r2 = q MOD B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if concl th = `x = q * A + r` then SUBST1_TAC th
                          else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `q = q2 * B + r2` then SUBST1_TAC th
                          else NO_TAC) THEN
  CONV_TAC NUM_RING);;

let S2N_SCC_IO_SELF = prove
 (`!ins (conn:int64) (out:int64) cc wc hwm fl s.
     read (memory :> bytes(conn,4280)) s = cc /\
     (ins ==> out = word_add conn (word 1872)) /\
     read (memory :> bytes32(word_add out (word 28))) s = wc /\
     read (memory :> bytes32(word_add out (word 32))) s = hwm /\
     read (memory :> bytes8(word_add out (word 36))) s = fl
     ==> read (memory :> bytes(conn,4280)) s =
         s2n_extension_send_io_gcc13_O2 ins cc wc hwm fl`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ins:bool` THEN
  ASM_REWRITE_TAC[s2n_extension_send_io_gcc13_O2] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `out:int64`)) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `cc:num`; `1900`; `9`; `s:armstate`]
    S2N_SCC_READ_PART) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[S2N_SCC_FIELDS9] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[S2N_SCC_PUT_SAME]);;

let S2N_SCC_EXTENSIONS_NIL = prove
 (`tls_extensions [] = [word 0; word 0]`,
  REWRITE_TAC[tls_extensions; TLS_LIST_CLAUSES; tls_vector; tls_uint;
              LENGTH; APPEND_NIL] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The list S2N_EXTENSION_LIST_EMPTY (count 0): s2n_extension_list_send      *)
(* writes the empty block of extensions, 2 zero bytes, or reports            *)
(* S2N_ERR_STUFFER_IS_FULL.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_SCC_LIST_EMPTY_STMT =
 `!conn out ins snt bdata bsize rc wc hwm fl pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 416 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\ ~(out = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 416),416))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el] /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     (bdata = word 0 ==> val bsize = 0) /\
     (val bsize < val wc + 2 ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_list_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = word S2N_EXTENSION_LIST_EMPTY /\
               read X1 s = conn /\ read X2 s = out /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            S2N_EXTENSION_LIST_EMPTY +
                            s2n_extension_type_list__count))) s =
               word 0 /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val bsize < val wc + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word 2) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 2)) /\
                  read (memory :> bytes8(word_add out (word 36))) s = fl /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),2))
                       s = [word 0; word 0] /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s = snt))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 416),416);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SCC_PCADD_CONV tm =
  match tm with
    Comb(Comb(Const("+",_),Var("pc",_)),e) when not(is_numeral e) &&
       frees e = [] -> RAND_CONV NUM_REDUCE_CONV tm
  | _ -> failwith "S2N_SCC_PCADD_CONV";;

let S2N_SCC_NUMLE_CONV tm =
  match tm with
    Comb(Comb(Const("<=",_),a),b) when is_numeral a && is_numeral b ->
      NUM_LE_CONV tm
  | Comb(Comb(Const("<",_),a),b) when is_numeral a && is_numeral b ->
      NUM_LT_CONV tm
  | _ -> failwith "S2N_SCC_NUMLE_CONV";;

(* The theorem of s2n_extension_list_send for the list k (a numeral below    *)
(* 10), with val(word k) and the addresses of the entry reduced              *)

let S2N_SCC_LIST_SEND k =
  let kt = mk_small_numeral k in
  let th = SPEC (mk_comb(`word:num->int32`,kt))
             S2N_EXTENSION_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vth = WORD_REDUCE_CONV (mk_comb(`val:int32->num`,
                                      mk_comb(`word:num->int32`,kt))) in
  CONV_RULE(REWRITE_CONV[vth] THENC
            DEPTH_CONV(S2N_SCC_PCADD_CONV ORELSEC S2N_SCC_NUMLE_CONV) THENC
            REWRITE_CONV[]) th;;

let S2N_SCC_EXTENSIONS_NIL2 = prove
 (`LENGTH(tls_extensions []) = 2`,
  REWRITE_TAC[S2N_SCC_EXTENSIONS_NIL; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_SCC_LIST_EMPTY = prove
 (S2N_SCC_LIST_EMPTY_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  CONV_TAC(DEPTH_CONV S2N_SCC_PCADD_CONV) THEN
  GHOST_INTRO_TAC `cc0:num` `read (memory :> bytes(conn,4280))` THEN
  GHOST_INTRO_TAC `av0:byte`
   `read (memory :> bytes8(word_add conn (word 163)))` THEN
  GHOST_INTRO_TAC `rcv0:num`
   `read (memory :> bytes(word_add conn (word 83),3))` THEN
  GHOST_INTRO_TAC `arr0:int64` `read (memory :> bytes64(word(pc + 1049032)))`
  THEN
  MP_TAC(SPECL
   [`conn:int64`; `out:int64`; `ins:bool`; `0`;
    `arr0:int64`; `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
    `b:num->bool`; `d:num->byte list`; `err:num->num`; `cc0:num`;
    `av0:byte`; `rcv0:num`; `snt:num`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `ea:int64`;
    `el:num`; `ev:num`]
   (S2N_SCC_LIST_SEND 9)) THEN
  REWRITE_TAC[CONJUNCT1 LT; s2n_els_error_gcc13_O2; s2n_els_exts_gcc13_O2;
              s2n_els_snt_gcc13_O2; s2n_els_room_gcc13_O2] THEN
  REWRITE_TAC[S2N_SCC_EXTENSIONS_NIL2] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; ALL; S2N_SCC_NONOVERLAPPING_0;
              TLS_LIST_CLAUSES; LENGTH; S2N_SCC_EXTENSIONS_NIL;
              ARITH_RULE `~(2 EXP 16 <= 0)`] THEN
  CONV_TAC(DEPTH_CONV S2N_SCC_NUMLE_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`ins:bool`; `conn:int64`; `out:int64`; `cc0:num`;
                `wc:int32`; `hwm:int32`; `fl:byte`; `s0:armstate`]
    S2N_SCC_IO_SELF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) &&
     lhand(concl th) = `read (memory :> bytes(conn,4280)) s0`
     then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
        (concl th))) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_SCC_EXEC "s1" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Bytes written after a prefix, and tactics for the frames and the final    *)
(* states of the corollaries of the callees.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SCC_APPEND = prove
 (`!m (a:int64) n s.
     read (memory :> bytelist(a,m + n)) s =
     APPEND (read (memory :> bytelist(a,m)) s)
            (read (memory :> bytelist(word_add a (word m),n)) s)`,
  INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; READ_COMPONENT_COMPOSE; bytelist_clauses;
              APPEND; WORD_ADD_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[CONS_11; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD1; ADD_SYM]);;

let S2N_SCC_PREFIX = prove
 (`!(bdata:int64) w0 pre l s.
     read (memory :> bytelist(word_add bdata (word w0),LENGTH pre)) s =
     pre /\
     read (memory :> bytelist(word_add bdata (word(w0 + LENGTH pre)),
                              LENGTH l)) s = l
     ==> read (memory :> bytelist(word_add bdata (word w0),
                                  LENGTH pre + LENGTH l)) s =
         APPEND pre l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_SCC_APPEND] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_SCC_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_SCC_FRAME_TAC =
  S2N_SCC_ABBREV_VALS_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

let S2N_SCC_FINAL_TAC = ENSURES_FINAL_STATE_TAC THEN S2N_SCC_FRAME_TAC;;

let S2N_SCC_ENSURES_TAC ttac =
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
           (concl th) then ttac th else NO_TAC);;

let S2N_SCC_CALL0_TAC =
  DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_SCC_ENSURES_TAC MP_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_SCC_EXEC "s1";;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_write_bytes of the bytes l at data, likewise                  *)
(* ------------------------------------------------------------------------- *)

let S2N_SCC_VAL_LENGTH32 = prove
 (`!l:byte list. LENGTH l < 2 EXP 32 ==> val(word(LENGTH l):int32) = LENGTH l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN
  ASM_REWRITE_TAC[DIMINDEX_32]);;

let S2N_SCC_BYTES_BYTELIST = prove
 (`!(a:int64) (l:byte list) s.
     read (memory :> bytes(a,LENGTH l)) s = num_of_bytelist l
     ==> read (memory :> bytelist(a,LENGTH l)) s = l`,
  SIMP_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SCC_LENGTH2 = prove
 (`LENGTH [word 0:byte; word 0] = 2`,
  REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The frame of the loop and of the main path, the constant data of the      *)
(* loop as a predicate of the state, and its preservation.                   *)
(* ------------------------------------------------------------------------- *)

let s2n_scc_frame_gcc13_O2 = new_definition
 `s2n_scc_frame_gcc13_O2 (stackpointer:int64) (bdata:int64) (bsize:int32)
                         (wc:int32) (out:int64) (conn:int64) (tlsb:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X22; X23; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 496),496);
              memory :> bytes(word_add bdata (word(val wc)),
                              val bsize - val wc);
              memory :> bytes(word_add out (word 28),9);
              memory :> bytes(word_add conn (word 80),3);
              memory :> bytes(tlsb,libs2n_tls_size)]`;;

let s2n_scc_ct_gcc13_O2 = new_definition
 `s2n_scc_ct_gcc13_O2 (pc:num) (cdata:int64->int64) (link:int64)
                      (l:(int64#byte list)list) (s:armstate) <=>
    s2n_scc_chain_gcc13_O2 cdata link l s /\
    read (memory :> bytes8
           (word(pc + data_extension_lists +
                 s2n_extension_type_list_size * S2N_EXTENSION_LIST_EMPTY +
                 s2n_extension_type_list__count))) s = word 0 /\
    (!i. i < 60
         ==> read (memory :> bytes8
                    (word(pc + data_s2n_extension_ianas_to_ids + i))) s =
             word(s2n_extension_id_gcc13_O2(word i)))`;;

let S2N_SCC_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_SCC_FRAME_EXPAND_TAC =
  REWRITE_TAC[s2n_scc_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM);;

let S2N_SCC_CHAIN_PRESERVED = prove
 (`!stackpointer bdata bsize wc out conn tlsb cdata l link.
     val wc <= val bsize /\
     ALL (nonoverlapping (link,8))
      [word_sub stackpointer (word 496),496; bdata,val bsize; out,40;
       conn,4280; tlsb,36] /\
     ALL (\(p,c). ALL (nonoverlapping (p,112))
                   [word_sub stackpointer (word 496),496; bdata,val bsize;
                    out,40; conn,4280; tlsb,36] /\
                  ALL (nonoverlapping (cdata p,LENGTH c))
                   [word_sub stackpointer (word 496),496; bdata,val bsize;
                    out,40; conn,4280; tlsb,36]) l
     ==> !s s'. s2n_scc_chain_gcc13_O2 cdata link l s /\
                s2n_scc_frame_gcc13_O2 stackpointer bdata bsize wc out conn
                 tlsb s s'
                ==> s2n_scc_chain_gcc13_O2 cdata link l s'`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`link:int64`,`link:int64`) THEN
  SPEC_TAC(`l:(int64#byte list)list`,`l:(int64#byte list)list`) THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ALL; s2n_scc_chain_gcc13_O2] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
    S2N_SCC_FRAME_EXPAND_TAC THEN
    S2N_SCC_READ_FRAME_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`; `link:int64`] THEN
  REWRITE_TAC[ALL; s2n_scc_chain_gcc13_O2] THEN STRIP_TAC THEN
  ABBREV_TAC `dp = (cdata:int64->int64) p` THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `word_add p (word 104):int64` o
    check (is_forall o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "s2n_scc_frame_gcc13_O2")) (concl th))) THEN
  S2N_SCC_FRAME_EXPAND_TAC THEN
  REPEAT CONJ_TAC THEN S2N_SCC_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_SCC_TABLES_PRESERVED = prove
 (`!pc stackpointer bdata bsize wc out conn tlsb.
     val wc <= val bsize /\
     ALL (nonoverlapping (word(pc + libs2n_data),libs2n_data_size))
      [word_sub stackpointer (word 496),496; bdata,val bsize; out,40;
       conn,4280; tlsb,36]
     ==> !s s'. s2n_scc_frame_gcc13_O2 stackpointer bdata bsize wc out conn
                 tlsb s s'
                ==> read (memory :> bytes8
                       (word(pc + data_extension_lists +
                             s2n_extension_type_list_size *
                             S2N_EXTENSION_LIST_EMPTY +
                             s2n_extension_type_list__count))) s' =
                    read (memory :> bytes8
                       (word(pc + data_extension_lists +
                             s2n_extension_type_list_size *
                             S2N_EXTENSION_LIST_EMPTY +
                             s2n_extension_type_list__count))) s /\
                    (!i. i < 60
                         ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s' =
                             read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV S2N_SCC_PCADD_CONV) THEN
  S2N_SCC_FRAME_EXPAND_TAC THEN CONJ_TAC THENL
   [S2N_SCC_READ_FRAME_TAC THEN REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN S2N_SCC_READ_FRAME_TAC THEN
    REWRITE_TAC[]]);;

let S2N_SCC_CT_PRESERVED = prove
 (`!pc stackpointer bdata bsize wc out conn tlsb cdata l link.
     val wc <= val bsize /\
     ALL (nonoverlapping (word(pc + libs2n_data),libs2n_data_size))
      [word_sub stackpointer (word 496),496; bdata,val bsize; out,40;
       conn,4280; tlsb,36] /\
     ALL (nonoverlapping (link,8))
      [word_sub stackpointer (word 496),496; bdata,val bsize; out,40;
       conn,4280; tlsb,36] /\
     ALL (\(p,c). ALL (nonoverlapping (p,112))
                   [word_sub stackpointer (word 496),496; bdata,val bsize;
                    out,40; conn,4280; tlsb,36] /\
                  ALL (nonoverlapping (cdata p,LENGTH c))
                   [word_sub stackpointer (word 496),496; bdata,val bsize;
                    out,40; conn,4280; tlsb,36]) l
     ==> !s s'. s2n_scc_ct_gcc13_O2 pc cdata link l s /\
                s2n_scc_frame_gcc13_O2 stackpointer bdata bsize wc out conn
                 tlsb s s'
                ==> s2n_scc_ct_gcc13_O2 pc cdata link l s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_scc_ct_gcc13_O2] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`stackpointer:int64`; `bdata:int64`; `bsize:int32`;
    `wc:int32`; `out:int64`; `conn:int64`; `tlsb:int64`;
    `cdata:int64->int64`; `l:(int64#byte list)list`; `link:int64`]
    S2N_SCC_CHAIN_PRESERVED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`pc:num`; `stackpointer:int64`; `bdata:int64`;
    `bsize:int32`; `wc:int32`; `out:int64`; `conn:int64`; `tlsb:int64`]
    S2N_SCC_TABLES_PRESERVED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_write_vector_size for a reservation of 3 bytes                *)
(* ------------------------------------------------------------------------- *)

let S2N_SCC_VECTOR_SIZE =
  let th = SPECL [`reservation:int64`; `st:int64`; `rwc:int32`; `word 3:byte`]
             S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let nth = prove(`val(word 3:byte) = 3 /\ ~(word 3:byte = word 0) /\
                   (4 < 3 <=> F) /\ 2 EXP (8 * 3) = 2 EXP 24`,
                  CONV_TAC(DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV)) in
  GENL [`reservation:int64`; `st:int64`; `rwc:int32`] (REWRITE_RULE[nth] th);;

(* ------------------------------------------------------------------------- *)
(* The bytes of an entry after the leaf (its length, its bytes and, in TLS   *)
(* 1.3, its empty block of extensions), and the list from them.              *)
(* ------------------------------------------------------------------------- *)

let s2n_scc_ebytes_gcc13_O2 = new_definition
 `s2n_scc_ebytes_gcc13_O2 (tls13:bool) (c:byte list) =
    APPEND (tls_uint 3 (LENGTH c))
           (APPEND c (if tls13 then [word 0; word 0] else []))`;;

let S2N_SCC_LIST_CONS = prove
 (`!tls13 (p:int64) c l.
     s2n_scc_list_gcc13_O2 tls13 [] (CONS (p,c) l) =
     APPEND (s2n_scc_ebytes_gcc13_O2 tls13 c)
            (s2n_scc_list_gcc13_O2 tls13 [] l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_scc_list_gcc13_O2; s2n_scc_entries_gcc13_O2;
              s2n_scc_ebytes_gcc13_O2; MAP; TLS_LIST_CLAUSES] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[tls_certificate_entry; tls_vector; S2N_SCC_EXTENSIONS_NIL;
              APPEND_ASSOC; APPEND_NIL]);;

(* ------------------------------------------------------------------------- *)
(* The loop, from 0x2b654 (the load of the pointer to the next certificate,  *)
(* after the certificate at q has been written) to the return, for the rest  *)
(* l of the chain: the bytes pre written after the 3 bytes reserved at the   *)
(* write cursor wc, the stuffer and the connection as there.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SCC_LOOP_STMT =
 `!conn out ins av snt bdata bsize rc wc hwm fl cdata pc stackpointer
   tga mmf msf tlsb ea el ev ra x19 x20 x21 x22 x23 x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 496 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val(hwm:int32) /\ val hwm <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\
     (if ins then out = word_add conn (word 1872)
      else nonoverlapping (out,40) (conn,4280)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 496),496))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (conn,4280))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 496),496; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 496),496; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 496),496; tlsb,libs2n_tls_size;
          ea,el; conn,4280]
     ==> !l q pre.
           (val wc + 3) + LENGTH pre <= val bsize /\
           (val bsize < (val wc + 3) + LENGTH pre +
                        s2n_scc_room_gcc13_O2 (33 < val av) l
            ==> ~bit 1 fl) /\
           ALL (nonoverlapping (word_add q (word 104),8))
            [word_sub stackpointer (word 496),496; bdata,val bsize; out,40;
             conn,4280; tlsb,36] /\
           ALL (\(p,c). LENGTH c < 2 EXP 32 /\
                        (cdata p = word 0 ==> c = []) /\
                        ALL (nonoverlapping (p,112))
                         [word_sub stackpointer (word 496),496;
                          bdata,val bsize; out,40; conn,4280; tlsb,36] /\
                        ALL (nonoverlapping (cdata p,LENGTH c))
                         [word_sub stackpointer (word 496),496;
                          bdata,val bsize; out,40; conn,4280; tlsb,36]) l
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s = word(pc + 0x2b654) /\
                     read SP s = word_sub stackpointer (word 80) /\
                     read X19 s = q /\ read X20 s = out /\ read X21 s = conn /\
                     (33 < val av ==> read X22 s = word 0) /\
                     read X23 s =
                     word_add (word_sub stackpointer (word 80)) (word 64) /\
                     read (memory :> bytes64(word_sub stackpointer (word 80)))
                          s = x29 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 8))) s = ra /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 16))) s =
                     x19 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 24))) s =
                     x20 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 32))) s =
                     x21 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 40))) s =
                     x22 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 48))) s =
                     x23 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 64))) s =
                     out /\
                     read (memory :> bytes32(word_add
                       (word_sub stackpointer (word 80)) (word 72))) s =
                     wc /\
                     read (memory :> bytes8(word_add
                       (word_sub stackpointer (word 80)) (word 76))) s =
                     word 3 /\
                     s2n_scc_ct_gcc13_O2 pc cdata (word_add q (word 104)) l
                      s /\
                     read (memory :> bytes8(word_add conn (word 163))) s =
                     av /\
                     read (memory :> bytes(word_add conn (word 80),3)) s =
                     snt /\
                     read (memory :> bytes64 out) s = bdata /\
                     read (memory :> bytes32(word_add out (word 8))) s =
                     bsize /\
                     read (memory :> bytes32(word_add out (word 24))) s =
                     rc /\
                     read (memory :> bytes32(word_add out (word 28))) s =
                     word((val wc + 3) + LENGTH pre) /\
                     read (memory :> bytes32(word_add out (word 32))) s =
                     word(MAX (val hwm) ((val wc + 3) + LENGTH pre)) /\
                     read (memory :> bytes8(word_add out (word 36))) s = fl /\
                     read (memory :> bytelist
                       (word_add bdata (word(val wc + 3)),LENGTH pre)) s =
                     pre /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes64(word(pc + got_memmove))) s =
                     mmf /\
                     read (memory :> bytes64(word(pc + got_memset))) s =
                     msf /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. read PC s = ra /\ read SP s = stackpointer /\
                     read X19 s = x19 /\ read X20 s = x20 /\
                     read X21 s = x21 /\ read X22 s = x22 /\
                     read X23 s = x23 /\ read X29 s = x29 /\
                     read X30 s = ra /\
                     (if ~(s2n_scc_rest_error_gcc13_O2 (33 < val av)
                            (val bsize) ((val wc + 3) + LENGTH pre) l = NONE)
                      then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word(s2n_els_code_gcc13_O2
                              (s2n_scc_rest_error_gcc13_O2 (33 < val av)
                                (val bsize) ((val wc + 3) + LENGTH pre) l))
                      else if 2 EXP 24 <=
                              LENGTH(APPEND pre
                                (s2n_scc_list_gcc13_O2 (33 < val av) [] l))
                      then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_SIZE_MISMATCH
                      else
                        read X0 s = word 0 /\
                        read (memory :> bytes32(word_add out (word 28))) s =
                        word((val wc + 3) +
                             LENGTH(APPEND pre
                               (s2n_scc_list_gcc13_O2 (33 < val av) [] l))) /\
                        read (memory :> bytes32(word_add out (word 32))) s =
                        word(MAX (val hwm)
                          ((val wc + 3) +
                           LENGTH(APPEND pre
                             (s2n_scc_list_gcc13_O2 (33 < val av) [] l)))) /\
                        read (memory :> bytes8(word_add out (word 36))) s =
                        fl /\
                        read (memory :> bytelist(word_add bdata (word(val wc)),
                          3 + LENGTH(APPEND pre
                                (s2n_scc_list_gcc13_O2 (33 < val av) [] l))))
                             s =
                        tls_vector 3
                         (APPEND pre
                           (s2n_scc_list_gcc13_O2 (33 < val av) [] l)) /\
                        read (memory :> bytes(word_add conn (word 80),3)) s =
                        snt))
                (s2n_scc_frame_gcc13_O2 stackpointer bdata bsize wc out conn
                  tlsb)`;;

(* ------------------------------------------------------------------------- *)
(* The calls in the loop, with the cursors given by the bytes pre written    *)
(* from w0: the write cursor w0 + LENGTH pre and the high water mark the     *)
(* larger of h and it, so that a call leaves them in the form that the next  *)
(* call takes.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_SCC_CURSOR_LEMMA = prove
 (`!w0 (pre:byte list) h (bsize:int32).
     w0 + LENGTH pre <= val bsize /\ h <= val bsize
     ==> val(word(w0 + LENGTH pre):int32) = w0 + LENGTH pre /\
         val(word(MAX h (w0 + LENGTH pre)):int32) = MAX h (w0 + LENGTH pre)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN
  REWRITE_TAC[DIMINDEX_32; MAX] THEN ASM_ARITH_TAC);;

let S2N_SCC_NEXT_CURSOR = prove
 (`!w0 (pre:byte list) (l:byte list) h.
     word_add (word(w0 + LENGTH pre)) (word(LENGTH l)):int32 =
     word(w0 + LENGTH(APPEND pre l)) /\
     word(MAX (MAX h (w0 + LENGTH pre)) (w0 + LENGTH pre + LENGTH l)):int32 =
     word(MAX h (w0 + LENGTH(APPEND pre l)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH_APPEND; GSYM WORD_ADD] THEN
  CONJ_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MAX] THEN ARITH_TAC);;

let S2N_SCC_VAL3 = prove(`val(word 3:byte) = 3`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_SCC_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_SCC_EXEC, th);;

let S2N_SCC_RUN_TAC = S2N_RUN_TAC (S2N_SCC_EXEC, []);;

let S2N_SCC_SLOT_NONZERO = prove
 (`!sp:int64. 496 <= val sp
     ==> ~(word_add (word_sub sp (word 80)) (word 64) = word 0) /\
         416 <= val(word_sub sp (word 80))`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_sub sp (word 80)) (word 64):int64 = word_sub sp (word 16)`]
  THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[ARITH_RULE `496 <= n ==> 16 <= n /\ 80 <= n`] THEN
  ASM_ARITH_TAC);;

let S2N_SCC_ALIGNED80 = prove
 (`!sp:int64. aligned 16 sp ==> aligned 16 (word_sub sp (word 80))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALIGNED_WORD_SUB THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

(* The values of the cursors at the head of the loop                         *)

let S2N_SCC_CURSOR_TAC =
  MP_TAC(SPECL [`val(wc:int32) + 3`; `pre:byte list`; `val(hwm:int32)`;
                `bsize:int32`] S2N_SCC_CURSOR_LEMMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC];;

(* The end of the loop: s2n_stuffer_write_vector_size and the return         *)

let S2N_SCC_EXIT_TAC =
  let vs = S2N_SCC_SIM S2N_SCC_VECTOR_SIZE
     [`word_add (word_sub stackpointer (word 80)) (word 64):int64`;
      `out:int64`; `wc:int32`; `bdata:int64`; `bsize:int32`; `rc:int32`;
      `word((val(wc:int32) + 3) + LENGTH(pre:byte list)):int32`;
      `word(MAX (val(hwm:int32))
                ((val(wc:int32) + 3) + LENGTH(pre:byte list))):int32`;
      `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  SUBGOAL_THEN
   `val(word((val(wc:int32) + 3) + LENGTH(pre:byte list)):int32) - val wc -
    3 = LENGTH pre /\
    ~(val(word((val(wc:int32) + 3) + LENGTH(pre:byte list)):int32) <
      val wc + 3) /\
    ~(val wc < val(rc:int32)) /\
    val(word((val(wc:int32) + 3) + LENGTH(pre:byte list)):int32) <=
    val(word(MAX (val(hwm:int32))
              ((val(wc:int32) + 3) + LENGTH(pre:byte list))):int32) /\
    val(word(MAX (val(hwm:int32))
              ((val(wc:int32) + 3) + LENGTH(pre:byte list))):int32) <=
    val(bsize:int32)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MAX] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `2 EXP 24 <= LENGTH(pre:byte list)` THEN
  ASM_REWRITE_TAC[] THEN vs 5 THEN S2N_SCC_RUN_TAC THENL
   [S2N_SCC_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    MP_TAC(SPECL [`bdata:int64`; `wc:int32`; `word 3:byte`;
      `word((val(wc:int32) + 3) + LENGTH(pre:byte list)):int32`;
      `pre:byte list`; `s11:armstate`]
      S2N_STUFFER_WRITE_VECTOR_SIZE_TLS_VECTOR) THEN
    ASM_REWRITE_TAC[S2N_SCC_VAL3; GSYM ADD_ASSOC;
                    ARITH_RULE `(w + 3 + l) - w = 3 + l`;
                    ARITH_RULE `(3 + l) - 3 = l`] THEN
    DISCH_TAC THEN S2N_SCC_FINAL_TAC THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC WORD_RULE)];;

let S2N_SCC_LOOP_BASE_TAC =
  MAP_EVERY X_GEN_TAC [`q:int64`; `pre:byte list`] THEN
  REWRITE_TAC[ALL; s2n_scc_room_gcc13_O2; ADD_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_scc_rest_error_gcc13_O2; s2n_scc_list_gcc13_O2;
              s2n_scc_entries_gcc13_O2; MAP; TLS_LIST_CLAUSES; COND_ID;
              LENGTH; ADD_CLAUSES; APPEND_NIL] THEN
  S2N_SCC_CURSOR_TAC THEN
  REWRITE_TAC[s2n_scc_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_scc_ct_gcc13_O2; s2n_scc_chain_gcc13_O2])
  THEN ARM_STEPS_TAC S2N_SCC_EXEC (1--4) THEN S2N_SCC_EXIT_TAC;;

let S2N_SCC_U24_CALL_STMT =
 `!out l bdata bsize fl h w0 pre w1 pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(out = word 0) /\ ~(bdata = word 0) /\ LENGTH(l:byte list) < 2 EXP 32 /\
     w0 + LENGTH pre <= val bsize /\ h <= val bsize /\
     (val bsize < w0 + LENGTH pre + 3 ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\ w1 <= w0 /\
     ALL (nonoverlapping (word_sub stackpointer (word 176),176))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
          ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_write_uint24) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = out /\ read W1 s = word(LENGTH l) /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 28))) s =
               word(w0 + LENGTH pre) /\
               read (memory :> bytes32(word_add out (word 32))) s =
               word(MAX h (w0 + LENGTH pre)) /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word w0),
                                        LENGTH pre)) s = pre /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if 2 EXP 24 <= LENGTH l then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INTEGER_OVERFLOW
                else if val bsize < w0 + LENGTH pre + 3 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word(w0 + LENGTH(APPEND pre (tls_uint 3 (LENGTH l)))) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX h (w0 + LENGTH(APPEND pre
                                           (tls_uint 3 (LENGTH l))))) /\
                  read (memory :> bytelist(word_add bdata (word w0),
                    LENGTH(APPEND pre (tls_uint 3 (LENGTH l))))) s =
                  APPEND pre (tls_uint 3 (LENGTH l))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176);
                      memory :> bytes(word_add bdata (word w1),val bsize - w1);
                      memory :> bytes(word_add out (word 28),8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SCC_U24_CALL = prove
 (S2N_SCC_U24_CALL_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`w0:num`; `pre:byte list`; `h:num`; `bsize:int32`]
    S2N_SCC_CURSOR_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SCC_VAL_LENGTH32) THEN
  MP_TAC(SPECL [`out:int64`; `word(LENGTH(l:byte list)):int32`;
    `bdata:int64`; `bsize:int32`; `word(w0 + LENGTH(pre:byte list)):int32`;
    `word(MAX h (w0 + LENGTH(pre:byte list))):int32`; `fl:byte`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
    S2N_STUFFER_WRITE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT STRIP_TAC THEN TRY NONOVERLAPPING_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `2 EXP 24 <= LENGTH(l:byte list)` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SCC_CALL0_TAC THEN S2N_SCC_FINAL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(bsize:int32) < w0 + LENGTH(pre:byte list) + 3` THEN
  ASM_REWRITE_TAC[] THENL
   [S2N_SCC_CALL0_TAC THEN S2N_SCC_FINAL_TAC; ALL_TAC] THEN
  S2N_SCC_CALL0_TAC THEN
  MP_TAC(SPECL [`bdata:int64`; `w0:num`; `pre:byte list`;
                `tls_uint 3 (LENGTH(l:byte list))`; `s1:armstate`]
    S2N_SCC_PREFIX) THEN
  ASM_REWRITE_TAC[GSYM LENGTH_APPEND; LENGTH_TLS_UINT] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`w0:num`; `pre:byte list`;
                `tls_uint 3 (LENGTH(l:byte list))`; `h:num`]
    S2N_SCC_NEXT_CURSOR) THEN
  REWRITE_TAC[LENGTH_TLS_UINT] THEN STRIP_TAC THEN
  S2N_SCC_FINAL_TAC);;

let S2N_SCC_BYTES_CALL_STMT =
 `!out data l bdata bsize fl h w0 pre w1 pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(out = word 0) /\ ~(bdata = word 0) /\
     LENGTH l < 2 EXP 32 /\ (data = word 0 ==> l = []) /\
     w0 + LENGTH pre <= val bsize /\ h <= val bsize /\
     (val bsize < w0 + LENGTH pre + LENGTH l ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\ w1 <= w0 /\
     ALL (nonoverlapping (word_sub stackpointer (word 128),128))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize; data,LENGTH l] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (data,LENGTH l))
         [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_write_bytes) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = out /\ read X1 s = data /\
               read W2 s = word(LENGTH l) /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 28))) s =
               word(w0 + LENGTH pre) /\
               read (memory :> bytes32(word_add out (word 32))) s =
               word(MAX h (w0 + LENGTH pre)) /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytelist(data,LENGTH l)) s = l /\
               read (memory :> bytelist(word_add bdata (word w0),
                                        LENGTH pre)) s = pre /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val bsize < w0 + LENGTH pre + LENGTH l then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word(w0 + LENGTH(APPEND pre l)) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX h (w0 + LENGTH(APPEND pre l))) /\
                  read (memory :> bytelist(word_add bdata (word w0),
                                           LENGTH(APPEND pre l))) s =
                  APPEND pre l))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 128),128);
                      memory :> bytes(word_add bdata (word w1),val bsize - w1);
                      memory :> bytes(word_add out (word 28),8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SCC_BYTES_CALL = prove
 (S2N_SCC_BYTES_CALL_STMT,
  let data_tac =
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) =
       `read (memory :> bytelist(data,LENGTH(l:byte list))) s0` then
       ASSUME_TAC(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th)
       else NO_TAC) in
  let call_tac =
    DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN data_tac THEN
    S2N_SCC_ENSURES_TAC MP_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ARM_BIGSTEP_TAC S2N_SCC_EXEC "s1" in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`w0:num`; `pre:byte list`; `h:num`; `bsize:int32`]
    S2N_SCC_CURSOR_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SCC_VAL_LENGTH32) THEN
  MP_TAC(SPECL [`w0:num`; `pre:byte list`; `l:byte list`; `h:num`]
    S2N_SCC_NEXT_CURSOR) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`out:int64`; `data:int64`; `word(LENGTH(l:byte list)):int32`;
    `bdata:int64`; `bsize:int32`; `word(w0 + LENGTH(pre:byte list)):int32`;
    `word(MAX h (w0 + LENGTH(pre:byte list))):int32`; `fl:byte`;
    `num_of_bytelist(l:byte list)`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
    S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN
  ASM_CASES_TAC `l:byte list = []` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN
    REWRITE_TAC[LENGTH; ADD_CLAUSES; APPEND_NIL; WORD_ADD_0; VAL_WORD_0;
                READ_MEMORY_BYTES_TRIVIAL; num_of_bytelist] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(val(bsize:int32) < w0 + LENGTH(pre:byte list))`
    ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    S2N_SCC_CALL0_TAC THEN S2N_SCC_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(data:int64 = word 0) /\ ~(word(LENGTH(l:byte list)):int32 =
                word 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[LENGTH_EQ_NIL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(bsize:int32) < w0 + LENGTH(pre:byte list) +
                                    LENGTH(l:byte list)` THEN
  ASM_REWRITE_TAC[] THENL
   [call_tac THEN S2N_SCC_FINAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(bdata:int64 = word 0 /\
                  word(w0 + LENGTH(pre:byte list)):int32 = word 0)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  call_tac THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) =
     `read (memory :> bytes(word_add bdata
              (word(w0 + LENGTH(pre:byte list))),
                            LENGTH(l:byte list))) s1` then
     ASSUME_TAC(MATCH_MP S2N_SCC_BYTES_BYTELIST th)
     else NO_TAC) THEN
  MP_TAC(SPECL [`bdata:int64`; `w0:num`; `pre:byte list`;
                `l:byte list`; `s1:armstate`] S2N_SCC_PREFIX) THEN
  ASM_REWRITE_TAC[GSYM LENGTH_APPEND] THEN DISCH_TAC THEN
  S2N_SCC_FINAL_TAC);;

let S2N_SCC_EMPTY_CALL_STMT =
 `!conn out ins snt bdata bsize rc fl h w0 pre w1 pc returnaddress
   stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 416 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 416),416))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el] /\
     val rc <= w0 + LENGTH pre /\ w0 + LENGTH pre <= val bsize /\
     h <= val bsize /\
     (val bsize < w0 + LENGTH pre + 2 ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\ w1 <= w0 /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_list_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = word S2N_EXTENSION_LIST_EMPTY /\
               read X1 s = conn /\ read X2 s = out /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            S2N_EXTENSION_LIST_EMPTY +
                            s2n_extension_type_list__count))) s =
               word 0 /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s =
               word(w0 + LENGTH pre) /\
               read (memory :> bytes32(word_add out (word 32))) s =
               word(MAX h (w0 + LENGTH pre)) /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word w0),
                                        LENGTH pre)) s = pre /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val bsize < w0 + LENGTH pre + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word(w0 + LENGTH(APPEND pre [word 0; word 0])) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX h (w0 + LENGTH(APPEND pre [word 0; word 0]))) /\
                  read (memory :> bytes8(word_add out (word 36))) s = fl /\
                  read (memory :> bytelist(word_add bdata (word w0),
                         LENGTH(APPEND pre [word 0; word 0]))) s =
                  APPEND pre [word 0; word 0] /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s = snt))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 416),416);
                      memory :> bytes(word_add bdata (word w1),val bsize - w1);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SCC_EMPTY_CALL = prove
 (S2N_SCC_EMPTY_CALL_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`w0:num`; `pre:byte list`; `h:num`; `bsize:int32`]
    S2N_SCC_CURSOR_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`w0:num`; `pre:byte list`; `[word 0; word 0]:byte list`;
                `h:num`] S2N_SCC_NEXT_CURSOR) THEN
  REWRITE_TAC[S2N_SCC_LENGTH2] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `out:int64`; `ins:bool`; `snt:num`;
    `bdata:int64`; `bsize:int32`; `rc:int32`;
    `word(w0 + LENGTH(pre:byte list)):int32`;
    `word(MAX h (w0 + LENGTH(pre:byte list))):int32`;
    `fl:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] S2N_SCC_LIST_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN
    ASM_REWRITE_TAC[MAX] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(bsize:int32) < w0 + LENGTH(pre:byte list) + 2` THEN
  ASM_REWRITE_TAC[] THENL
   [S2N_SCC_CALL0_TAC THEN S2N_SCC_FINAL_TAC; ALL_TAC] THEN
  S2N_SCC_CALL0_TAC THEN
  MP_TAC(SPECL [`bdata:int64`; `w0:num`; `pre:byte list`;
                `[word 0; word 0]:byte list`; `s1:armstate`]
    S2N_SCC_PREFIX) THEN
  ASM_REWRITE_TAC[S2N_SCC_LENGTH2; GSYM LENGTH_APPEND] THEN
  DISCH_TAC THEN S2N_SCC_FINAL_TAC);;

(* The byte av zero-extended to 64 bits and truncated to 32, and the         *)
(* condition HI after CMP w0, #33 for the zero-extended byte                 *)

let S2N_SCC_ZX8 = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 2 EXP 64 = val x /\
                val(x:byte) MOD 2 EXP 32 = val x`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_SCC_HI33 = prove
 (`!av:byte.
     (&(val(word_zx av:int32)) - &33:int =
      &(val(word_sub (word_zx av:int32) (word 33))) /\
      ~(val(word_sub (word_zx av:int32) (word 33)) = 0)) <=>
     33 < val av`,
  GEN_TAC THEN
  MP_TAC(GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MP_TAC(ISPEC `av:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN SUBGOAL_THEN `val(av:byte) MOD 2 EXP 32 = val av`
  SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]);;

let S2N_SCC_VERSION_TAC =
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SCC_ZX8; S2N_SCC_HI33; GSYM NOT_LE];;

(* The bytes of the rest of the list from those of the entry of the          *)
(* certificate c and the rest t, and the error of the rest                   *)

let S2N_SCC_APPEND_STEP = prove
 (`!tls13 pre (p:int64) c t.
     APPEND pre (s2n_scc_list_gcc13_O2 tls13 [] (CONS (p,c) t)) =
     APPEND (APPEND (APPEND (APPEND pre (tls_uint 3 (LENGTH c))) c)
                    (if tls13 then [word 0; word 0] else []))
            (s2n_scc_list_gcc13_O2 tls13 [] t)`,
  REWRITE_TAC[S2N_SCC_LIST_CONS; s2n_scc_ebytes_gcc13_O2; APPEND_ASSOC]);;

let S2N_SCC_ERR_FINAL_TAC =
  REWRITE_TAC[option_DISTINCT; s2n_els_code_gcc13_O2] THEN
  S2N_SCC_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_SCC_U24_TAC =
  S2N_SCC_SIM S2N_SCC_U24_CALL
   [`out:int64`; `c:byte list`; `bdata:int64`; `bsize:int32`; `fl:byte`;
    `val(hwm:int32)`; `val(wc:int32) + 3`; `pre:byte list`; `val(wc:int32)`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 6;;

let S2N_SCC_BYTES_TAC =
  S2N_SCC_SIM S2N_SCC_BYTES_CALL
   [`out:int64`; `dp:int64`; `c:byte list`; `bdata:int64`; `bsize:int32`;
    `fl:byte`; `val(hwm:int32)`; `val(wc:int32) + 3`;
    `APPEND pre (tls_uint 3 (LENGTH(c:byte list)))`; `val(wc:int32)`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 13;;

(* ~bit 1 fl from a room implication and its antecedent                      *)

let S2N_SCC_NOGROW_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     rand(concl th) = `~bit 1 (fl:byte)` &&
     not(can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_scc_room_gcc13_O2")) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

let S2N_SCC_EMPTY_TAC =
  S2N_SCC_SIM S2N_SCC_EMPTY_CALL
   [`conn:int64`; `out:int64`; `ins:bool`; `snt:num`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `fl:byte`; `val(hwm:int32)`;
    `val(wc:int32) + 3`;
    `APPEND (APPEND pre (tls_uint 3 (LENGTH(c:byte list)))) c`;
    `val(wc:int32)`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] 24;;

let S2N_SCC_LEN_ARITH_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND; LENGTH_TLS_UINT;
                              S2N_SCC_LENGTH2; LENGTH]) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_UINT; S2N_SCC_LENGTH2; LENGTH] THEN
  ASM_ARITH_TAC;;

let S2N_SCC_ROOM_TAC =
  DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_scc_room_gcc13_O2")) (concl th))) THEN
  S2N_SCC_LEN_ARITH_TAC;;

let S2N_SCC_ROOM1_TAC =
  SUBGOAL_THEN
   `val(bsize:int32) < (val(wc:int32) + 3) + LENGTH(pre:byte list) + 3
    ==> ~bit 1 (fl:byte)`
  ASSUME_TAC THENL [S2N_SCC_ROOM_TAC; ALL_TAC];;

let S2N_SCC_ROOM2_TAC =
  SUBGOAL_THEN
   `(val(wc:int32) + 3) + LENGTH(APPEND pre (tls_uint 3 (LENGTH(c:byte list))))
    <= val(bsize:int32) /\
    (val bsize < (val wc + 3) + LENGTH(APPEND pre (tls_uint 3 (LENGTH c))) +
                 LENGTH c ==> ~bit 1 (fl:byte))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [S2N_SCC_LEN_ARITH_TAC; S2N_SCC_ROOM_TAC]; ALL_TAC];;

let S2N_SCC_ROOM3_TAC =
  SUBGOAL_THEN
   `val(rc:int32) <= (val(wc:int32) + 3) +
      LENGTH(APPEND (APPEND pre (tls_uint 3 (LENGTH(c:byte list)))) c) /\
    (val wc + 3) +
      LENGTH(APPEND (APPEND pre (tls_uint 3 (LENGTH c))) c) <=
      val(bsize:int32) /\
    (val bsize < (val wc + 3) +
       LENGTH(APPEND (APPEND pre (tls_uint 3 (LENGTH c))) c) + 2
     ==> ~bit 1 (fl:byte))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [S2N_SCC_LEN_ARITH_TAC; S2N_SCC_LEN_ARITH_TAC; S2N_SCC_ROOM_TAC];
    ALL_TAC];;

let S2N_SCC_WREG_TAC reg k v =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  SUBGOAL_THEN (mk_eq(list_mk_comb(
    `read:(armstate,int32)component->armstate->int32`,[reg; s]), v))
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN TRY(CONV_TAC WORD_REDUCE_CONV);
    ALL_TAC];;

let S2N_SCC_STEP_INIT_TAC =
  SUBGOAL_THEN `val(wc:int32) <= val wc + 3` ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_scc_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th ->
    if is_comb(concl th) && is_const(fst(strip_comb(concl th))) &&
       fst(dest_const(fst(strip_comb(concl th)))) = "s2n_scc_ct_gcc13_O2"
    then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_scc_ct_gcc13_O2;
                                       s2n_scc_chain_gcc13_O2] th)
    else NO_TAC) THEN
  SUBGOAL_THEN `s2n_scc_ct_gcc13_O2 pc cdata (word_add p (word 104)) t s0`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[s2n_scc_ct_gcc13_O2]; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(p:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  TRY(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        can (find_term ((=) `X22`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  ABBREV_TAC `dp = (cdata:int64->int64) p` THEN
  ARM_STEPS_TAC S2N_SCC_EXEC (1--5) THEN
  S2N_SCC_WREG_TAC `W1` 5 `word(LENGTH(c:byte list)):int32`;;

let S2N_SCC_U24OK_TAC =
  ARM_STEPS_TAC S2N_SCC_EXEC (7--12) THEN
  S2N_SCC_WREG_TAC `W2` 12 `word(LENGTH(c:byte list)):int32`;;

let S2N_SCC_SP_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_SCC_SLOT_NONZERO o
    check (fun th -> concl th = `496 <= val(stackpointer:int64)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SCC_ALIGNED80 o
    check (fun th -> concl th = `aligned 16 (stackpointer:int64)`)) THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (out:int64,40) (conn:int64,1872)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> is_cond(concl th) &&
      lhand(rator(concl th)) = `ins:bool`)) THEN
    COND_CASES_TAC THEN DISCH_TAC THENL [FIRST_X_ASSUM SUBST1_TAC; ALL_TAC]
    THEN NONOVERLAPPING_TAC;
    ALL_TAC];;

let S2N_SCC_CT_NOW_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let ct = list_mk_comb(`s2n_scc_ct_gcc13_O2`,
      [`pc:num`; `cdata:int64->int64`; `word_add p (word 104):int64`;
       `t:(int64#byte list)list`]) in
    SUBGOAL_THEN (mk_comb(ct,s)) ASSUME_TAC THENL
     [MP_TAC(SPECL [`pc:num`; `stackpointer:int64`; `bdata:int64`;
        `bsize:int32`; `wc:int32`; `out:int64`; `conn:int64`; `tlsb:int64`;
        `cdata:int64->int64`; `t:(int64#byte list)list`;
        `word_add p (word 104):int64`] S2N_SCC_CT_PRESERVED) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               REWRITE_TAC[ALL] THEN
               FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
                   Comb(Comb(Const("ALL",_),_),l) ->
                     l = `t:(int64#byte list)list`
                 | _ -> false)) THEN
               MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
               SIMP_TAC[];
               REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC];
        ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `s0:armstate` THEN CONJ_TAC
      THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[s2n_scc_frame_gcc13_O2;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_SCC_ABBREV_VALS_TAC THEN S2N_MONOTONE_MAYCHANGE_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_scc_ct_gcc13_O2] o
      check (fun th -> concl th = mk_comb(ct,s))));;

let S2N_SCC_TO_LIST_TAC =
  ARM_STEPS_TAC S2N_SCC_EXEC (14--17) THEN S2N_SCC_VERSION_TAC THEN
  ARM_STEPS_TAC S2N_SCC_EXEC (18--23) THEN
  S2N_SCC_WREG_TAC `W0` 23 `word 9:int32` THEN S2N_SCC_CT_NOW_TAC;;

let S2N_SCC_IH_TAC vth pre' k =
  let sk = "s"^string_of_int k in
  S2N_SCC_CT_NOW_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
           (concl th)
    then MP_TAC(REWRITE_RULE[vth] (SPECL [`p:int64`; pre'] th))
    else NO_TAC) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC; S2N_SCC_ROOM_TAC;
           S2N_SCC_LEN_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_scc_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_SCC_EXEC sk THEN S2N_SCC_FINAL_TAC;;

let S2N_SCC_IH_FACTS_TAC tls13 pre' =
  let room = mk_comb(mk_comb(`s2n_scc_room_gcc13_O2`,tls13),
                     `t:(int64#byte list)list`) in
  let len = mk_comb(`LENGTH:byte list->num`,pre') in
  let x = mk_binop `(+):num->num->num` `val(wc:int32) + 3` len in
  let f1 = mk_binop `(<=):num->num->bool` x `val(bsize:int32)`
  and f2 = mk_imp(mk_binop `(<):num->num->bool` `val(bsize:int32)`
                   (mk_binop `(+):num->num->num` `val(wc:int32) + 3`
                     (mk_binop `(+):num->num->num` len room)),
                  `~bit 1 (fl:byte)`) in
  SUBGOAL_THEN f1 ASSUME_TAC THENL [S2N_SCC_LEN_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN f2 ASSUME_TAC THENL [S2N_SCC_ROOM_TAC; ALL_TAC];;

let S2N_SCC_LOOP = prove
 (S2N_SCC_LOOP_STMT,
  let pre2 = `APPEND (APPEND pre (tls_uint 3 (LENGTH(c:byte list)))) c`
  and pre3 = `APPEND (APPEND (APPEND pre (tls_uint 3 (LENGTH(c:byte list))))
                       c) [word 0:byte; word 0]` in
  let full3_tac =
    SUBGOAL_THEN `33 < val(av:byte)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        can (find_term
          ((=) `APPEND pre (tls_uint 3 (LENGTH(c:byte list)))`))
          (concl th))) THEN
      UNDISCH_TAC
       `val(bsize:int32) < ((val(wc:int32) + 3) + LENGTH(pre:byte list)) +
                           3 + LENGTH(c:byte list) +
                           (if 33 < val(av:byte) then 2 else 0)` THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_UINT] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN S2N_SCC_ROOM3_TAC THEN
    SUBGOAL_THEN
     `val(bsize:int32) < (val(wc:int32) + 3) +
        LENGTH(APPEND (APPEND pre (tls_uint 3 (LENGTH(c:byte list)))) c) + 2`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `val(bsize:int32) < ((val(wc:int32) + 3) + LENGTH(pre:byte list)) +
                           3 + LENGTH(c:byte list) +
                           (if 33 < val(av:byte) then 2 else 0)` THEN
      ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_UINT] THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_SCC_NOGROW_TAC THEN
    S2N_SCC_STEP_INIT_TAC THEN S2N_SCC_U24_TAC THEN S2N_SCC_U24OK_TAC THEN
    S2N_SCC_BYTES_TAC THEN S2N_SCC_TO_LIST_TAC THEN S2N_SCC_EMPTY_TAC THEN
    S2N_SCC_RUN_TAC THEN S2N_SCC_ERR_FINAL_TAC in
  let ok13_tac =
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `((val(wc:int32) + 3) + LENGTH(pre:byte list)) + 3 +
      LENGTH(c:byte list) + 2 =
      (val wc + 3) + LENGTH(APPEND (APPEND (APPEND pre
                     (tls_uint 3 (LENGTH c))) c) [word 0:byte; word 0])`
    SUBST1_TAC THENL
     [REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_UINT; S2N_SCC_LENGTH2] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    S2N_SCC_ROOM3_TAC THEN
    SUBGOAL_THEN
     `~(val(bsize:int32) < (val(wc:int32) + 3) +
          LENGTH(APPEND (APPEND pre (tls_uint 3 (LENGTH(c:byte list)))) c) +
          2)`
    ASSUME_TAC THENL [S2N_SCC_LEN_ARITH_TAC; ALL_TAC] THEN
    S2N_SCC_IH_FACTS_TAC `T` pre3 THEN
    S2N_SCC_STEP_INIT_TAC THEN S2N_SCC_U24_TAC THEN S2N_SCC_U24OK_TAC THEN
    S2N_SCC_BYTES_TAC THEN S2N_SCC_TO_LIST_TAC THEN S2N_SCC_EMPTY_TAC THEN
    ARM_STEPS_TAC S2N_SCC_EXEC (25--26) THEN
    S2N_SCC_IH_TAC (EQT_INTRO(ASSUME `33 < val(av:byte)`)) pre3 27
  and ok12_tac =
    ASM_REWRITE_TAC[APPEND_NIL] THEN
    SUBGOAL_THEN
     `((val(wc:int32) + 3) + LENGTH(pre:byte list)) + 3 +
      LENGTH(c:byte list) + 0 =
      (val wc + 3) + LENGTH(APPEND (APPEND pre (tls_uint 3 (LENGTH c))) c)`
    SUBST1_TAC THENL
     [REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_UINT] THEN ARITH_TAC; ALL_TAC]
    THEN
    S2N_SCC_IH_FACTS_TAC `F` pre2 THEN
    S2N_SCC_STEP_INIT_TAC THEN S2N_SCC_U24_TAC THEN S2N_SCC_U24OK_TAC THEN
    S2N_SCC_BYTES_TAC THEN
    ARM_STEPS_TAC S2N_SCC_EXEC (14--17) THEN S2N_SCC_VERSION_TAC THEN
    S2N_SCC_IH_TAC (EQF_INTRO(ASSUME `~(33 < val(av:byte))`)) pre2 18 in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN S2N_SCC_SP_TAC THEN
  LIST_INDUCT_TAC THENL [S2N_SCC_LOOP_BASE_TAC; ALL_TAC] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`; `q:int64`; `pre:byte list`]
  THEN REWRITE_TAC[ALL; s2n_scc_room_gcc13_O2] THEN STRIP_TAC THEN
  S2N_SCC_CURSOR_TAC THEN
  REWRITE_TAC[S2N_SCC_APPEND_STEP; s2n_scc_rest_error_gcc13_O2] THEN
  S2N_SCC_ROOM1_TAC THEN
  (*** A certificate of 2 EXP 24 bytes or more ***)
  ASM_CASES_TAC `2 EXP 24 <= LENGTH(c:byte list)` THEN ASM_REWRITE_TAC[]
  THENL
   [S2N_SCC_STEP_INIT_TAC THEN S2N_SCC_U24_TAC THEN S2N_SCC_RUN_TAC THEN
    S2N_SCC_ERR_FINAL_TAC;
    ALL_TAC] THEN
  (*** No room for its length ***)
  ASM_CASES_TAC
   `val(bsize:int32) < (val(wc:int32) + 3) + LENGTH(pre:byte list) + 3`
  THENL
   [SUBGOAL_THEN
     `val(bsize:int32) < ((val(wc:int32) + 3) + LENGTH(pre:byte list)) + 3 +
                         LENGTH(c:byte list) +
                         (if 33 < val(av:byte) then 2 else 0)`
    ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    S2N_SCC_STEP_INIT_TAC THEN S2N_SCC_U24_TAC THEN S2N_SCC_RUN_TAC THEN
    S2N_SCC_ERR_FINAL_TAC;
    ALL_TAC] THEN
  (*** No room for its bytes ***)
  S2N_SCC_ROOM2_TAC THEN
  ASM_CASES_TAC
   `val(bsize:int32) < (val(wc:int32) + 3) +
      LENGTH(APPEND pre (tls_uint 3 (LENGTH(c:byte list)))) + LENGTH c`
  THENL
   [SUBGOAL_THEN
     `val(bsize:int32) < ((val(wc:int32) + 3) + LENGTH(pre:byte list)) + 3 +
                         LENGTH(c:byte list) +
                         (if 33 < val(av:byte) then 2 else 0)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `val(bsize:int32) < (val(wc:int32) + 3) +
          LENGTH(APPEND pre (tls_uint 3 (LENGTH(c:byte list)))) + LENGTH c`
      THEN REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_UINT] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN S2N_SCC_NOGROW_TAC THEN
    S2N_SCC_STEP_INIT_TAC THEN S2N_SCC_U24_TAC THEN S2N_SCC_U24OK_TAC THEN
    S2N_SCC_BYTES_TAC THEN S2N_SCC_RUN_TAC THEN S2N_SCC_ERR_FINAL_TAC;
    ALL_TAC] THEN
  (*** No room for the empty block of extensions (TLS 1.3), or success ***)
  ASM_CASES_TAC
   `val(bsize:int32) < ((val(wc:int32) + 3) + LENGTH(pre:byte list)) + 3 +
                       LENGTH(c:byte list) +
                       (if 33 < val(av:byte) then 2 else 0)`
  THENL
   [full3_tac;
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `33 < val(av:byte)` THENL
     [ok13_tac; ok12_tac]]);;

(* ------------------------------------------------------------------------- *)
(* The list of the leaf (S2N_EXTENSION_LIST_CERTIFICATE) at the write cursor *)
(* w0 + LENGTH pre: the error of s2n_scc_list_error_gcc13_O2, or the block   *)
(* of the extensions es written after pre.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_SCC_LIST6_CALL_STMT =
 `!conn out ins n arr tys iana resp minv sendf shouldf b d err cc av rcv snt
   bdata bsize rc fl h w0 pre w1 pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev xa xl xv.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 416 <= val stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!j. j < n
          ==> s2n_extension_send_should_send_xcontract_gcc13_O2 (shouldf j)
               256 pc tga mmf msf tlsb ea el ev xa xl xv conn
               (s2n_els_conn_gcc13_O2 ins cc (word(w0 + LENGTH pre))
                 (word(MAX h (w0 + LENGTH pre))) fl
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 2)
               (b j) /\
              s2n_extension_send_send_xcontract_gcc13_O2 (sendf j)
               256 pc tga mmf msf tlsb ea el ev xa xl xv ins conn
               (s2n_els_conn_gcc13_O2 ins cc (word(w0 + LENGTH pre))
                 (word(MAX h (w0 + LENGTH pre))) fl
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 6)
               (d j) /\
              s2n_extension_send_send_error_xcontract_gcc13_O2 (sendf j)
               256 pc tga mmf msf tlsb ea el ev xa xl xv ins conn
               (s2n_els_conn_gcc13_O2 ins cc (word(w0 + LENGTH pre))
                 (word(MAX h (w0 + LENGTH pre))) fl
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 6)
               (d j) (err j) /\
              ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
              ~(sendf j = word 0)) /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 416),416))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el; xa,xl] /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          conn,s2n_connection_size] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 416),416;
                tlsb,libs2n_tls_size; conn,s2n_connection_size;
                out,40; bdata,val bsize]) /\
     val rc <= w0 + LENGTH pre /\ w0 + LENGTH pre <= val bsize /\
     h <= val bsize /\
     (val bsize < w0 + LENGTH pre + 2 + s2n_els_room_gcc13_O2 d n
      ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\ w1 <= w0 /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize; arr,8 * n; xa,xl] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size; arr,8 * n; xa,xl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_list_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = word S2N_EXTENSION_LIST_CERTIFICATE /\
               read X1 s = conn /\ read X2 s = out /\
               read (memory :> bytes64
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            S2N_EXTENSION_LIST_CERTIFICATE +
                            s2n_extension_type_list__extension_types))) s =
               arr /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            S2N_EXTENSION_LIST_CERTIFICATE +
                            s2n_extension_type_list__count))) s =
               word n /\
               (!j. j < n
                    ==> read (memory :> bytes64(word_add arr (word(8 * j))))
                             s = tys j /\
                        read (memory :> bytes16(tys j)) s = iana j /\
                        read (memory :> bytes8(word_add (tys j)
                               (word s2n_extension_type__is_response))) s =
                        resp j /\
                        read (memory :> bytes16(word_add (tys j)
                               (word s2n_extension_type__minimum_version)))
                             s = minv j /\
                        read (memory :> bytes64(word_add (tys j)
                               (word s2n_extension_type__send))) s =
                        sendf j /\
                        read (memory :> bytes64(word_add (tys j)
                               (word s2n_extension_type__should_send))) s =
                        shouldf j) /\
               read (memory :> bytes(conn,s2n_connection_size)) s =
               s2n_extension_send_io_gcc13_O2 ins cc (word(w0 + LENGTH pre))
                (word(MAX h (w0 + LENGTH pre))) fl /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s =
               word(w0 + LENGTH pre) /\
               read (memory :> bytes32(word_add out (word 32))) s =
               word(MAX h (w0 + LENGTH pre)) /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word w0),
                                        LENGTH pre)) s = pre /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv)
          (\s. read PC s = returnaddress /\
               (if ~(s2n_scc_list_error_gcc13_O2 iana resp minv b d err av rcv
                      n (val bsize) (w0 + LENGTH pre) = NONE)
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_els_code_gcc13_O2
                        (s2n_scc_list_error_gcc13_O2 iana resp minv b d err
                          av rcv n (val bsize) (w0 + LENGTH pre)))
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word(w0 + LENGTH(APPEND pre (tls_extensions
                    (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)))) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX h (w0 + LENGTH(APPEND pre (tls_extensions
                    (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n))))) /\
                  read (memory :> bytes8(word_add out (word 36))) s =
                  (if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n = []
                   then fl else word_and fl (word 251)) /\
                  read (memory :> bytelist(word_add bdata (word w0),
                    LENGTH(APPEND pre (tls_extensions
                      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)))))
                       s =
                  APPEND pre (tls_extensions
                    (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)) /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s =
                  s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 416),416);
                      memory :> bytes(word_add bdata (word w1),val bsize - w1);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SCC_LIST6_CALL = prove
 (S2N_SCC_LIST6_CALL_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  CONV_TAC(DEPTH_CONV S2N_SCC_PCADD_CONV) THEN
  MP_TAC(SPECL [`w0:num`; `pre:byte list`; `h:num`; `bsize:int32`]
    S2N_SCC_CURSOR_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `out:int64`; `ins:bool`; `n:num`;
    `arr:int64`; `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
    `b:num->bool`; `d:num->byte list`; `err:num->num`; `cc:num`;
    `av:byte`; `rcv:num`; `snt:num`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `word(w0 + LENGTH(pre:byte list)):int32`;
    `word(MAX h (w0 + LENGTH(pre:byte list))):int32`; `fl:byte`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
    `xl:num`; `xv:num`]
   (S2N_SCC_LIST_SEND 6)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN
    FIRST
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th ->
        if is_forall(concl th) &&
           can (find_term ((=) `tys:num->int64`)) (concl th) &&
           can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "nonoverlapping")) (concl th)
        then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[MAX] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `es = s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n` THEN
  MP_TAC(SPECL [`w0:num`; `pre:byte list`; `tls_extensions es`; `h:num`]
    S2N_SCC_NEXT_CURSOR) THEN
  STRIP_TAC THEN
  REWRITE_TAC[s2n_scc_list_error_gcc13_O2; GSYM ADD_ASSOC] THEN
  ASM_CASES_TAC `val(bsize:int32) < w0 + LENGTH(pre:byte list) + 2` THEN
  ASM_REWRITE_TAC[option_DISTINCT; s2n_els_code_gcc13_O2] THENL
   [S2N_SCC_CALL0_TAC THEN S2N_SCC_FINAL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `s2n_els_error_gcc13_O2 iana resp minv b d err av rcv (val(bsize:int32))
     (w0 + LENGTH(pre:byte list) + 2) n = NONE` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC; S2N_SCC_CALL0_TAC THEN S2N_SCC_FINAL_TAC] THEN
  ASM_CASES_TAC `2 EXP 16 <= LENGTH(tls_list tls_extension (es:tls_exts))`
  THEN ASM_REWRITE_TAC[option_DISTINCT; s2n_els_code_gcc13_O2] THENL
   [S2N_SCC_CALL0_TAC THEN S2N_SCC_FINAL_TAC; ALL_TAC] THEN
  S2N_SCC_CALL0_TAC THEN
  MP_TAC(SPECL [`bdata:int64`; `w0:num`; `pre:byte list`;
                `tls_extensions es`; `s1:armstate`] S2N_SCC_PREFIX) THEN
  ASM_REWRITE_TAC[GSYM LENGTH_APPEND] THEN DISCH_TAC THEN
  S2N_SCC_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection when the stuffer is its handshake.io, from    *)
(* the parts of the connection outside the 9 bytes of the fields of the      *)
(* stuffer (as at the start) and the fields                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_SCC_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_extension_send_bytes_gcc13_O2 y p (k + m) =
     s2n_extension_send_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_extension_send_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; LEFT_ADD_DISTRIB;
              EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_SCC_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_extension_send_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_extension_send_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1;
           MOD_LT]);;

let S2N_SCC_PUT_BOUND = prove
 (`!x k l v n.
     x < 2 EXP (8 * n) /\ k + l <= n
     ==> s2n_extension_send_put_gcc13_O2 x k l v < 2 EXP (8 * n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `2 EXP (8 * n) = 2 EXP (8 * (k + l)) * 2 EXP (8 * (n - (k + l)))`
  (fun th -> SUBST1_TAC th THEN
             UNDISCH_TAC `x < 2 EXP (8 * n)` THEN SUBST1_TAC th) THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`; `x:num`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`;
                `s2n_extension_send_put_gcc13_O2 x k l v`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ; S2N_EXTENSION_SEND_PUT_PARTS] THEN
  MESON_TAC[]);;

let S2N_SCC_PUT_PUT = prove
 (`!x k l v w.
     s2n_extension_send_put_gcc13_O2 (s2n_extension_send_put_gcc13_O2 x k l v)
      k l w =
     s2n_extension_send_put_gcc13_O2 x k l w`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [s2n_extension_send_put_gcc13_O2] THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_PUT_PARTS] THEN
  REWRITE_TAC[s2n_extension_send_put_gcc13_O2]);;

let S2N_SCC_FIELDS_BOUND = prove
 (`!(w:int32) (h:int32) (f:byte).
     val w + 2 EXP 32 * val h + 2 EXP 64 * val f < 2 EXP (8 * 9)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND))
   [`w:int32`; `h:int32`; `f:byte`] THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let S2N_SCC_CONN_JOIN = prove
 (`!(conn:int64) y s.
     y < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,1900)) s =
     s2n_extension_send_bytes_gcc13_O2 y 0 1900 /\
     read (memory :> bytes(word_add conn (word 1900),9)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1900 9 /\
     read (memory :> bytes(word_add conn (word 1909),2371)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1909 2371
     ==> read (memory :> bytes(conn,4280)) s = y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
   [GSYM(MATCH_MP S2N_SCC_BYTES_ALL th)]) THEN
  REWRITE_TAC[ARITH_RULE `4280 = 1900 + 9 + 2371`] THEN
  REWRITE_TAC[S2N_SCC_BYTES_SPLIT] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_SCC_IO_REJOIN = prove
 (`!(conn:int64) out cc (wc:int32) (hwm:int32) (fl:byte) (w':int32)
    (h':int32) s.
     word_add conn (word 1872) = out /\
     s2n_extension_send_io_gcc13_O2 T cc wc hwm fl < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,1900)) s =
     s2n_extension_send_bytes_gcc13_O2
      (s2n_extension_send_io_gcc13_O2 T cc wc hwm fl) 0 1900 /\
     read (memory :> bytes(word_add conn (word 1909),2371)) s =
     s2n_extension_send_bytes_gcc13_O2
      (s2n_extension_send_io_gcc13_O2 T cc wc hwm fl) 1909 2371 /\
     read (memory :> bytes32(word_add out (word 28))) s = w' /\
     read (memory :> bytes32(word_add out (word 32))) s = h' /\
     read (memory :> bytes8(word_add out (word 36))) s = fl
     ==> read (memory :> bytes(conn,4280)) s =
         s2n_extension_send_io_gcc13_O2 T cc w' h' fl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `out:int64`)) THEN
  SUBGOAL_THEN
   `s2n_extension_send_io_gcc13_O2 T cc w' h' fl =
    s2n_extension_send_put_gcc13_O2
     (s2n_extension_send_io_gcc13_O2 T cc wc hwm fl) 1900 9
     (val(w':int32) + 2 EXP 32 * val(h':int32) + 2 EXP 64 * val(fl:byte))`
  SUBST1_TAC THENL
   [REWRITE_TAC[s2n_extension_send_io_gcc13_O2; S2N_SCC_PUT_PUT] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC S2N_SCC_CONN_JOIN THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_SCC_PUT_BOUND THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ASM_SIMP_TAC[S2N_EXTENSION_SEND_PUT_BYTES; ARITH_RULE `0 + 1900 <= 1900`];
    REWRITE_TAC[S2N_EXTENSION_SEND_PUT_BYTES] THEN
    REWRITE_TAC[S2N_SCC_FIELDS9] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV
      NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
    REWRITE_TAC[S2N_SCC_FIELDS_BOUND];
    ASM_SIMP_TAC[S2N_EXTENSION_SEND_PUT_BYTES;
                 ARITH_RULE `1900 + 9 <= 1909`]]);;

(* ------------------------------------------------------------------------- *)
(* The constant data of the list of the leaf as a predicate of the state,    *)
(* and its preservation by the frame.                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_scc_l6_gcc13_O2 = new_definition
 `s2n_scc_l6_gcc13_O2 (pc:num) (arr:int64) (n:num) (tys:num->int64)
     (iana:num->int16) (resp:num->byte) (minv:num->int16)
     (sendf:num->int64) (shouldf:num->int64) (s:armstate) <=>
    read (memory :> bytes64
           (word(pc + data_extension_lists +
                 s2n_extension_type_list_size *
                 S2N_EXTENSION_LIST_CERTIFICATE +
                 s2n_extension_type_list__extension_types))) s = arr /\
    read (memory :> bytes8
           (word(pc + data_extension_lists +
                 s2n_extension_type_list_size *
                 S2N_EXTENSION_LIST_CERTIFICATE +
                 s2n_extension_type_list__count))) s = word n /\
    (!j. j < n
         ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s =
             tys j /\
             read (memory :> bytes16(tys j)) s = iana j /\
             read (memory :> bytes8(word_add (tys j)
                    (word s2n_extension_type__is_response))) s = resp j /\
             read (memory :> bytes16(word_add (tys j)
                    (word s2n_extension_type__minimum_version))) s = minv j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__send))) s = sendf j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__should_send))) s = shouldf j)`;;

let S2N_SCC_L6_PRESERVED = prove
 (`!pc arr n tys iana resp minv sendf shouldf stackpointer bdata bsize wc
    out conn tlsb.
     val wc <= val bsize /\
     ALL (nonoverlapping (word(pc + libs2n_data),libs2n_data_size))
      [word_sub stackpointer (word 496),496; bdata,val bsize; out,40;
       conn,4280; tlsb,36] /\
     ALL (nonoverlapping (arr,8 * n))
      [word_sub stackpointer (word 496),496; bdata,val bsize; out,40;
       conn,4280; tlsb,36] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 496),496; bdata,val bsize;
                out,40; conn,4280; tlsb,36])
     ==> !s s'. s2n_scc_l6_gcc13_O2 pc arr n tys iana resp minv sendf shouldf
                 s /\
                s2n_scc_frame_gcc13_O2 stackpointer bdata bsize wc out conn
                 tlsb s s'
                ==> s2n_scc_l6_gcc13_O2 pc arr n tys iana resp minv sendf
                     shouldf s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  CONV_TAC(DEPTH_CONV S2N_SCC_PCADD_CONV) THEN
  S2N_SCC_FRAME_EXPAND_TAC THEN
  REWRITE_TAC[s2n_scc_l6_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV S2N_SCC_PCADD_CONV) THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_SCC_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    S2N_SCC_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ABBREV_TAC `ty = (tys:num->int64) j` THEN
    REPEAT CONJ_TAC THEN S2N_SCC_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_SCC_FLAGS_AND = prove
 (`!fl:byte. bit 1 (word_and fl (word 251)) <=> bit 1 fl`,
  REWRITE_TAC[BIT_WORD_AND] THEN CONV_TAC(ONCE_DEPTH_CONV BIT_WORD_CONV) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let S2N_SCC_FL_BIT1 = prove
 (`!p (fl:byte).
     bit 1 (if p then fl else word_and fl (word 251)) <=> bit 1 fl`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[S2N_SCC_FLAGS_AND]);;

let S2N_SCC_LIST_FIRST = prove
 (`!tls13 es (p:int64) c l.
     s2n_scc_list_gcc13_O2 tls13 es (CONS (p,c) l) =
     APPEND (APPEND (APPEND (tls_uint 3 (LENGTH c)) c)
                    (if tls13 then tls_extensions es else []))
            (s2n_scc_list_gcc13_O2 tls13 [] l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_scc_list_gcc13_O2; s2n_scc_entries_gcc13_O2; MAP;
              TLS_LIST_CLAUSES] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[tls_certificate_entry; tls_vector; APPEND_ASSOC; APPEND_NIL]);;

let S2N_SCC_VEC_CURSOR = prove
 (`!(wc:int32) X.
     word_add wc (word(LENGTH(tls_vector 3 X))) =
     word((val wc + 3) + LENGTH X) /\
     val wc + LENGTH(tls_vector 3 X) = (val wc + 3) + LENGTH X`,
  REWRITE_TAC[LENGTH_TLS_VECTOR; GSYM ADD_ASSOC] THEN
  REWRITE_TAC[WORD_ADD; WORD_VAL]);;

let S2N_SCC_MAIN_RUN_TAC =
  let cs = S2N_CALCULATE_STACKTRACE_TAC S2N_SCC_EXEC in
  S2N_RUN_TAC (S2N_SCC_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]);;

let S2N_SCC_PRESERVE_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23`;;

let S2N_SCC_VAL0_TAC tm =
  SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,tm),`0`)))
  ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

let S2N_SCC_CHAIN_S0_TAC =
  TRY(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "s2n_scc_chain_gcc13_O2")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  TRY(FIRST_X_ASSUM(fun th ->
        let c = concl th in
        if is_comb c && is_const(fst(strip_comb c)) &&
           fst(dest_const(fst(strip_comb c))) = "s2n_scc_chain_gcc13_O2"
        then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_scc_chain_gcc13_O2] th)
        else NO_TAC));;

let S2N_SCC_NULL_PATH_TAC =
  S2N_SCC_PRESERVE_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_SCC_CHAIN_S0_TAC THEN
  S2N_SCC_MAIN_RUN_TAC THEN S2N_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* The extensions written by a list take at most its room                    *)

let S2N_SCC_LENGTH_EXTENSION = prove
 (`!t d. LENGTH(tls_extension(t,d)) = 4 + LENGTH d`,
  REWRITE_TAC[tls_extension; LENGTH_APPEND; LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_SCC_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) l1 l2.
     tls_list e (APPEND l1 l2) = APPEND (tls_list e l1) (tls_list e l2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_SCC_BYTES_SUC = prove
 (`!iana resp minv b d av rcv i.
     tls_list tls_extension
      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i)) =
     APPEND (tls_list tls_extension
              (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i))
            (if s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv
             then tls_extension(iana i,d i) else [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; S2N_SCC_TLS_LIST_APPEND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS_LIST_CLAUSES; APPEND_NIL]);;

let S2N_SCC_ROOM_BOUND = prove
 (`!iana resp minv b d av rcv i.
     LENGTH(tls_list tls_extension
             (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)) <=
     s2n_els_room_gcc13_O2 d i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; s2n_els_room_gcc13_O2;
              TLS_LIST_CLAUSES; LENGTH; LE_REFL] THEN
  REWRITE_TAC[GSYM s2n_els_exts_gcc13_O2; S2N_SCC_BYTES_SUC;
              LENGTH_APPEND] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[S2N_SCC_LENGTH_EXTENSION; LENGTH] THEN ASM_ARITH_TAC);;

let S2N_SCC_MAIN_INIT_TAC extra =
  REWRITE_TAC[option_DISTINCT; s2n_els_code_gcc13_O2] THEN
  S2N_SCC_PRESERVE_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_SCC_CHAIN_S0_TAC THEN
  SUBGOAL_THEN `s2n_scc_ct_gcc13_O2 pc cdata (word_add p (word 104)) t s0`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[s2n_scc_ct_gcc13_O2]; ALL_TAC] THEN
  S2N_SCC_VAL0_TAC `p:int64` THEN extra THEN
  ABBREV_TAC `dp = (cdata:int64->int64) p` THEN
  ARM_STEPS_TAC S2N_SCC_EXEC (1--20);;

let S2N_SCC_RESERVE_TAC =
  S2N_SCC_SIM S2N_STUFFER_RESERVE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`out:int64`; `word_add (word_sub stackpointer (word 80)) (word 64):int64`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 21;;

let S2N_SCC_ROOM0_TAC =
  SUBGOAL_THEN `val(bsize:int32) < val(wc:int32) + 3 ==> ~bit 1 (fl:byte)`
  ASSUME_TAC THENL [S2N_SCC_ROOM_TAC; ALL_TAC];;

(* Re-state a fact lhs = old as lhs = new, removing the old one              *)

let S2N_SCC_RESTATE_TAC lhs rhs' tac =
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = lhs)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN (mk_eq(lhs,rhs')) ASSUME_TAC THENL
     [REWRITE_TAC[th] THEN tac; ALL_TAC]);;

let S2N_SCC_AFTER_RESERVE_TAC =
  S2N_SCC_RESTATE_TAC
   `read (memory :> bytes32(word_add out (word 28))) s21`
   `word((val(wc:int32) + 3) + LENGTH([]:byte list)):int32`
   (REWRITE_TAC[LENGTH; ADD_CLAUSES] THEN REWRITE_TAC[WORD_ADD; WORD_VAL]) THEN
  S2N_SCC_RESTATE_TAC
   `read (memory :> bytes32(word_add out (word 32))) s21`
   `word(MAX (val(hwm:int32)) ((val(wc:int32) + 3) + LENGTH([]:byte list)))
    :int32`
   (REWRITE_TAC[LENGTH; ADD_CLAUSES]) THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add bdata (word(val(wc:int32) + 3)),
                             LENGTH([]:byte list))) s21 = []`
  ASSUME_TAC THENL
   [REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; READ_MEMORY_BYTES_TRIVIAL;
                num_of_bytelist];
    ALL_TAC] THEN
  ARM_STEPS_TAC S2N_SCC_EXEC (22--25) THEN
  S2N_SCC_WREG_TAC `W1` 25 `word(LENGTH(c:byte list)):int32`;;

let S2N_SCC_U24_FIRST_TAC =
  S2N_SCC_SIM S2N_SCC_U24_CALL
   [`out:int64`; `c:byte list`; `bdata:int64`; `bsize:int32`; `fl:byte`;
    `val(hwm:int32)`; `val(wc:int32) + 3`; `[]:byte list`; `val(wc:int32)`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 26;;

let S2N_SCC_FIRST_FACTS_TAC =
  SUBGOAL_THEN
   `~(bdata:int64 = word 0) /\ val(wc:int32) <= val wc + 3 /\
    (val wc + 3) + LENGTH([]:byte list) <= val(bsize:int32) /\
    (val bsize < (val wc + 3) + LENGTH([]:byte list) + 3 ==> ~bit 1 (fl:byte))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `bdata:int64 = word 0`)) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ARITH_TAC;
      REWRITE_TAC[LENGTH; ADD_CLAUSES] THEN ASM_ARITH_TAC;
      S2N_SCC_ROOM_TAC];
    ALL_TAC];;

let S2N_SCC_BYTES_FIRST_TAC =
  S2N_SCC_SIM S2N_SCC_BYTES_CALL
   [`out:int64`; `dp:int64`; `c:byte list`; `bdata:int64`; `bsize:int32`;
    `fl:byte`; `val(hwm:int32)`; `val(wc:int32) + 3`;
    `tls_uint 3 (LENGTH(c:byte list))`; `val(wc:int32)`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 33;;

let S2N_SCC_U24OK_FIRST_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 APPEND]) THEN
  ARM_STEPS_TAC S2N_SCC_EXEC (27--32) THEN
  S2N_SCC_WREG_TAC `W2` 32 `word(LENGTH(c:byte list)):int32`;;

let S2N_SCC_MAIN_FINAL_TAC =
  S2N_SCC_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_SCC_LENGTH_EXTS = prove
 (`!es. LENGTH(tls_extensions es) = 2 + LENGTH(tls_list tls_extension es)`,
  REWRITE_TAC[tls_extensions; LENGTH_TLS_VECTOR]);;

let S2N_SCC_CALL_OK = prove
 (`!iana resp minv b d err av rcv bsize w.
     s2n_els_call_error_gcc13_O2 iana resp minv b d err av rcv bsize w =
     NONE /\
     s2n_els_sent_gcc13_O2 iana resp minv b av rcv
     ==> w + 4 + LENGTH d <= bsize`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_els_call_error_gcc13_O2] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  ASM_ARITH_TAC);;

let S2N_SCC_ELS_FITS = prove
 (`!iana resp minv b d err av rcv bsize w n.
     w <= bsize /\
     s2n_els_error_gcc13_O2 iana resp minv b d err av rcv bsize w n = NONE
     ==> w + LENGTH(tls_list tls_extension
                     (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)) <=
         bsize`,
  REPLICATE_TAC 10 GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[s2n_els_exts_gcc13_O2; TLS_LIST_CLAUSES; LENGTH;
                ADD_CLAUSES] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `s2n_els_error_gcc13_O2 iana resp minv b d err av rcv bsize w n = NONE`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `SUC n`)) (concl th))) THEN
    REWRITE_TAC[s2n_els_error_gcc13_O2] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `SUC n`)) (concl th))) THEN
  ASM_REWRITE_TAC[s2n_els_error_gcc13_O2] THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_SCC_BYTES_SUC; LENGTH_APPEND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH; ADD_CLAUSES] THENL
   [MP_TAC(SPECL [`(iana:num->int16) n`; `(resp:num->byte) n`;
                  `(minv:num->int16) n`; `(b:num->bool) n`;
                  `(d:num->byte list) n`; `(err:num->num) n`; `av:byte`;
                  `rcv:num`; `bsize:num`;
                  `w + LENGTH(tls_list tls_extension
                        (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n))`]
      S2N_SCC_CALL_OK) THEN
    ASM_REWRITE_TAC[S2N_SCC_LENGTH_EXTENSION] THEN ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let S2N_SCC_LIST_FITS = prove
 (`!iana resp minv b d err av rcv n bsize w.
     s2n_scc_list_error_gcc13_O2 iana resp minv b d err av rcv n bsize w =
     NONE
     ==> w + LENGTH(tls_extensions
                     (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)) <=
         bsize /\
         LENGTH(tls_list tls_extension
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)) <
         2 EXP 16`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_scc_list_error_gcc13_O2] THEN
  REPEAT COND_CASES_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  REWRITE_TAC[S2N_SCC_LENGTH_EXTS] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
    `b:num->bool`; `d:num->byte list`; `err:num->num`; `av:byte`;
    `rcv:num`; `bsize:num`; `w + 2`; `n:num`] S2N_SCC_ELS_FITS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ARITH_TAC]);;

let S2N_SCC_ALL_T_TAC =
  FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),_),l) -> l = `t:(int64#byte list)list`
    | _ -> false)) THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN SIMP_TAC[];;

let pre12 = `APPEND (tls_uint 3 (LENGTH(c:byte list))) c`;;

let S2N_SCC_LOOP_CALL_TAC vth snt_n fl_n pre1 k =
  S2N_SCC_CT_NOW_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `out:int64`; `ins:bool`; `av:byte`; snt_n;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    fl_n; `cdata:int64->int64`; `pc:num`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `returnaddress:int64`; `x19_init:int64`;
    `x20_init:int64`; `x21_init:int64`; `x22_init:int64`;
    `x23_init:int64`; `x29_init:int64`] S2N_SCC_LOOP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[vth] o
    SPECL [`t:(int64#byte list)list`; `p:int64`; pre1]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; S2N_SCC_FL_BIT1] THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC; S2N_SCC_ALL_T_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_scc_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_SCC_EXEC ("s"^string_of_int k) THEN
  S2N_SCC_MAIN_FINAL_TAC;;

let S2N_SCC_TLS12_TAC =
  ASM_REWRITE_TAC[APPEND_NIL] THEN
  SUBGOAL_THEN `val(wc:int32) + 6 + LENGTH(c:byte list) + 0 =
                (val wc + 3) + LENGTH(APPEND (tls_uint 3 (LENGTH c)) c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_UINT] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_SCC_VEC_CURSOR] THEN REWRITE_TAC[LENGTH_TLS_VECTOR] THEN
  S2N_SCC_IH_FACTS_TAC `F` pre12 THEN
  S2N_SCC_MAIN_INIT_TAC ALL_TAC THEN S2N_SCC_RESERVE_TAC THEN
  S2N_SCC_AFTER_RESERVE_TAC THEN S2N_SCC_U24_FIRST_TAC THEN
  S2N_SCC_U24OK_FIRST_TAC THEN S2N_SCC_BYTES_FIRST_TAC THEN
  ARM_STEPS_TAC S2N_SCC_EXEC (34--37) THEN S2N_SCC_VERSION_TAC THEN
  S2N_SCC_LOOP_CALL_TAC (EQF_INTRO(ASSUME `~(33 < val(av:byte))`))
   `snt:num` `fl:byte` pre12 38;;

(* ------------------------------------------------------------------------- *)
(* TLS 1.3: the list of the leaf                                             *)
(* ------------------------------------------------------------------------- *)

let pre6 = `APPEND (tls_uint 3 (LENGTH(c:byte list))) c`;;

let S2N_SCC_W6 = `word((val(wc:int32) + 3) +
    LENGTH(APPEND (tls_uint 3 (LENGTH(c:byte list))) c)):int32`;;

let S2N_SCC_H6 = `word(MAX (val(hwm:int32)) ((val(wc:int32) + 3) +
    LENGTH(APPEND (tls_uint 3 (LENGTH(c:byte list))) c))):int32`;;

(* The hypotheses of TLS 1.3 (the callbacks at the cursors of the call, the  *)
(* data of the list) and the facts for the call                              *)

let S2N_SCC_TLS13_HYPS_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `33 < val(av:byte)` &&
    can (find_term (fun t -> is_const t && fst(dest_const t) =
      "s2n_extension_send_should_send_xcontract_gcc13_O2")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SPECL [S2N_SCC_W6; S2N_SCC_H6]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `33 < val(av:byte)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val(rc:int32) <= (val(wc:int32) + 3) +
      LENGTH(APPEND (tls_uint 3 (LENGTH(c:byte list))) c) /\
    (val wc + 3) + LENGTH(APPEND (tls_uint 3 (LENGTH c)) c) <=
    val(bsize:int32) /\
    (val bsize < (val wc + 3) + LENGTH(APPEND (tls_uint 3 (LENGTH c)) c) +
                 2 + s2n_els_room_gcc13_O2 d n ==> ~bit 1 (fl:byte))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [S2N_SCC_LEN_ARITH_TAC; S2N_SCC_LEN_ARITH_TAC; S2N_SCC_ROOM_TAC];
    ALL_TAC];;

(* The data of the list of the leaf at the current state, from s0 and the    *)
(* frame so far                                                              *)

let S2N_SCC_L6_TM =
  `s2n_scc_l6_gcc13_O2 pc arr n tys iana resp minv sendf shouldf`;;

let S2N_SCC_L6_S0_TAC =
  SUBGOAL_THEN (mk_comb(S2N_SCC_L6_TM,`s0:armstate`)) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_scc_l6_gcc13_O2] THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let S2N_SCC_L6_NOW_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_comb(S2N_SCC_L6_TM,s)) ASSUME_TAC THENL
     [MP_TAC(SPECL [`pc:num`; `arr:int64`; `n:num`; `tys:num->int64`;
        `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
        `sendf:num->int64`; `shouldf:num->int64`; `stackpointer:int64`;
        `bdata:int64`; `bsize:int32`; `wc:int32`; `out:int64`;
        `conn:int64`; `tlsb:int64`] S2N_SCC_L6_PRESERVED) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
        TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY NONOVERLAPPING_TAC THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(fun th ->
          if is_forall(concl th) &&
             can (find_term ((=) `tys:num->int64`)) (concl th) &&
             can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "nonoverlapping")) (concl th)
          then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `s0:armstate` THEN CONJ_TAC
      THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[s2n_scc_frame_gcc13_O2;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_SCC_ABBREV_VALS_TAC THEN S2N_MONOTONE_MAYCHANGE_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_scc_l6_gcc13_O2] o
      check (fun th -> concl th = mk_comb(S2N_SCC_L6_TM,s))));;

(* The parts of the connection outside the fields of handshake.io, at s0     *)

let S2N_SCC_PARTS_S0_TAC =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = `read (memory :> bytes(conn,4280)) s0` then
      let p1 = MATCH_MP S2N_SCC_READ_PART
                (CONJ th (ARITH_RULE `0 + 1900 <= 4280`))
      and p2 = MATCH_MP S2N_SCC_READ_PART
                (CONJ th (ARITH_RULE `1909 + 2371 <= 4280`)) in
      let bd = REWRITE_RULE[th; GSYM READ_COMPONENT_COMPOSE]
        (ISPECL [`conn:int64`; `4280`; `read memory (s0:armstate)`]
          READ_BYTES_BOUND) in
      ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] p1) THEN ASSUME_TAC p2 THEN
      ASSUME_TAC bd
    else NO_TAC);;

(* The steps from the return of s2n_stuffer_write_bytes to the call of the   *)
(* list of the leaf, with W0 and the data of the list                        *)

let S2N_SCC_TO_LIST6_TAC =
  ARM_STEPS_TAC S2N_SCC_EXEC (34--37) THEN S2N_SCC_VERSION_TAC THEN
  ARM_STEPS_TAC S2N_SCC_EXEC (38--42) THEN
  S2N_SCC_WREG_TAC `W0` 42 `word 6:int32` THEN S2N_SCC_L6_NOW_TAC;;

(* The bytes of the connection at the call of the list of the leaf, for the  *)
(* stuffer handshake.io of the connection (ins) or another one               *)

let S2N_SCC_CONN42_TAC ins =
  if ins then
    MP_TAC(SPECL [`conn:int64`; `out:int64`; `cc:num`; `wc:int32`;
      `hwm:int32`; `fl:byte`; S2N_SCC_W6; S2N_SCC_H6; `s42:armstate`]
      S2N_SCC_IO_REJOIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]
  else
    S2N_SCC_RESTATE_TAC `read (memory :> bytes(conn,4280)) s42`
     (list_mk_comb(`s2n_extension_send_io_gcc13_O2`,
        [`F`; `cc:num`; S2N_SCC_W6; S2N_SCC_H6; `fl:byte`]))
     (REWRITE_TAC[s2n_extension_send_io_gcc13_O2]);;

(* The regions of the extension types, for the call of the list of the leaf  *)

let S2N_SCC_TYS_TAC =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `tys:num->int64`)) (concl th) &&
       can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "nonoverlapping")) (concl th) &&
       not(can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "read")) (concl th))
    then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `ty = (tys:num->int64) j` THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;;

let S2N_SCC_LIST6_TAC =
  let th6 = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC]
              S2N_SCC_LIST6_CALL in
  let ilist = map (vsubst[`s42:armstate`,`s:armstate`])
     [`conn:int64`; `out:int64`; `ins:bool`; `n:num`; `arr:int64`;
      `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
      `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
      `b:num->bool`; `d:num->byte list`; `err:num->num`; `cc:num`;
      `av:byte`; `rcv:num`; `snt:num`; `bdata:int64`; `bsize:int32`;
      `rc:int32`; `fl:byte`; `val(hwm:int32)`; `val(wc:int32) + 3`;
      pre6; `val(wc:int32)`; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`] in
  MP_TAC(TWEAK_PC_OFFSET(SPECL ilist th6)) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; fst S2N_SCC_EXEC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC; S2N_SCC_TYS_TAC];
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC S2N_SCC_EXEC "s43" THEN
  W(fun (_,w) ->
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
        RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
    | _ ->
        REWRITE_TAC[ADD_CLAUSES] THEN
        (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
         (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
        (PRINT_GOAL_TAC THEN FAIL_TAC "S2N_SCC_LIST6_TAC: precondition"));;

(* The place of the stuffer: the facts for the parts of the connection       *)

let S2N_SCC_INS_TAC ins =
  if ins then
    FIRST_ASSUM(fun th ->
      if is_cond(concl th) && lhand(rator(concl th)) = `ins:bool`
      then ASSUME_TAC(SYM(REWRITE_RULE[EQT_INTRO(ASSUME `ins:bool`)] th))
      else NO_TAC) THEN
    SUBGOAL_THEN
     `nonoverlapping (word_add out (word 28):int64,9) (conn,1900) /\
      nonoverlapping (word_add out (word 28):int64,9)
                     (word_add conn (word 1909),2371)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `out:int64`)) THEN
      CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC]
  else
    FIRST_ASSUM(fun th ->
      if is_cond(concl th) && lhand(rator(concl th)) = `ins:bool`
      then ASSUME_TAC(REWRITE_RULE[EQF_INTRO(ASSUME `~ins`)] th)
      else NO_TAC);;

let S2N_SCC_ERR6_TAC ins =
  ASM_REWRITE_TAC[] THEN S2N_SCC_INS_TAC ins THEN ASM_REWRITE_TAC[] THEN
  S2N_SCC_MAIN_INIT_TAC
   (S2N_SCC_L6_S0_TAC THEN
    (if ins then S2N_SCC_PARTS_S0_TAC else ALL_TAC)) THEN
  S2N_SCC_RESERVE_TAC THEN S2N_SCC_AFTER_RESERVE_TAC THEN
  S2N_SCC_U24_FIRST_TAC THEN S2N_SCC_U24OK_FIRST_TAC THEN
  S2N_SCC_BYTES_FIRST_TAC THEN S2N_SCC_TO_LIST6_TAC THEN
  S2N_SCC_CONN42_TAC ins THEN S2N_SCC_LIST6_TAC THEN
  S2N_SCC_MAIN_RUN_TAC THEN S2N_SCC_MAIN_FINAL_TAC;;

let pre13 = `APPEND (APPEND (tls_uint 3 (LENGTH(c:byte list))) c)
                    (tls_extensions
                      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n))`;;

let S2N_SCC_FLAGS_SWAP = prove
 (`!es (fl:byte).
     (if ~(es:tls_exts = []) then word_and fl (word 251) else fl) =
     (if es = [] then fl else word_and fl (word 251))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_SCC_LEN13_ARITH_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND; LENGTH_TLS_UINT;
                              S2N_SCC_LENGTH2; LENGTH;
                              S2N_SCC_LENGTH_EXTS]) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_UINT; S2N_SCC_LENGTH2; LENGTH;
                  S2N_SCC_LENGTH_EXTS] THEN
  ASM_ARITH_TAC;;

let S2N_SCC_OK6_TAC ins =
  ASM_REWRITE_TAC[S2N_SCC_FLAGS_SWAP] THEN
  SUBGOAL_THEN
   `val(wc:int32) + 6 + LENGTH(c:byte list) +
    LENGTH(tls_extensions
            (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)) =
    (val wc + 3) +
    LENGTH(APPEND (APPEND (tls_uint 3 (LENGTH c)) c)
                  (tls_extensions
                    (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_UINT] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_SCC_VEC_CURSOR] THEN REWRITE_TAC[LENGTH_TLS_VECTOR] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_SCC_LIST_FITS o
    check (fun th -> is_eq(concl th) && rand(concl th) = `NONE:num option` &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_scc_list_error_gcc13_O2")) (concl th))) THEN
  MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
    `b:num->bool`; `d:num->byte list`; `av:byte`; `rcv:num`; `n:num`]
    S2N_SCC_ROOM_BOUND) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(val(wc:int32) + 3) + LENGTH(APPEND (APPEND (tls_uint 3
       (LENGTH(c:byte list))) c)
      (tls_extensions (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)))
    <= val(bsize:int32) /\
    (val bsize < (val wc + 3) +
       LENGTH(APPEND (APPEND (tls_uint 3 (LENGTH c)) c)
         (tls_extensions (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)))
       + s2n_scc_room_gcc13_O2 T t ==> ~bit 1 (fl:byte))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [S2N_SCC_LEN13_ARITH_TAC;
      DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_scc_room_gcc13_O2")) (concl th))) THEN
      S2N_SCC_LEN13_ARITH_TAC];
    ALL_TAC] THEN
  S2N_SCC_INS_TAC ins THEN ASM_REWRITE_TAC[] THEN
  S2N_SCC_MAIN_INIT_TAC
   (S2N_SCC_L6_S0_TAC THEN
    (if ins then S2N_SCC_PARTS_S0_TAC else ALL_TAC)) THEN
  S2N_SCC_RESERVE_TAC THEN S2N_SCC_AFTER_RESERVE_TAC THEN
  S2N_SCC_U24_FIRST_TAC THEN S2N_SCC_U24OK_FIRST_TAC THEN
  S2N_SCC_BYTES_FIRST_TAC THEN S2N_SCC_TO_LIST6_TAC THEN
  S2N_SCC_CONN42_TAC ins THEN S2N_SCC_LIST6_TAC THEN
  ARM_STEPS_TAC S2N_SCC_EXEC (44--45) THEN
  S2N_SCC_LOOP_CALL_TAC (EQT_INTRO(ASSUME `33 < val(av:byte)`))
   `s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n`
   `if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n = [] then fl
    else word_and fl (word 251):byte` pre13 46;;

(* ------------------------------------------------------------------------- *)
(* The main theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_SEND_CERT_CHAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SEND_CERT_CHAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `chk:int64`; `ins:bool`;
    `cch:int64`; `chain:(int64#byte list)list`; `cdata:int64->int64`;
    `n:num`; `arr:int64`; `tys:num->int64`; `iana:num->int16`;
    `resp:num->byte`; `minv:num->int16`; `sendf:num->int64`;
    `shouldf:num->int64`; `b:num->bool`; `d:num->byte list`;
    `err:num->num`; `cc:num`; `av:byte`; `rcv:num`; `snt:num`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if is_comb(concl th) &&
      fst(strip_comb(concl th)) = `tls_get_addr_contract`
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN

  (*** The NULL tests ***)

  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SCC_NULL_PATH_TAC; S2N_SCC_VAL0_TAC `conn:int64`] THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SCC_NULL_PATH_TAC; S2N_SCC_VAL0_TAC `out:int64`] THEN
  ASM_CASES_TAC `chk:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SCC_NULL_PATH_TAC; S2N_SCC_VAL0_TAC `chk:int64`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(chk:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `cch:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SCC_NULL_PATH_TAC; S2N_SCC_VAL0_TAC `cch:int64`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(cch:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `chain:(int64#byte list)list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `h:int64#byte list`
     (X_CHOOSE_THEN `t:(int64#byte list)list` SUBST_ALL_TAC))) THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL] THENL [S2N_SCC_NULL_PATH_TAC; ALL_TAC] THEN

  (*** The first certificate (p,c) and the rest t of the chain ***)

  MP_TAC(ISPEC `h:int64#byte list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int64`
   (X_CHOOSE_THEN `c:byte list` SUBST_ALL_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_conj(lhand(concl th)) &&
    can (find_term ((=) `conn:int64`)) (lhand(concl th)))) THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL] THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_scc_error_gcc13_O2; S2N_SCC_LIST_FIRST] THEN
  S2N_SCC_SP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_scc_room_gcc13_O2]) THEN
  S2N_SCC_ROOM0_TAC THEN

  (*** No room for the reservation ***)

  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 3` THENL
   [ASM_REWRITE_TAC[] THEN S2N_SCC_MAIN_INIT_TAC ALL_TAC THEN
    S2N_SCC_RESERVE_TAC THEN S2N_SCC_MAIN_RUN_TAC THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  S2N_SCC_FIRST_FACTS_TAC THEN

  (*** The length of the first certificate does not fit in 3 bytes ***)

  ASM_CASES_TAC `2 EXP 24 <= LENGTH(c:byte list)` THENL
   [ASM_REWRITE_TAC[] THEN S2N_SCC_MAIN_INIT_TAC ALL_TAC THEN
    S2N_SCC_RESERVE_TAC THEN S2N_SCC_AFTER_RESERVE_TAC THEN
    S2N_SCC_U24_FIRST_TAC THEN S2N_SCC_MAIN_RUN_TAC THEN
    S2N_SCC_MAIN_FINAL_TAC;
    ALL_TAC] THEN

  (*** No room for its length ***)

  ASM_CASES_TAC
   `val(bsize:int32) < (val(wc:int32) + 3) + LENGTH([]:byte list) + 3`
  THENL
   [SUBGOAL_THEN `val(bsize:int32) < val(wc:int32) + 6 + LENGTH(c:byte list)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `val(bsize:int32) < (val(wc:int32) + 3) + LENGTH([]:byte list) + 3`
      THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN S2N_SCC_MAIN_INIT_TAC ALL_TAC THEN
    S2N_SCC_RESERVE_TAC THEN S2N_SCC_AFTER_RESERVE_TAC THEN
    S2N_SCC_U24_FIRST_TAC THEN S2N_SCC_MAIN_RUN_TAC THEN
    S2N_SCC_MAIN_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(wc:int32) + 3) + LENGTH(tls_uint 3 (LENGTH(c:byte list))) <=
    val(bsize:int32) /\
    (val bsize < (val wc + 3) + LENGTH(tls_uint 3 (LENGTH c)) + LENGTH c
     ==> ~bit 1 (fl:byte))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [S2N_SCC_LEN_ARITH_TAC; S2N_SCC_ROOM_TAC]; ALL_TAC] THEN

  (*** No room for its bytes ***)

  ASM_CASES_TAC
   `val(bsize:int32) < (val(wc:int32) + 3) +
      LENGTH(tls_uint 3 (LENGTH(c:byte list))) + LENGTH c`
  THENL
   [SUBGOAL_THEN `val(bsize:int32) < val(wc:int32) + 6 + LENGTH(c:byte list)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `val(bsize:int32) < (val(wc:int32) + 3) +
          LENGTH(tls_uint 3 (LENGTH(c:byte list))) + LENGTH c`
      THEN REWRITE_TAC[LENGTH_TLS_UINT] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN S2N_SCC_NOGROW_TAC THEN
    S2N_SCC_MAIN_INIT_TAC ALL_TAC THEN S2N_SCC_RESERVE_TAC THEN
    S2N_SCC_AFTER_RESERVE_TAC THEN S2N_SCC_U24_FIRST_TAC THEN
    S2N_SCC_U24OK_FIRST_TAC THEN S2N_SCC_BYTES_FIRST_TAC THEN
    S2N_SCC_MAIN_RUN_TAC THEN S2N_SCC_MAIN_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + 6 + LENGTH(c:byte list))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(val(bsize:int32) < (val(wc:int32) + 3) +
         LENGTH(tls_uint 3 (LENGTH(c:byte list))) + LENGTH c)`
    THEN REWRITE_TAC[LENGTH_TLS_UINT] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN

  (*** TLS 1.2 and below: the loop over the rest of the chain ***)

  ASM_CASES_TAC `33 < val(av:byte)` THENL [ALL_TAC; S2N_SCC_TLS12_TAC] THEN

  (*** TLS 1.3: the extensions of the leaf, then the loop ***)

  S2N_SCC_TLS13_HYPS_TAC THEN
  SUBGOAL_THEN
   `val(wc:int32) + 6 + LENGTH(c:byte list) =
    (val wc + 3) + LENGTH(APPEND (tls_uint 3 (LENGTH c)) c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_UINT] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `s2n_scc_list_error_gcc13_O2 iana resp minv b d err av rcv n
     (val(bsize:int32))
     ((val(wc:int32) + 3) + LENGTH(APPEND (tls_uint 3 (LENGTH(c:byte list)))
                                          c)) = NONE` THENL
   [ASM_CASES_TAC `ins:bool` THENL
     [S2N_SCC_OK6_TAC true; S2N_SCC_OK6_TAC false];
    ASM_CASES_TAC `ins:bool` THENL
     [S2N_SCC_ERR6_TAC true; S2N_SCC_ERR6_TAC false]]);;
