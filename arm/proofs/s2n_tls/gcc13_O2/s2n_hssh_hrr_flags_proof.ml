(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hssh_hrr_flags_spec.ml: the statement of      *)
(* s2n_server_hello_retry_send_spec.ml with the flags-bearing send contract  *)
(* of the callbacks of the list (s2n_hrrf_send_contract_gcc13_O2, the        *)
(* key-carrying contract of s2n_hssh_kx_spec.ml with the trivial relation)   *)
(* and, in the outcome of the success, the flags byte of the stuffer         *)
(* handshake.io after the handler: the byte before it, if the list of        *)
(* extensions written is empty, and the byte with the bit of a tainted       *)
(* stuffer (bit 2) cleared otherwise.                                        *)
(*                                                                           *)
(* It is the proof of S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_ *)
(* CORRECT of s2n_server_hello_retry_send_proof.ml (its helpers are copied   *)
(* here with the prefix S2N_HRRF_ and s2n_hrrf_), with two changes. The      *)
(* extensions are written with the theorem of s2n_server_extensions_send     *)
(* with the key-carrying contracts (s2n_server_extensions_send_jgen_spec.ml) *)
(* for the relation J that is trivial, and the outcome of that theorem       *)
(* gives the flags byte of handshake.io after the list. The facts about the  *)
(* byte (it is the one at s2n_connection__handshake__io__growable, at the    *)
(* offset 1908 of the connection) are carried as the other fields of the     *)
(* stuffer: the callees before the list (the copy of the random, the fields  *)
(* of the ServerHello) and the transcript after it have frames that do not   *)
(* contain it.                                                               *)
(*                                                                           *)
(* The constant data of the list (quantified facts) are carried to the call  *)
(* of s2n_server_extensions_send as the predicate s2n_hrrf_data_gcc13_O2 of  *)
(* the state, which the frame of the path up to the call preserves (as in    *)
(* s2n_server_hello_send_proof.ml); the handshake hashes, a predicate of the *)
(* state, are carried to the call of the transcript as the bytes of their    *)
(* struct, which determine it (S2N_HRRF_HASHES_BYTES).                       *)
(*                                                                           *)
(* The version on the theorems of the callees (CALLEES, at the end) follows  *)
(* from the theorem with the lemmas of the proof files of                    *)
(* s2n_tls13_keys_from_conn, s2n_tls13_keys_free and                         *)
(* s2n_handshake_reset_hash_state for the contracts of those functions.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_hrr_flags_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_send_jgen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HRRF_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_hello_retry_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas (as in s2n_server_hello_send_proof.ml): the bytes of a list as two *)
(* parts, addresses that are not NULL, the length of a ServerHello, and the  *)
(* end of a path with the values of the variables abbreviated for the frame. *)
(* ------------------------------------------------------------------------- *)

let S2N_HRRF_APPEND = prove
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

let S2N_HRRF_PC_NONZERO = prove
 (`!pc k. aligned 4096 (word pc:int64) /\ ~(k MOD 4096 = 0)
          ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[aligned; GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64] THEN
  REWRITE_TAC[DIVIDES_MOD] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `\n. n MOD 4096`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. (n MOD 2 EXP 64) MOD 4096 = n MOD 4096`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
    REWRITE_TAC[ARITH_RULE `4096 = 2 EXP 12`; MOD_MOD_EXP_MIN] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `pc:num`)) (concl th))) THEN
  REWRITE_TAC[ARITH_RULE `4096 = 2 EXP 12`; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; MOD_MOD_REFL] THEN ASM_REWRITE_TAC[]);;

let S2N_HRRF_FIELD_NONZERO = prove
 (`!(a:int64) k n. ~(val a = 0) /\ val a + n <= 2 EXP 64 /\ k < n
                   ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN
   `k MOD 2 EXP 64 = k /\ (val(a:int64) + k) MOD 2 EXP 64 = val a + k`
  (fun th -> REWRITE_TAC[th]) THEN
  TRY(CONJ_TAC THEN MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC);;

let S2N_HRRF_BYTELIST_LENGTH = prove
 (`!(a:int64) k s. LENGTH(read (memory :> bytelist(a,k)) s) = k`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_HRRF_TLS_U16_NUM = prove
 (`!l:byte list. LENGTH l = 2 ==> tls_u16 (word(tls_num l)) = l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_u16] THEN
  SUBGOAL_THEN `val(word(tls_num l):int16) = tls_num l` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `l:byte list` TLS_NUM_BOUND) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[TLS_UINT_TLS_NUM]]);;

let S2N_HRRF_LENGTH_SH = prove
 (`!v r s c m e.
     LENGTH r = 32
     ==> LENGTH(tls_server_hello (ServerHello v r s c m e)) =
         38 + LENGTH s + LENGTH(tls_option tls_extensions e)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_server_hello; ITLIST; APPEND_NIL; LENGTH_APPEND;
              LENGTH_TLS_U16; LENGTH_TLS_VECTOR; LENGTH] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_HRRF_MAX2 = prove
 (`!h a x. MAX (MAX h a) (a + x) = MAX h (a + x)`,
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

(* The end of a path: the values of 32-bit and 8-bit variables named, so     *)
(* that the arithmetic of the frame sees them as atoms                       *)

let S2N_HRRF_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32` || ty = `:byte`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_HRRF_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN S2N_HRRF_ABBREV_VALS_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* The theorem of s2n_ensure_memmove_trace for 32 bytes, and the random of   *)
(* a HelloRetryRequest as bytes                                              *)

let S2N_HRRF_MEMMOVE32 =
  let th = SPECL [`dst:int64`; `src:int64`; `word 32:int64`]
            S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vth = WORD_REDUCE_CONV `val(word 32:int64)` in
  GENL [`dst:int64`; `src:int64`] (REWRITE_RULE[vth] th);;

let S2N_HRRF_HRR_LENGTH =
  (REWRITE_CONV[tls_hello_retry_request_random] THENC LENGTH_CONV)
  `LENGTH tls_hello_retry_request_random`;;

(* The bitmap of 3 bytes from a store of 2 bytes and a store of 1 byte, and  *)
(* the flags cleared                                                         *)

let S2N_HRRF_BYTES3 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word 0 /\
     read (memory :> bytes8(word_add a (word 2))) s = word 0
     ==> read (memory :> bytes(a,3)) s = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `3 = 2 + 1`; READ_COMPONENT_COMPOSE;
              READ_BYTES_COMBINE] THEN
  REWRITE_TAC[bytes16; bytes8; READ_COMPONENT_COMPOSE; asword; through;
              read] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_16; DIMINDEX_8] THEN
  SIMP_TAC[READ_BYTES_BOUND; ARITH_RULE `2 EXP 16 = 2 EXP (8 * 2)`;
           ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`; MOD_LT] THEN
  ARITH_TAC);;

let S2N_HRRF_AND254 = prove
 (`!x:byte. word_zx(word_and (word_zx x:int32) (word 4294967294)):byte =
            word_and x (word 254) /\
            word_zx(word_and (word_zx x:int32) (word 4294967279)):byte =
            word_and x (word 239)`,
  GEN_TAC THEN CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_HRRF_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_HRRF_ZX_CONV =
  SIMP_CONV[S2N_HRRF_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_HRRF_FLAGS_TAC =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c &&
       (can (find_term ((=) `word_add conn (word 2056):int64`)) (lhand c) ||
        can (find_term ((=) `word_add conn (word 3586):int64`)) (lhand c)) &&
       not (is_var(rand c))
    then CONV_RULE(RAND_CONV S2N_HRRF_ZX_CONV THENC
                   REWRITE_CONV[S2N_HRRF_AND254]) th
    else th);;

(* ------------------------------------------------------------------------- *)
(* The handshake hashes, a predicate of the state, are determined by the     *)
(* bytes of their struct: reads inside a region from its bytes.              *)
(* ------------------------------------------------------------------------- *)

let S2N_HRRF_SUBREAD = prove
 (`!(a:int64) n k m s s'.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
     k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s' =
         read (memory :> bytes(word_add a (word k),m)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s:armstate. read (memory :> bytes(word_add a (word k),m)) s =
                 (read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD
                 2 EXP (8 * m)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_HRRF_SUBREADS = prove
 (`!(a:int64) n s s'.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> (!k. k + 8 <= n
              ==> read (memory :> bytes64(word_add a (word k))) s' =
                  read (memory :> bytes64(word_add a (word k))) s) /\
         (!k. k + 4 <= n
              ==> read (memory :> bytes32(word_add a (word k))) s' =
                  read (memory :> bytes32(word_add a (word k))) s) /\
         (!k. k + 1 <= n
              ==> read (memory :> bytes8(word_add a (word k))) s' =
                  read (memory :> bytes8(word_add a (word k))) s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k m. k + m <= n
          ==> read (memory :> bytes(word_add a (word k),m)) s' =
              read (memory :> bytes(word_add (a:int64) (word k),m)) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HRRF_SUBREAD THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HRRF_HASHES_BYTES = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s s'.
     read (memory :> bytes(hs,s2n_handshake_hashes_size)) s' =
     read (memory :> bytes(hs,s2n_handshake_hashes_size)) s /\
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP S2N_HRRF_SUBREADS) MP_TAC) THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_SIMP_TAC[ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The constant data of the list of extension types as a predicate of the    *)
(* state (a1 and a2 are the addresses of the pointer to the array and of the *)
(* count in its entry), with the table of the ids, and its preservation by   *)
(* the frame of the path up to the call of s2n_server_extensions_send (the   *)
(* simulation drops these quantified facts at the first store), as in        *)
(* s2n_server_hello_send_proof.ml.                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_hrrf_data_gcc13_O2 = new_definition
 `s2n_hrrf_data_gcc13_O2 (pc:num) (a1:int64) (a2:int64) (arr:int64) (n:num)
     (tys:num->int64) (iana:num->int16) (resp:num->byte) (minv:num->int16)
     (sendf:num->int64) (shouldf:num->int64) (s:armstate) <=>
    read (memory :> bytes64 a1) s = arr /\
    read (memory :> bytes8 a2) s = word n /\
    (!i. i < 60
         ==> read (memory :> bytes8
                    (word(pc + data_s2n_extension_ianas_to_ids + i))) s =
             word(s2n_extension_id_gcc13_O2(word i))) /\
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

let s2n_hrrf_frame_gcc13_O2 = new_definition
 `s2n_hrrf_frame_gcc13_O2 (stackpointer:int64) (conn:int64) (bdata:int64)
                          (bsize:int32) (wc:int32) (tlsb:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65776),65776);
              memory :> bytes(word_add conn (word 1506),32);
              memory :> bytes(word_add bdata (word(val wc)),
                              val bsize - val wc);
              memory :> bytes(word_add conn (word 1896),13);
              memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_HRRF_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_HRRF_DATA_PRESERVED = prove
 (`!pc a1 a2 arr n tys iana resp minv sendf shouldf stackpointer conn bdata
    bsize wc tlsb.
     val wc <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (a1,8))
         [word_sub stackpointer (word 65776),65776; conn,s2n_connection_size;
          bdata,val bsize; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (a2,1))
         [word_sub stackpointer (word 65776),65776; conn,s2n_connection_size;
          bdata,val bsize; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         [word_sub stackpointer (word 65776),65776; conn,s2n_connection_size;
          bdata,val bsize; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 65776),65776; conn,s2n_connection_size;
          bdata,val bsize; tlsb,libs2n_tls_size] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 65776),65776;
                conn,s2n_connection_size; bdata,val bsize;
                tlsb,libs2n_tls_size])
     ==> !s s'.
           s2n_hrrf_data_gcc13_O2 pc a1 a2 arr n tys iana resp minv sendf
            shouldf s /\
           s2n_hrrf_frame_gcc13_O2 stackpointer conn bdata bsize wc tlsb s s'
           ==> s2n_hrrf_data_gcc13_O2 pc a1 a2 arr n tys iana resp minv sendf
                shouldf s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[s2n_hrrf_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_hrrf_data_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_HRRF_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    S2N_HRRF_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN S2N_HRRF_READ_FRAME_TAC THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `t = (tys:num->int64) j` THEN
    S2N_HRRF_READ_FRAME_TAC THEN EXPAND_TAC "t" THEN ASM_SIMP_TAC[]]);;

(* The list chosen is 1, 2 or 3, the preservation of its data from the       *)
(* nonoverlapping facts, and the data at a state from the data at s0 and the *)
(* frame so far                                                              *)

let S2N_HRRF_LIST123 = prove
 (`!sm hs12 htype mn av.
     s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av = 1 \/
     s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av = 2 \/
     s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av = 3`,
  REWRITE_TAC[s2n_server_extensions_list_gcc13_O2] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HRRF_PRESERVE_DATA_TAC =
  MP_TAC(SPECL [`pc:num`;
    `word(pc + data_extension_lists +
          s2n_extension_type_list_size *
          s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av +
          s2n_extension_type_list__extension_types):int64`;
    `word(pc + data_extension_lists +
          s2n_extension_type_list_size *
          s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av +
          s2n_extension_type_list__count):int64`;
    `arr:int64`; `n:num`; `tys:num->int64`; `iana:num->int16`;
    `resp:num->byte`; `minv:num->int16`; `sendf:num->int64`;
    `shouldf:num->int64`; `stackpointer:int64`; `conn:int64`;
    `bdata:int64`; `bsize:int32`; `wc:int32`;
    `tlsb:int64`] S2N_HRRF_DATA_PRESERVED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    FIRST
     [TRANS_TAC LE_TRANS `val(hwm:int32)` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      W(fun (asl,w) ->
        if can (find_term (fun t -> is_const t &&
                  fst(dest_const t) = "s2n_server_extensions_list_gcc13_O2"))
               w
        then MP_TAC(SPECL [`sm:int32`; `hs12:num`; `htype:int32`;
                           `mn:int32`; `av:byte`] S2N_HRRF_LIST123) THEN
             STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
             CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN NONOVERLAPPING_TAC
        else NO_TAC);
      W(fun (asl,w) ->
        if is_forall w then
          X_GEN_TAC `j:num` THEN DISCH_TAC THEN
          REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
            is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "nonoverlapping")) (concl th) &&
            can (find_term ((=) `tys:num->int64`)) (concl th)))) THEN
          ASM_REWRITE_TAC[ALL] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]
        else NO_TAC);
      NONOVERLAPPING_TAC];
    DISCH_TAC];;

let S2N_HRRF_DATA_TM =
 `s2n_hrrf_data_gcc13_O2 pc
   (word(pc + data_extension_lists +
         s2n_extension_type_list_size *
         s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av +
         s2n_extension_type_list__extension_types))
   (word(pc + data_extension_lists +
         s2n_extension_type_list_size *
         s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av +
         s2n_extension_type_list__count))
   arr n tys iana resp minv sendf shouldf`;;

let S2N_HRRF_DATA_AT_TAC s =
  let dt = mk_comb(S2N_HRRF_DATA_TM,s) in
  SUBGOAL_THEN dt ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "s2n_hrrf_frame_gcc13_O2")) (concl th))) THEN
    EXISTS_TAC `s0:armstate` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[s2n_hrrf_frame_gcc13_O2;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      S2N_HRRF_ABBREV_VALS_TAC THEN S2N_MONOTONE_MAYCHANGE_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_server_extensions_send for the stuffer handshake.io,   *)
(* the identity decoder of AWS-LC's region and the allocator that owns no    *)
(* memory: the key-carrying theorem of s2n_server_extensions_send_jgen_spec  *)
(* .ml for the trivial relation J, a plain theorem whose frame has no owned  *)
(* regions, without the chained relation s2n_elsj_gcc13_O2 of its outcome    *)
(* (nothing here needs it); it gives the flags byte of the stuffer after the *)
(* list.                                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_hrrf_drop_elsj q =
  let is_elsj a =
    try fst(dest_const(fst(strip_comb a))) = "s2n_elsj_gcc13_O2"
    with Failure _ -> false in
  let rec del tm =
    match tm with
      Comb(Comb(Const("/\\",_),a),b) ->
        if is_elsj a then del b else mk_conj(del a,del b)
    | Comb(Const("?",_),Abs(v,bd)) -> mk_exists(v,del bd)
    | Comb(Comb(Const("\\/",_),a),b) -> mk_disj(del a,del b)
    | Abs(v,bd) -> mk_abs(v,del bd)
    | _ -> tm in
  del q;;

let S2N_HRRF_SXS =
  let th = ISPECL
   [`conn:int64`; `word_add conn (word 1872):int64`; `T`; `sm:int32`;
    `htype:int32`; `mn:int32`; `hs12:num`; `n:num`; `arr:int64`;
    `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
    `b:num->bool`; `PS:num->num->bool`; `l:num->num`;
    `D:num->byte list->bool`;
    `\(j:num) (d:byte list) (kx:num) (kx':num) (m:num) (m':num). T`;
    `s2n_shrs_conn_gcc13_O2 cc`;
    `s2n_extension_send_bytes_gcc13_O2 cc 592 440`; `av:byte`; `rcv:num`;
    `snt:num`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wcx:int32`;
    `hwmx:int32`; `fl:byte`; `0`; `[]:(int64#num)list`;
    `\b:int64#num. 0`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`; `xl:num`;
    `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `\m:num. m`; `m:num`;
    `[]:(int64#num)list`; `16`; `\(h:num) (s:armstate). T`;
    `\h:num. []:(int64#num)list`; `\(h:num) (n:num). word 0:int64,h`;
    `\(h:num) (p:int64). h`]
   S2N_SERVER_EXTENSIONS_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th' = REWRITE_RULE[S2N_SHRS_NO_ALLOCATOR; ALL; ALLPAIRS; MAP; MEM;
                         CONJUNCT1 MAYCHANGE; SEQ_ID; UNWIND_THM1] th in
  let hyp,ens = dest_imp (concl th') in
  let q = rand(rator ens) in
  let q' = s2n_hrrf_drop_elsj q in
  let sv = `s:armstate` in
  let imp = prove
   (mk_forall(sv,mk_imp(mk_comb(q,sv),mk_comb(q',sv))),
    GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           DISJ1_TAC THEN EXISTS_TAC `d:num->byte list` THEN
           ASM_REWRITE_TAC[] THEN NO_TAC]) in
  let th'' = DISCH hyp
    (MATCH_MP ENSURES_POSTCONDITION_THM (CONJ imp (UNDISCH th'))) in
  GENL [`wcx:int32`; `hwmx:int32`; `returnaddress:int64`;
        `stackpointer:int64`] th'';;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_server_hello_retry_recreate_transcript with its stack  *)
(* window of sk + 880 bytes widened to 65744 bytes (the window of            *)
(* s2n_server_extensions_send), so that the facts about the frames have      *)
(* constant sizes; the cipher suite read at offset 0 of the secure.          *)
(* ------------------------------------------------------------------------- *)

(* The required hash algorithms (bytes 1921 to 1926 of the connection) as    *)
(* six facts                                                                 *)

let S2N_HRRF_RQ_CONV =
  REWRITE_CONV[ALL] THENC
  REWRITE_CONV (map (fun k -> NUM_ADD_CONV (mk_binop `(+):num->num->num`
                                `1920` (mk_small_numeral k))) (1--6));;

let S2N_HRRF_TRANSCRIPT =
  let th =
  S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  in
  let vs,body = strip_forall(concl th) in
  let hyp,ens = dest_imp body in
  let small = `word_sub stackpointer (word(sk + 880)):int64,sk + 880`
  and big = `word_sub stackpointer (word 65744):int64,65744` in
  let sub t = subst [big,small] t in
  let hyp' = mk_conj(`sk + 880 <= 65744 /\ 65744 <= val(stackpointer:int64)`,
                     sub hyp) in
  let fr = rand ens in
  let nov0 =
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `word_sub stackpointer (word 65744):int64,65744` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
     (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[] THEN
      NO_TAC)) in
  let nov = nov0 ORELSE (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN nov0)
  and case t =
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = t)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC in
  let th' = prove
   (list_mk_forall(vs,mk_imp(hyp',sub ens)),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `contained (word_sub stackpointer (word(sk + 880)):int64,sk + 880)
                (word_sub stackpointer (word 65744),65744)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `word_sub stackpointer (word(sk + 880)):int64 =
        word_add (word_sub stackpointer (word 65744))
                 (word(65744 - (sk + 880)))`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
      REWRITE_TAC[contained] THEN CONTAINED_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC fr THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE] THEN
      REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THEN
             TRY(MATCH_ACCEPT_TAC SUBSUMED_REFL)) THEN
      MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
      MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
      REWRITE_TAC[GSYM contained] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC th THEN EXISTS_TAC `HL:num->num` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN REWRITE_TAC[ALL] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY nov THEN
    case `~(conn:int64 = word 0)` THEN
    REPEAT CONJ_TAC THEN TRY nov THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    case `~(hs:int64 = word 0)` THEN
    REPEAT CONJ_TAC THEN TRY nov THEN FIRST_ASSUM ACCEPT_TAC) in
  let th'' = REWRITE_RULE[WORD_ADD_0] th' in
  GENL vs (CONV_RULE (RAND_CONV(RATOR_CONV(RATOR_CONV(RAND_CONV
             S2N_HRRF_RQ_CONV)))) (SPECL vs th''));;

(* ------------------------------------------------------------------------- *)
(* The connection at the call of s2n_server_extensions_send: its parts below *)
(* the server random, between it and the fields of handshake.io and above    *)
(* those, from its bytes cc at the start, the random and the fields.         *)
(* ------------------------------------------------------------------------- *)

let S2N_HRRF_READ_PART = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_extension_send_bytes_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_HRRF_VAL_BYTES = prove
 (`(!(a:int64) s. val(read (memory :> bytes32 a) s) =
                  read (memory :> bytes(a,4)) s) /\
   (!(a:int64) s. val(read (memory :> bytes8 a) s) =
                  read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; BYTES8_WBYTES;
              VAL_READ_WBYTES; DIMINDEX_32; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HRRF_FIELDS9 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,9)) s =
     val(read (memory :> bytes32 a) s) +
     2 EXP 32 * val(read (memory :> bytes32(word_add a (word 4))) s) +
     2 EXP 64 * val(read (memory :> bytes8(word_add a (word 8))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HRRF_VAL_BYTES] THEN
  REWRITE_TAC[ARITH_RULE `9 = 4 + 4 + 1`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let S2N_HRRF_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_extension_send_bytes_gcc13_O2 y p (k + m) =
     s2n_extension_send_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_extension_send_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; LEFT_ADD_DISTRIB;
              EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_HRRF_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_extension_send_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_extension_send_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1;
           MOD_LT]);;

let S2N_HRRF_PUT_BOUND = prove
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

let S2N_HRRF_CONN_JOIN = prove
 (`!(conn:int64) y s.
     y < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,1506)) s =
     s2n_extension_send_bytes_gcc13_O2 y 0 1506 /\
     read (memory :> bytes(word_add conn (word 1506),32)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1506 32 /\
     read (memory :> bytes(word_add conn (word 1538),362)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1538 362 /\
     read (memory :> bytes(word_add conn (word 1900),9)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1900 9 /\
     read (memory :> bytes(word_add conn (word 1909),2371)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1909 2371
     ==> read (memory :> bytes(conn,4280)) s = y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
   [GSYM(MATCH_MP S2N_HRRF_BYTES_ALL th)]) THEN
  REWRITE_TAC[ARITH_RULE `4280 = 1506 + 32 + 362 + 9 + 2371`] THEN
  REWRITE_TAC[S2N_HRRF_BYTES_SPLIT] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HRRF_BYTES_CONV =
  SIMP_CONV[S2N_EXTENSION_SEND_IO_BYTES; S2N_EXTENSION_SEND_PUT_BYTES;
            s2n_shrs_conn_gcc13_O2; ARITH];;

let S2N_HRRF_FIELDS_BOUND = prove
 (`!(w:int32) (h:int32) (f:byte).
     val w + 2 EXP 32 * val h + 2 EXP 64 * val f < 2 EXP (8 * 9)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND))
   [`w:int32`; `h:int32`; `f:byte`] THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

(* The kex_params put back into the bytes of the connection (as              *)
(* s2n_esg_conn_gcc13_O2 does) change nothing                                *)

let S2N_HRRF_PUT_SAME = prove
 (`!x k l. s2n_extension_send_put_gcc13_O2 x k l
             (s2n_extension_send_bytes_gcc13_O2 x k l) = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_put_gcc13_O2;
              s2n_extension_send_bytes_gcc13_O2; MOD_MOD_REFL] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; GSYM DIV_DIV] THEN
  REWRITE_TAC[GSYM MULT_ASSOC; GSYM ADD_ASSOC; GSYM LEFT_ADD_DISTRIB] THEN
  REWRITE_TAC[ONCE_REWRITE_RULE[ADD_SYM] (CONJUNCT2 DIVISION_SIMP)] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[DIVISION_SIMP]);;

let S2N_HRRF_ESG_CONN = prove
 (`!cc (w:int32) (h:int32) (f:byte).
     s2n_esg_conn_gcc13_O2 T (s2n_shrs_conn_gcc13_O2 cc)
      (s2n_extension_send_bytes_gcc13_O2 cc 592 440) w h f =
     s2n_extension_send_io_gcc13_O2 T
      (s2n_shrs_conn_gcc13_O2 cc) w h f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_esg_conn_gcc13_O2] THEN
  SUBGOAL_THEN
   `s2n_extension_send_bytes_gcc13_O2 cc 592 440 =
    s2n_extension_send_bytes_gcc13_O2
     (s2n_shrs_conn_gcc13_O2 cc) 592 440`
  SUBST1_TAC THENL
   [REWRITE_TAC[s2n_shrs_conn_gcc13_O2] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(CONJUNCT1 S2N_EXTENSION_SEND_PUT_BYTES) THEN ARITH_TAC;
    REWRITE_TAC[S2N_HRRF_PUT_SAME]]);;

let S2N_HRRF_IO_FIELDS = prove
 (`!x (w:int32) (h:int32) (f:byte).
     s2n_extension_send_bytes_gcc13_O2
      (s2n_extension_send_io_gcc13_O2 T x w h f) 1900 9 =
     val w + 2 EXP 32 * val h + 2 EXP 64 * val f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_io_gcc13_O2;
              S2N_EXTENSION_SEND_PUT_BYTES] THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[S2N_HRRF_FIELDS_BOUND]);;

let S2N_HRRF_IO_RANDOM = prove
 (`!x (w:int32) (h:int32) (f:byte).
     s2n_extension_send_bytes_gcc13_O2
      (s2n_extension_send_io_gcc13_O2 T (s2n_shrs_conn_gcc13_O2 x) w h f)
      1506 32 =
     num_of_bytelist tls_hello_retry_request_random MOD 2 EXP (8 * 32)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[S2N_EXTENSION_SEND_IO_BYTES; ARITH_RULE `1506 + 32 <= 1900`] THEN
  REWRITE_TAC[s2n_shrs_conn_gcc13_O2; S2N_EXTENSION_SEND_PUT_BYTES]);;

let S2N_HRRF_RANDOM_PART = prove
 (`!(a:int64) r s.
     read (memory :> bytelist(a,32)) s = r
     ==> read (memory :> bytes(a,32)) s =
         num_of_bytelist r MOD 2 EXP (8 * 32)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD_LEN]);;

let S2N_HRRF_Y =
 `s2n_extension_send_io_gcc13_O2 T (s2n_shrs_conn_gcc13_O2 cc)
   (word(val(wc:int32) + 38 + val(sidlen:byte)))
   (word(MAX (val(hwm:int32)) (val wc + 38 + val sidlen))) (fl:byte)`;;

let S2N_HRRF_JOIN_TAC s =
  let g = mk_eq(mk_comb(`read (memory :> bytes(conn:int64,4280))`,s),
                S2N_HRRF_Y) in
  let part = CONV_TAC(RAND_CONV S2N_HRRF_BYTES_CONV) THEN ASM_REWRITE_TAC[] in
  SUBGOAL_THEN g ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HRRF_CONN_JOIN THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[s2n_extension_send_io_gcc13_O2; s2n_shrs_conn_gcc13_O2] THEN
      MATCH_MP_TAC S2N_HRRF_PUT_BOUND THEN
      CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_HRRF_PUT_BOUND THEN
      CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[];
      part;
      REWRITE_TAC[S2N_HRRF_IO_RANDOM] THEN
      MATCH_MP_TAC S2N_HRRF_RANDOM_PART THEN ASM_REWRITE_TAC[];
      part;
      REWRITE_TAC[S2N_HRRF_IO_FIELDS; S2N_HRRF_FIELDS9] THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[];
      part];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* After the call of s2n_server_extensions_send: the extensions written fit  *)
(* in the stuffer (so that their bytes are kept by the later calls), as in   *)
(* s2n_server_hello_send_proof.ml.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HRRF_LENGTH_EXTENSION = prove
 (`!t d. LENGTH(tls_extension(t,d)) = 4 + LENGTH d`,
  REWRITE_TAC[tls_extension; LENGTH_APPEND; LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_HRRF_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) l1 l2.
     tls_list e (APPEND l1 l2) = APPEND (tls_list e l1) (tls_list e l2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_HRRF_BYTES_SUC = prove
 (`!iana resp minv b d av rcv i.
     tls_list tls_extension
      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i)) =
     APPEND (tls_list tls_extension
              (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i))
            (if s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv
             then tls_extension(iana i,d i) else [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; S2N_HRRF_TLS_LIST_APPEND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS_LIST_CLAUSES; APPEND_NIL]);;
let S2N_HRRF_OPT_LE2 = prove
 (`!es. LENGTH(tls_option tls_extensions (s2n_server_extensions_gcc13_O2 es))
        <= 2 + LENGTH(tls_list tls_extension es)`,
  GEN_TAC THEN REWRITE_TAC[s2n_server_extensions_gcc13_O2] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[tls_option; tls_extensions; LENGTH; LENGTH_TLS_VECTOR] THEN
  ARITH_TAC);;

let S2N_HRRF_ROOM_BOUND = prove
 (`!iana resp minv b d av rcv l i.
     (!j. j < i /\ s2n_els_sent_gcc13_O2 (iana j) (resp j) (minv j) (b j)
                    av rcv ==> LENGTH(d j) = l j)
     ==> LENGTH(tls_list tls_extension
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)) <=
         s2n_elsg_room_gcc13_O2 l i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; s2n_elsg_room_gcc13_O2;
              TLS_LIST_CLAUSES; LENGTH; LE_REFL] THEN
  DISCH_TAC THEN
  REWRITE_TAC[GSYM s2n_els_exts_gcc13_O2; S2N_HRRF_BYTES_SUC;
              LENGTH_APPEND] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[S2N_HRRF_LENGTH_EXTENSION; LENGTH] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[LT] THEN
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* After the call of s2n_server_extensions_send: the extensions written fit  *)
(* in the stuffer (so that their bytes are kept by the later store)          *)

let S2N_HRRF_FIT_TAC =
  let a = `val(wc:int32) + 38 + val(sidlen:byte)` in
  let es = `s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n` in
  SUBGOAL_THEN
   (subst [a,`a:num`; es,`es:tls_exts`]
     `a + LENGTH(tls_option tls_extensions
                  (s2n_server_extensions_gcc13_O2 es)) <= val(bsize:int32)`)
  ASSUME_TAC THENL
   [MP_TAC(SPEC es S2N_HRRF_OPT_LE2) THEN
    MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                  `b:num->bool`; `d:num->byte list`; `av:byte`; `rcv:num`;
                  `l:num->num`; `n:num`] S2N_HRRF_ROOM_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `D:num->byte list->bool`)) (concl th) &&
        not(can (find_term (fun t -> is_const t &&
          mem (fst(dest_const t))
           ["s2n_extension_send_send_gcontract_gcc13_O2";
            "s2n_extension_send_send_kcontract_gcc13_O2";
            "s2n_extension_send_send_jcontract_gcc13_O2";
            "s2n_hrrf_send_contract_gcc13_O2"])) (concl th)))) THEN
      ASM_SIMP_TAC[];
      UNDISCH_TAC
       `(val(wc:int32) + 38 + val(sidlen:byte)) + 2 +
        s2n_elsg_room_gcc13_O2 l n <= val(bsize:int32)` THEN
      ARITH_TAC];
    ALL_TAC];;


(* ------------------------------------------------------------------------- *)
(* The tactics of the paths: the hypotheses as assumptions (the lists of     *)
(* nonoverlapping facts split, the send contracts also unfolded); the facts  *)
(* for the copy of the random and the copy; the call of                      *)
(* s2n_server_hello_write_message.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HRRF_ASSUME_TAC th =
  MAP_EVERY (fun th ->
    let c = concl th in
    if can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "tls_get_addr_contract")) c
    then ASSUME_TAC th THEN S2N_TLS_CONTRACTS_TAC th
    else if is_comb c && is_comb(rator c) &&
            rator(rator c) = `ALL:(int64#num->bool)->(int64#num)list->bool`
    then STRIP_ASSUME_TAC(REWRITE_RULE[ALL] th)
    else if is_forall c &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_hrrf_send_contract_gcc13_O2")) c
    then ASSUME_TAC th THEN
         ASSUME_TAC(REWRITE_RULE[s2n_hrrf_send_contract_gcc13_O2] th)
    else ASSUME_TAC th) (CONJUNCTS th);;

let S2N_HRRF_RANDOM_FACTS_TAC =
  SUBGOAL_THEN `val(sidlen:byte) < 256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `sidlen:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(sid:byte list) = val(sidlen:byte)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `sid:byte list`
      then MP_TAC th THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
           SIMP_TAC[] THEN NO_TAC
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1506):int64 = word 0) /\
                ~(val(word_add conn (word 1506):int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_EQ_0] THEN MATCH_MP_TAC S2N_HRRF_FIELD_NONZERO THEN
    EXISTS_TAC `4280` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add (word pc) (word 1146960):int64 = word 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN MATCH_MP_TAC S2N_HRRF_PC_NONZERO THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

let S2N_HRRF_RANDOM_TAC =
  let ex = S2N_HRRF_EXEC in
  ARM_STEPS_TAC ex (1--4) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (5--10) THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_HRRF_MEMMOVE32)
   [`word_add conn (word 1506):int64`;
    `word_add (word pc) (word 1146960):int64`;
    `num_of_bytelist tls_hello_retry_request_random`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 11 THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) &&
       rand(concl th) = `num_of_bytelist tls_hello_retry_request_random` &&
       can (find_term ((=) `word_add conn (word 1506):int64`))
           (lhand(concl th))
    then ASSUME_TAC
           (ONCE_REWRITE_RULE[GSYM(SPEC_ALL READ_BYTELIST_EQ_BYTES)]
             (CONJ (S2N_HRRF_HRR_LENGTH) th))
    else NO_TAC) THEN
  ARM_STEPS_TAC ex (12--14);;

let S2N_HRRF_WCALL secure cs c =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_HRRF_EXEC,
    S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   ([`conn:int64`; secure; cs; `av:byte`; `sidlen:byte`;
     `sid:byte list`; `tls_hello_retry_request_random`; c] @
    [`bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`;
     `fl:byte`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
     `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]) 15;;

(* ------------------------------------------------------------------------- *)
(* A secure that is not NULL: the arithmetic of the cursors (a is the write  *)
(* cursor after the fields), the stack of the callees, the types separate    *)
(* from the frames, and the preservation of the data of the list; at s0 the  *)
(* parts of the connection that the path up to the call of                   *)
(* s2n_server_extensions_send does not write, the data of the list, the      *)
(* handshake hashes as the bytes of their struct, and the required hash      *)
(* algorithms as six facts.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HRRF_A = `val(wc:int32) + 38 + val(sidlen:byte)`;;

let S2N_HRRF_FACT_TAC t ths =
  SUBGOAL_THEN (subst [S2N_HRRF_A,`a:num`] t) ASSUME_TAC THENL
   [TRY(REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT) THEN
    MAP_EVERY (fun u -> UNDISCH_TAC u) ths THEN ARITH_TAC;
    ALL_TAC];;

let S2N_HRRF_PRE_TAC =
  let nfit = `~(val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte))`
  and hb = `val(hwm:int32) <= val(bsize:int32)`
  and bb = `val(bsize:int32) < 2 EXP 32` in
  SUBGOAL_THEN
   `val(wc:int32) <= val(bsize:int32) /\
    ~(val bsize < val wc + 2) /\
    ~(val bsize < val wc + 38 + val(sidlen:byte)) /\
    (val wc + 38 + val sidlen) + 2 + s2n_elsg_room_gcc13_O2 l n <=
    val bsize`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`val(wc:int32) + 38 + val(sidlen:byte) + 2 +
       s2n_elsg_room_gcc13_O2 l n <= val(bsize:int32)`;
      `val(wc:int32) <= val(hwm:int32)`;
      `val(hwm:int32) <= val(bsize:int32)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte)
    ==> ~bit 1 (fl:byte)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  S2N_HRRF_FACT_TAC `val(word a:int32) = a` [nfit; bb] THEN
  S2N_HRRF_FACT_TAC `val(rc:int32) <= a` [`val(rc:int32) <= val(wc:int32)`]
  THEN
  S2N_HRRF_FACT_TAC `a <= MAX (val(hwm:int32)) a` [] THEN
  S2N_HRRF_FACT_TAC
   `val(word(MAX (val(hwm:int32)) a):int32) = MAX (val hwm) a`
   [nfit; hb; bb] THEN
  S2N_HRRF_FACT_TAC `MAX (val(hwm:int32)) a <= val(bsize:int32)` [nfit; hb]
  THEN
  SUBGOAL_THEN `65744 <= val(word_sub stackpointer (word 32):int64)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `65776 <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1872):int64 = word 0)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC S2N_HRRF_FIELD_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_extension_send_bytes_gcc13_O2 cc 592 440 < 2 EXP (8 * 440)`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; MOD_LT_EQ] THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> nonoverlapping ((tys:num->int64) j,40)
             (word_sub (word_sub stackpointer (word 32)) (word 65744),
              65744) /\
            nonoverlapping (tys j,40) (tlsb,36) /\
            nonoverlapping (tys j,40) (ka,kl) /\
            nonoverlapping (tys j,40) (conn,4280) /\
            nonoverlapping (tys j,40) (word_add conn (word 1872),40) /\
            nonoverlapping (tys j,40) (bdata,val(bsize:int32))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = "nonoverlapping")) (concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th)))) THEN
    ASM_REWRITE_TAC[ALL] THEN ABBREV_TAC `t = (tys:num->int64) j` THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_sub (x:int64) (word 32))
                                     (word 65744) =
                           word_sub x (word 65776)`] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  S2N_HRRF_PRESERVE_DATA_TAC;;

let S2N_HRRF_S0_TAC =
  FIRST_ASSUM(fun cth ->
    if is_eq(concl cth) &&
       lhand(concl cth) = `read (memory :> bytes(conn:int64,4280)) s0`
    then
      let part (k,m) =
        REWRITE_RULE[WORD_ADD_0]
         (MATCH_MP S2N_HRRF_READ_PART
           (CONJ cth (EQT_ELIM(NUM_REDUCE_CONV
             (mk_binop `(<=):num->num->bool`
               (mk_binop `(+):num->num->num` (mk_small_numeral k)
                  (mk_small_numeral m)) `4280`))))) in
      MAP_EVERY (ASSUME_TAC o part) [0,1506; 1538,362; 1909,2371]
    else NO_TAC) THEN
  SUBGOAL_THEN (mk_comb(S2N_HRRF_DATA_TM,`s0:armstate`)) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_hrrf_data_gcc13_O2] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `hsb = read (memory :> bytes(hs:int64,496)) s0` THEN
  SUBGOAL_THEN
   `!s'. read (memory :> bytes(hs:int64,496)) s' = hsb
         ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s'`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC S2N_HRRF_HASHES_BYTES THEN
    EXISTS_TAC `s0:armstate` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term ((=) `rq:num->byte`)) (concl th) &&
       can (find_term (fun t -> is_const t && fst(dest_const t) = "ALL"))
           (concl th)
    then STRIP_ASSUME_TAC(CONV_RULE S2N_HRRF_RQ_CONV th) else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The calls of s2n_server_extensions_send (with the data of the list and    *)
(* the bytes of the connection at s19) and of the transcript (with the       *)
(* handshake hashes at s23); the hashes after the transcript as the bytes of *)
(* their struct; the bytes of the ServerHello and the end of the paths with  *)
(* the extensions written.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HRRF_SXSCALL =
  S2N_HRRF_DATA_AT_TAC `s19:armstate` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_hrrf_data_gcc13_O2] o
    check (fun th -> concl th = mk_comb(S2N_HRRF_DATA_TM,`s19:armstate`)))
  THEN
  S2N_HRRF_JOIN_TAC `s19:armstate` THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    ONCE_REWRITE_RULE[GSYM S2N_HRRF_ESG_CONN] o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `read (memory :> bytes(conn:int64,4280)) s19`)) THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_HRRF_EXEC, S2N_HRRF_SXS)
   [`word(val(wc:int32) + 38 + val(sidlen:byte)):int32`;
    `word(MAX (val(hwm:int32))
              (val(wc:int32) + 38 + val(sidlen:byte))):int32`;
    `read X30 s`; `read SP s`] 20;;

let S2N_HRRF_TRCALL =
  SUBGOAL_THEN
   `s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s23`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `hsb:num`)) (concl th)
      then MATCH_MP_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_HRRF_EXEC, S2N_HRRF_TRANSCRIPT)
   [`conn:int64`; `hs:int64`; `secure:int64`; `cs:int64`; `prf:int32`;
    `ha:num`; `rq:num->byte`; `ctx:num->int64`; `bss:num->byte list`;
    `wa:num`; `wr:bool`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `msf:int64`; `cpf:int64`;
    `mdf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `duf:int64`;
    `rsf:int64`; `dif:int64`; `nwf:int64`; `fcf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 24;;

let S2N_HRRF_HASHES2_TAC =
  ABBREV_TAC `hsb2 = read (memory :> bytes(hs:int64,496)) s24` THEN
  SUBGOAL_THEN
   `!s'. read (memory :> bytes(hs:int64,496)) s' = hsb2
         ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx
              (s2n_shrrt_bss_gcc13_O2 rq ha
                (tls_message_hash ((H:num->byte list->byte list) ha)
                  (bss ha)) bss) ha F s'`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC S2N_HRRF_HASHES_BYTES THEN
    EXISTS_TAC `s24:armstate` THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_HRRF_HASHES37_TAC =
  SUBGOAL_THEN
   `s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx
     (s2n_shrrt_bss_gcc13_O2 rq ha
       (tls_message_hash ((H:num->byte list->byte list) ha) (bss ha)) bss)
     ha F s37`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `hsb2:num`)) (concl th)
      then MATCH_MP_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_HRRF_USEFACT t =
  FIRST_X_ASSUM(fun th ->
    if concl th = t then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else NO_TAC);;

let S2N_HRRF_SH_TAC k =
  let a = S2N_HRRF_A in
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  S2N_HRRF_USEFACT
   (mk_eq(mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,a)),a)) THEN
  S2N_HRRF_USEFACT
   (mk_eq(mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,
              list_mk_comb(`MAX`,[`val(hwm:int32)`; a]))),
          list_mk_comb(`MAX`,[`val(hwm:int32)`; a]))) THEN
  MP_TAC(SPECL [`38 + val(sidlen:byte)`;
                `word_add bdata (word(val(wc:int32))):int64`;
                `LENGTH(tls_option tls_extensions
                         (s2n_server_extensions_gcc13_O2
                          (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                            n)))`;
                s] S2N_HRRF_APPEND) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  ASM_REWRITE_TAC[GSYM S2N_SERVER_HELLO_WRITE_MESSAGE_TLS_SERVER_HELLO] THEN
  DISCH_TAC;;

let S2N_HRRF_SH_END_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD; S2N_HRRF_MAX2; GSYM ADD_ASSOC])
  THEN
  ASM_SIMP_TAC[S2N_HRRF_LENGTH_SH; S2N_HRRF_HRR_LENGTH] THEN
  REWRITE_TAC[GSYM ADD_ASSOC];;

let S2N_HRRF_FINAL0_TAC =
  ENSURES_FINAL_STATE_TAC THEN S2N_HRRF_ABBREV_VALS_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

let S2N_HRRF_EX_TAC =
  W(fun (asl,w) ->
    EXISTS_TAC (lhand(hd(conjuncts(snd(dest_exists w)))))) THEN
  ASM_REWRITE_TAC[];;

let S2N_HRRF_OKPOST_TAC =
  CONJ_TAC THENL
   [DISJ1_TAC THEN EXISTS_TAC `d:num->byte list` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN S2N_HRRF_EX_TAC;
    CONV_TAC WORD_RULE];;

(* ------------------------------------------------------------------------- *)
(* The proof: the error report for a NULL connection; the error of           *)
(* s2n_server_hello_write_message for a NULL secure; otherwise the calls,    *)
(* the failures of s2n_server_extensions_send and of the transcript, and the *)
(* stores of the success.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HSSH_HRR_FLAGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HSSH_HRR_FLAGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HRRF_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN S2N_HRRF_ASSUME_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL connection: the error report *)
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN S2N_HRRF_ASSUME_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ASM_CASES_TAC `secure:int64 = word 0` THENL
   [(* A NULL secure: the error of s2n_server_hello_write_message, with   *)
    (* the cipher suite as a ghost (it is not read)                       *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_HRRF_RANDOM_FACTS_TAC THEN S2N_HRRF_RANDOM_TAC THEN
    SUBGOAL_THEN
     `?c0:int16.
        read (memory :> bytelist(word_add (read (memory :> bytes64 (word 0))
                                            s14) (word 24),2)) s14 =
        tls_u16 c0`
    (X_CHOOSE_TAC `c0:int16`) THENL
     [EXISTS_TAC `word(tls_num(read (memory :> bytelist(word_add
        (read (memory :> bytes64 (word 0)) s14) (word 24),2)) s14)):int16`
      THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_HRRF_TLS_U16_NUM THEN
      REWRITE_TAC[S2N_HRRF_BYTELIST_LENGTH];
      ALL_TAC] THEN
    S2N_HRRF_WCALL `word 0:int64` `read (memory :> bytes64 (word 0)) s`
      `c0:int16` THEN
    ARM_STEPS_TAC ex (16--21) THEN S2N_HRRF_FINAL_TAC;
    ALL_TAC] THEN
  (* A secure that is not NULL: the copy of the random and the fields *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     lhand(concl th) = `~(secure:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN S2N_HRRF_ASSUME_TAC THEN
  S2N_HRRF_PRE_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_HRRF_RANDOM_FACTS_TAC THEN S2N_HRRF_S0_TAC THEN
  S2N_HRRF_RANDOM_TAC THEN
  S2N_HRRF_WCALL `secure:int64` `cs:int64` `c:int16` THEN
  ARM_STEPS_TAC ex (16--19) THEN
  S2N_HRRF_SXSCALL THENL
   [(* The extensions are written: the transcript *)
    S2N_HRRF_FIT_TAC THEN
    ABBREV_TAC
     `kx1 = read (memory :> bytes(word_add conn (word 592),440)) s20` THEN
    ARM_STEPS_TAC ex (21--23) THEN
    S2N_HRRF_TRCALL THENL
     [(* The transcript succeeds: the stores of the bitmap and the flags *)
      S2N_HRRF_HASHES2_TAC THEN
      ARM_STEPS_TAC ex (25--37) THEN S2N_HRRF_FLAGS_TAC THEN
      S2N_HRRF_HASHES37_TAC THEN S2N_HRRF_SH_TAC 37 THEN
      MP_TAC(SPECL [`word_add conn (word 83):int64`; `s37:armstate`]
        S2N_HRRF_BYTES3) THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      S2N_HRRF_SH_END_TAC THEN S2N_HRRF_FINAL0_TAC THEN S2N_HRRF_OKPOST_TAC;
      (* The transcript fails *)
      ARM_STEPS_TAC ex (25--30) THEN S2N_HRRF_SH_TAC 30 THEN
      S2N_HRRF_SH_END_TAC THEN S2N_HRRF_FINAL0_TAC THEN S2N_HRRF_OKPOST_TAC];
    (* s2n_server_extensions_send fails *)
    ARM_STEPS_TAC ex (21--26) THEN S2N_HRRF_FINAL0_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE)]);;

(* ------------------------------------------------------------------------- *)
(* The version on the theorems of the callees: the contracts of              *)
(* s2n_tls13_keys_from_conn, s2n_tls13_keys_free and                         *)
(* s2n_handshake_reset_hash_state from the lemmas of their proof files.      *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_from_conn_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_reset_hash_state_proof.ml";;

let S2N_HSSH_HRR_FLAGS_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HSSH_HRR_FLAGS_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_SHRRT_CALLEES_TAC
   S2N_HSSH_HRR_FLAGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [S2N_TLS13_KEYS_FROM_CONN_SHRRT_CONTRACT_GCC13_O2;
    S2N_TLS13_KEYS_FREE_SHRRT_CONTRACT_GCC13_O2;
    S2N_HANDSHAKE_RESET_HASH_STATE_SHRRT_CONTRACT_GCC13_O2]);;
