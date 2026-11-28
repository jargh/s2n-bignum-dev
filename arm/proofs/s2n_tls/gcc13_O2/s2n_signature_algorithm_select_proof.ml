(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_signature_algorithm_select_spec.ml. The loop  *)
(* over the server's schemes is the lemma S2N_SAS_LOOP, from its head at     *)
(* 0x8ad58 for the scheme i to the return, by induction on the number of     *)
(* schemes after i: each iteration calls                                     *)
(* s2n_signature_scheme_validate_for_recv and                                *)
(* s2n_is_sig_scheme_valid_for_auth (whose results are split before the      *)
(* simulation), searches the peer's list (the lemma S2N_SAS_SEARCH, itself   *)
(* by induction over the list in S2N_SAS_INNER), and either returns the      *)
(* scheme, or goes on to the next scheme (the induction hypothesis as a big  *)
(* step) or to the end of the loop (S2N_SAS_EXIT), with the fallback in x21  *)
(* (S2N_SAS_CSEL for its update by CMP, CCMP and CSEL). The constant data    *)
(* (the schemes and their fields, the certificates and the peer's list) is   *)
(* the predicate s2n_sas_data_gcc13_O2 of the state, carried through the     *)
(* calls by its preservation lemma S2N_SAS_DATA_PRESERVED, as in             *)
(* s2n_extension_list_send_proof.ml. The definitions of the validity in the  *)
(* hypotheses are kept out of the assumptions (s2n_sas_defs, s2n_sas_okhyp), *)
(* where rewriting would expand them in the goals. The main proof splits the *)
(* paths before the loop (the NULL pointers, the mode, the RSA key exchange, *)
(* the legacy versions and the results of                                    *)
(* s2n_connection_get_signature_preferences), and for the loop the count of  *)
(* schemes and the key exchange (NULL or not). The security policy chosen by *)
(* a conditional is abbreviated before the simulation, which would drop the  *)
(* facts at its address.                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_algorithm_select_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SAS_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_signature_algorithm_select"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas about zero extensions of the 16-bit codes and about words of       *)
(* different numbers; the inner loop over the peer's list, from its head at  *)
(* 0x8ada0 with the index j to the code for a match (0x8adb0) or for none    *)
(* (0x8ae5c), by induction on the number d of codes after j.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SAS_ZX16_EQ = prove
 (`!x y:int16. (word_zx x:int32 = word_zx y) <=> x = y`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_16; DIMINDEX_32; ARITH]);;

let S2N_SAS_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_SAS_ZX_CLAUSES = prove
 (`(!h:int16. word_zx(word_zx(word_zx h:int32):int64):int32 = word_zx h) /\
   (!h:int16. word_zx(word_zx h:int64):int32 = word_zx h)`,
  CONJ_TAC THEN GEN_TAC THEN
  SIMP_TAC[S2N_SAS_ZX_ZX; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH]);;

let S2N_SAS_WORD_NE = prove
 (`!a b. a < 2 EXP 64 /\ b < 2 EXP 64 /\ ~(a = b)
         ==> ~(word a:int64 = word b)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN SIMP_TAC[MOD_LT]);;

let S2N_SAS_INNER_STMT =
 `!pc list ss iana d j.
   aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
   LENGTH ss <= 128 /\ j + d + 1 = LENGTH ss
   ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
             read PC s = word(pc + 0x8ada0) /\
             read X1 s = word_zx (iana:int16) /\
             read X2 s = word j /\ read X3 s = list /\
             read X4 s = word(LENGTH (ss:int16 list)) /\
             (!k. k < LENGTH ss
                  ==> read (memory :> bytes16(word_add list (word(2 * k)))) s =
                      EL k ss))
        (\s. read PC s =
             (if ?k. j <= k /\ k < LENGTH ss /\ EL k ss = iana
              then word(pc + 0x8adb0) else word(pc + 0x8ae5c)))
        (MAYCHANGE [PC; X0; X2] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
         MAYCHANGE [events])`;;

let S2N_SAS_ZX16_64 = prove
 (`!h:int16. word_zx(word_zx h:int32):int64 = word_zx h`,
  GEN_TAC THEN MATCH_MP_TAC S2N_SAS_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_SAS_ZX8_WORD = prove
 (`!n. n < 256 ==> word_zx(word_zx(word n:byte):int32):int64 = word n /\
                   val(word_zx(word n:int64):int32) = n`,
  REPEAT STRIP_TAC THENL
   [SIMP_TAC[S2N_SAS_ZX_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
    REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_8] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
    SUBGOAL_THEN `n MOD 2 EXP 64 = n /\ n MOD 2 EXP 32 = n`
     (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let S2N_SAS_EX_SHIFT = prove
 (`!j n (ss:int16 list) iana.
     ~(EL j ss = iana)
     ==> ((?k. j <= k /\ k < n /\ EL k ss = iana) <=>
          (?k. j + 1 <= k /\ k < n /\ EL k ss = iana))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN STRIP_TAC THEN EXISTS_TAC `k:num` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `k:num = j` THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    ASM_ARITH_TAC]);;

let S2N_SAS_INNER = prove
 (S2N_SAS_INNER_STMT,
  let ex = S2N_SAS_EXEC in
  let start =
    SUBGOAL_THEN `j < LENGTH(ss:int16 list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN
     `read (memory :> bytes16 (word_add list (word (2 * val (word j:int64)))))
           s0 = EL j (ss:int16 list)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `val(word j:int64) = j` SUBST1_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        ASM_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--4) THEN
    ASM_CASES_TAC `EL j (ss:int16 list) = iana` THEN
    S2N_PC_TAC[S2N_SAS_ZX_CLAUSES; VAL_EQ_0; WORD_SUB_EQ_0; S2N_SAS_ZX16_EQ]
    THENL
     [SUBGOAL_THEN `?k. j <= k /\ k < LENGTH(ss:int16 list) /\ EL k ss = iana`
       (fun th -> REWRITE_TAC[th]) THENL
       [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
      S2N_FINAL_TAC;
      ALL_TAC] in
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `word_add (word j) (word 1):int64 = word(LENGTH(ss:int16 list))`
     ASSUME_TAC THENL
     [UNDISCH_TAC `j + 0 + 1 = LENGTH(ss:int16 list)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[ADD_CLAUSES; GSYM WORD_ADD];
      ALL_TAC] THEN
    start THEN ARM_STEPS_TAC ex (5--6) THEN
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
    SUBGOAL_THEN `~(?k. j <= k /\ k < LENGTH(ss:int16 list) /\ EL k ss = iana)`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `k:num = j` SUBST_ALL_TAC THENL
       [ASM_ARITH_TAC; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    S2N_FINAL_TAC;
    SUBGOAL_THEN
     `~(word_add (word j) (word 1):int64 = word(LENGTH(ss:int16 list)))`
     ASSUME_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN MATCH_MP_TAC S2N_SAS_WORD_NE THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    start THEN ARM_STEPS_TAC ex (5--6) THEN
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j + 1` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
          (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `j + SUC d + 1 = LENGTH(ss:int16 list)` THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`j:num`; `LENGTH(ss:int16 list)`; `ss:int16 list`;
                  `iana:int16`] S2N_SAS_EX_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD]) THEN
    ARM_BIGSTEP_TAC ex "s7" THEN
    S2N_FINAL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The search of the peer's list for the code iana, from the test of its     *)
(* length at 0x8ad8c to the code for a match (0x8adb0) or for none           *)
(* (0x8ae5c).                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SAS_SEARCH_STMT =
 `!pc list ss iana.
   aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
   LENGTH ss <= 128
   ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
             read PC s = word(pc + 0x8ad8c) /\
             read X1 s = word_zx (iana:int16) /\
             read X3 s = list /\
             read X4 s = word(LENGTH (ss:int16 list)) /\
             (!k. k < LENGTH ss
                  ==> read (memory :> bytes16(word_add list (word(2 * k)))) s =
                      EL k ss))
        (\s. read PC s =
             (if MEM iana ss then word(pc + 0x8adb0) else word(pc + 0x8ae5c)))
        (MAYCHANGE [PC; X0; X2] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
         MAYCHANGE [events])`;;

let S2N_SAS_SEARCH = prove
 (S2N_SAS_SEARCH_STMT,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ss:int16 list) < 256` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(ss:int16 list) = 0` THENL
   [SUBGOAL_THEN `~MEM (iana:int16) ss` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[LENGTH_EQ_NIL; MEM]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC S2N_SAS_EXEC [1] THEN
    S2N_PC_TAC[MATCH_MP S2N_SAS_ZX8_WORD
                (ASSUME `LENGTH(ss:int16 list) < 256`)] THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC S2N_SAS_EXEC [1] THEN
  S2N_PC_TAC[MATCH_MP S2N_SAS_ZX8_WORD
              (ASSUME `LENGTH(ss:int16 list) < 256`)] THEN
  ARM_STEPS_TAC S2N_SAS_EXEC (2--3) THEN
  MP_TAC(SPECL [`pc:num`; `list:int64`; `ss:int16 list`; `iana:int16`;
                `LENGTH(ss:int16 list) - 1`; `0`] S2N_SAS_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LE_0; GSYM MEM_EXISTS_EL] THEN
  SUBGOAL_THEN `!k. (?i. i < k /\ EL i ss = (iana:int16)) <=>
                    (?i. i < k /\ iana = EL i ss)`
   (fun th -> REWRITE_TAC[th]) THENL [MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM MEM_EXISTS_EL] THEN
  ARM_BIGSTEP_TAC S2N_SAS_EXEC "s4" THEN S2N_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The constant data of the loop as a predicate of the state (the facts that *)
(* the simulation would drop at the calls, as their addresses depend on a    *)
(* bound variable), and its preservation by the frame of the body of the     *)
(* loop.                                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_sas_data_gcc13_O2 = new_definition
 `s2n_sas_data_gcc13_O2 (conn:int64) (config:int64) (sarr:int64) (count:num)
     (sch:num->int64) (iana:num->int16) (hash:num->int32) (alg:num->int32)
     (minv:num->byte) (maxv:num->byte) (lnid:num->int16) (curve:num->int64)
     (cnid:num->int32) (ex:byte) (wc:byte) (em:num->int64) (wm:num->int64)
     (dc:num->int64) (pk:num->int64) (ch:num->int64) (hd:num->int64)
     (hpt:num->int32) (hnid:num->int32) (ss:int16 list) (s:armstate) <=>
    (!i. i < count
         ==> read (memory :> bytes64(word_add sarr (word(8 * i)))) s =
             sch i /\
             (~(sch i = word 0)
              ==> read (memory :> bytes16 (sch i)) s = iana i /\
                  read (memory :> bytes32(word_add (sch i)
                         (word s2n_signature_scheme__hash_alg))) s = hash i /\
                  read (memory :> bytes32(word_add (sch i)
                         (word s2n_signature_scheme__sig_alg))) s = alg i /\
                  read (memory :> bytes8(word_add (sch i)
                    (word s2n_signature_scheme__minimum_protocol_version)))
                       s = minv i /\
                  read (memory :> bytes8(word_add (sch i)
                    (word s2n_signature_scheme__maximum_protocol_version)))
                       s = maxv i /\
                  read (memory :> bytes16(word_add (sch i)
                    (word s2n_signature_scheme__libcrypto_nid))) s = lnid i /\
                  read (memory :> bytes64(word_add (sch i)
                    (word s2n_signature_scheme__signature_curve))) s =
                  curve i /\
                  read (memory :> bytes32(word_add (curve i)
                    (word s2n_ecc_named_curve__libcrypto_nid))) s = cnid i)) /\
    (!t. t < 4
         ==> read (memory :> bytes64(word_add conn (word
               (s2n_connection__handshake_params__exact_sni_matches
                + 8 * t)))) s = em t /\
             read (memory :> bytes64(word_add conn (word
               (s2n_connection__handshake_params__wc_sni_matches +
                8 * t)))) s = wm t /\
             read (memory :> bytes64(word_add config (word
               (s2n_config__default_certs_by_type + 8 * t)))) s = dc t) /\
    (!t. t < 4 /\
         ~(s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t) = word 0)
         ==> read (memory :> bytes64
                    (s2n_compatible_cert_gcc13_O2 ex wc (em t)
                      (wm t) (dc t))) s = ch t /\
             read (memory :> bytes64(word_add
                    (s2n_compatible_cert_gcc13_O2 ex wc (em t)
                      (wm t) (dc t))
                    (word s2n_cert_chain_and_key__private_key))) s =
             pk t /\
             (~(ch t = word 0)
              ==> read (memory :> bytes64(word_add (ch t)
                         (word s2n_cert_chain__head))) s = hd t /\
                  (~(hd t = word 0)
                   ==> read (memory :> bytes32 (hd t)) s = hpt t /\
                       read (memory :> bytes32(word_add (hd t)
                         (word s2n_cert__info__public_key_nid))) s =
                       hnid t))) /\
    s2n_sig_scheme_list_gcc13_O2
     (word_add conn
       (word s2n_connection__handshake_params__peer_sig_scheme_list)) ss s`;;

let s2n_sas_frame_gcc13_O2 = new_definition
 `s2n_sas_frame_gcc13_O2 (stackpointer:int64) (tlsb:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X22; X23; X24; X25; X26; X27; X29; X30;
              SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208);
              memory :> bytes(tlsb,libs2n_tls_size)]`;;

(* A read over the writes of a frame, with the nonoverlapping facts of the   *)
(* assumptions                                                               *)

let S2N_SAS_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_SAS_DATA_PRESERVED = prove
 (`!conn config sarr count sch iana hash alg minv maxv lnid curve cnid ex wc
    em wm dc pk ch hd hpt hnid ss stackpointer tlsb.
     count < 256 /\ LENGTH ss <= 128 /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (config,s2n_config_size))
      [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (sarr,8 * count))
      [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
     (!i. i < count /\ ~(sch i = word 0)
          ==> ALL (nonoverlapping (sch i,56))
               [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
              ALL (nonoverlapping (word_add (curve i) (word 4),4))
               [word_sub stackpointer (word 208),208;
                tlsb,libs2n_tls_size]) /\
     (!t. t < 4 /\
          ~(s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t) = word 0)
          ==> ALL (nonoverlapping
                    (s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t),
                     16))
               [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
              (~(ch t = word 0)
               ==> ALL (nonoverlapping (word_add (ch t) (word 8),8))
                    [word_sub stackpointer (word 208),208;
                     tlsb,libs2n_tls_size] /\
                   (~(hd t = word 0)
                    ==> ALL (nonoverlapping (hd t,68))
                         [word_sub stackpointer (word 208),208;
                          tlsb,libs2n_tls_size])))
     ==> !s s'.
           s2n_sas_data_gcc13_O2 conn config sarr count sch iana hash alg
            minv maxv lnid curve cnid ex wc em wm dc pk ch hd hpt hnid ss s /\
           s2n_sas_frame_gcc13_O2 stackpointer tlsb s s'
           ==> s2n_sas_data_gcc13_O2 conn config sarr count sch iana hash alg
                minv maxv lnid curve cnid ex wc em wm dc pk ch hd hpt hnid ss
                s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[s2n_sas_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_sas_data_gcc13_O2; s2n_sig_scheme_list_gcc13_O2] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `sarr:int64`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `i < 256` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [S2N_SAS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `curve:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `sc = (sch:num->int64) i` THEN
    ABBREV_TAC `cv = (curve:num->int64) i` THEN
    REPEAT CONJ_TAC THEN S2N_SAS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `em:num->int64`)) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "s2n_compatible_cert_gcc13_O2")) (concl th))))
    THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN S2N_SAS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "s2n_compatible_cert_gcc13_O2")) (concl th))))
    THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(ch:num->int64) t = word 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(hd:num->int64) t = word 0` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `c = s2n_compatible_cert_gcc13_O2 ex wc (em(t:num)) (wm t)
                     (dc t)` THEN
    ABBREV_TAC `cht = (ch:num->int64) t` THEN
    ABBREV_TAC `hdt = (hd:num->int64) t` THEN
    S2N_SAS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    S2N_SAS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `k < 128` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    S2N_SAS_READ_FRAME_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The end of the loop, from the test of the fallback f at 0x8aeb4 to the    *)
(* return: the error S2N_ERR_NO_VALID_SIGNATURE_SCHEME for none, otherwise   *)
(* the store of f at chosen and the result 0.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SAS_EXIT_STMT =
 `!pc stackpointer f chosen tga tlsb ea el ev ra x19 x20 x21 x22 x23 x24 x25
   x26 x27 x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; chosen,8] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; chosen,8] /\
     nonoverlapping (chosen,8) (word pc,libs2n_size)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x8aeb4) /\
               read SP s = word_sub stackpointer (word 112) /\
               read X21 s = f /\ read X22 s = chosen /\
               read (memory :> bytes64(word_sub stackpointer (word 112))) s =
               x29 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 112)) (word 8))) s = ra /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 112)) (word 16))) s = x19 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 112)) (word 24))) s = x20 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 112)) (word 32))) s = x21 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 112)) (word 40))) s = x22 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 112)) (word 48))) s = x23 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 112)) (word 56))) s = x24 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 112)) (word 64))) s = x25 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 112)) (word 72))) s = x26 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 112)) (word 80))) s = x27 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = ra /\ read SP s = stackpointer /\
               read X19 s = x19 /\ read X20 s = x20 /\ read X21 s = x21 /\
               read X22 s = x22 /\ read X23 s = x23 /\ read X24 s = x24 /\
               read X25 s = x25 /\ read X26 s = x26 /\ read X27 s = x27 /\
               read X29 s = x29 /\ read X30 s = ra /\
               (if f = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NO_VALID_SIGNATURE_SCHEME
                else
                  read X0 s = word 0 /\ read (memory :> bytes64 chosen) s = f))
          (s2n_sas_frame_gcc13_O2 stackpointer tlsb ,,
           MAYCHANGE [memory :> bytes(chosen,8)])`;;

let S2N_SAS_EXIT = prove
 (S2N_SAS_EXIT_STMT,
  let cs = S2N_CALCULATE_STACKTRACE_TAC S2N_SAS_EXEC in
  let run = S2N_RUN_TAC (S2N_SAS_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  REWRITE_TAC[s2n_sas_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ASM_CASES_TAC `f:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  TRY(SUBGOAL_THEN `~(val(f:int64) = 0)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[VAL_EQ_0] THEN NO_TAC; ALL_TAC]) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  run THEN S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE));;

(* ------------------------------------------------------------------------- *)
(* The loop over the server's schemes, from its head at 0x8ad58 for the      *)
(* scheme i (with the fallback so far in x21, none of the first i schemes    *)
(* both valid and offered) to the return.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_SAS_LOOP_STMT =
 `!conn secure cs mode v kex auth eph config cflags fflags prefs count sarr
   sch iana hash alg minv maxv lnid curve cnid ex wc em wm dc pk ch hd hpt
   hnid ss ok R A chosen CT pc stackpointer tga tlsb ea el ev
   ra x19 x20 x21 x22 x23 x24 x25 x26 x27 x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     count < 256 /\ LENGTH ss <= 128 /\
     ~(conn = word 0) /\ ~(secure = word 0) /\ ~(cs = word 0) /\
     ~(config = word 0) /\
     (!i. R i <=>
          s2n_sig_scheme_recv_ok_gcc13_O2 v (bit 2 cflags \/ bit 1 fflags)
           (minv i) (maxv i) (hash i) (alg i)) /\
     (!i. A i <=>
          s2n_sig_auth_error_gcc13_O2 v mode auth kex eph (alg i) (lnid i)
           (cnid i)
           (\t. s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t))
           pk ch hd hpt hnid = 0) /\
     (!i. ok i <=> ~(sch i = word 0) /\ R i /\ A i) /\
     (!s s'. CT s /\ s2n_sas_frame_gcc13_O2 stackpointer tlsb s s'
             ==> CT s') /\
     (!s. CT s
          ==> s2n_sas_data_gcc13_O2 conn config sarr count sch iana hash alg
               minv maxv lnid curve cnid ex wc em wm dc pk ch hd hpt hnid ss
               s) /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208))
         [conn,s2n_connection_size; secure,8; cs,s2n_cipher_suite_size;
          config,s2n_config_size; prefs,16; sarr,8 * count; chosen,8] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [conn,s2n_connection_size; secure,8; cs,s2n_cipher_suite_size;
          config,s2n_config_size; prefs,16; sarr,8 * count; chosen,8] /\
     nonoverlapping (chosen,8) (word pc,libs2n_size) /\
     (~(kex = word 0)
      ==> ALL (nonoverlapping (kex,1))
           [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size]) /\
     (!i. i < count /\ ~(sch i = word 0)
          ==> ALL (nonoverlapping (sch i,56))
               [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
              ALL (nonoverlapping (word_add (curve i) (word 4),4))
               [word_sub stackpointer (word 208),208;
                tlsb,libs2n_tls_size]) /\
     (!t. t < 4 /\
          ~(s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t) = word 0)
          ==> ALL (nonoverlapping
                    (s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t),
                     16))
               [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
              (~(ch t = word 0)
               ==> ALL (nonoverlapping (word_add (ch t) (word 8),8))
                    [word_sub stackpointer (word 208),208;
                     tlsb,libs2n_tls_size] /\
                   (~(hd t = word 0)
                    ==> ALL (nonoverlapping (hd t,68))
                         [word_sub stackpointer (word 208),208;
                          tlsb,libs2n_tls_size])))
     ==> !k i.
           i + k + 1 = count /\ (!j. j < i ==> ~(ok j /\ MEM (iana j) ss))
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s = word(pc + 0x8ad58) /\
                     read SP s = word_sub stackpointer (word 112) /\
                     read X0 s = prefs /\ read X19 s = conn /\
                     read X20 s = word i /\
                     read X21 s =
                     s2n_sig_fallback_gcc13_O2 ok
                      (\i. sch i = word(pc + data_s2n_rsa_pkcs1_sha1) \/
                           sch i = word(pc + data_s2n_ecdsa_sha1))
                      sch i /\
                     read X22 s = chosen /\
                     read X23 s = word(pc + 0xc8bf0) /\
                     read X24 s = word(pc + data_s2n_ecdsa_sha1) /\
                     read X25 s = word(pc + data_s2n_rsa_pkcs1_sha1) /\
                     read X26 s = word 0x1400001d /\
                     read (memory :> bytes64(word_sub stackpointer (word 112)))
                          s = x29 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 112)) (word 8))) s = ra /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 112)) (word 16))) s =
                     x19 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 112)) (word 24))) s =
                     x20 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 112)) (word 32))) s =
                     x21 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 112)) (word 40))) s =
                     x22 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 112)) (word 48))) s =
                     x23 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 112)) (word 56))) s =
                     x24 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 112)) (word 64))) s =
                     x25 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 112)) (word 72))) s =
                     x26 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 112)) (word 80))) s =
                     x27 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 112)) (word 104))) s =
                     prefs /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__secure))) s = secure /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__mode))) s = mode /\
                     read (memory :> bytes8(word_add conn
                            (word s2n_connection__actual_protocol_version)))
                          s = v /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__config))) s = config /\
                     read (memory :> bytes8 conn) s = cflags /\
                     read (memory :> bytes8(word_add conn (word
                    s2n_connection__handshake_params__exact_sni_match_exists)))
                          s = ex /\
                     read (memory :> bytes8(word_add conn (word
                    s2n_connection__handshake_params__wc_sni_match_exists)))
                          s = wc /\
                     read (memory :> bytes64 secure) s = cs /\
                     read (memory :> bytes64(word_add cs
                            (word s2n_cipher_suite__key_exchange_alg))) s =
                     kex /\
                     read (memory :> bytes32(word_add cs
                            (word s2n_cipher_suite__auth_method))) s = auth /\
                     (~(kex = word 0)
                      ==> read (memory :> bytes8 kex) s = eph) /\
                     read (memory :> bytes8 config) s = fflags /\
                     read (memory :> bytes8 prefs) s = word count /\
                     read (memory :> bytes64(word_add prefs (word
                            s2n_signature_preferences__signature_schemes)))
                          s = sarr /\
                     CT s /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. read PC s = ra /\ read SP s = stackpointer /\
                     read X19 s = x19 /\ read X20 s = x20 /\
                     read X21 s = x21 /\ read X22 s = x22 /\
                     read X23 s = x23 /\ read X24 s = x24 /\
                     read X25 s = x25 /\ read X26 s = x26 /\
                     read X27 s = x27 /\ read X29 s = x29 /\
                     read X30 s = ra /\
                     (if ?i. i < count /\ ok i /\ MEM (iana i) ss then
                        read X0 s = word 0 /\
                        ?i. i < count /\ ok i /\ MEM (iana i) ss /\
                            (!j. j < i ==> ~(ok j /\ MEM (iana j) ss)) /\
                            read (memory :> bytes64 chosen) s = sch i
                      else if ?i. i < count /\ ok i then
                        read X0 s = word 0 /\
                        read (memory :> bytes64 chosen) s =
                        s2n_sig_fallback_gcc13_O2 ok
                         (\i. sch i = word(pc + data_s2n_rsa_pkcs1_sha1) \/
                              sch i = word(pc + data_s2n_ecdsa_sha1))
                         sch count
                      else
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_NO_VALID_SIGNATURE_SCHEME))
                (s2n_sas_frame_gcc13_O2 stackpointer tlsb ,,
                 MAYCHANGE [memory :> bytes(chosen,8)])`;;

(* ------------------------------------------------------------------------- *)
(* Tactics for the loop: the facts of the data predicate at a state, the     *)
(* predicate at the current state from the frame so far, the length of the   *)
(* peer's list in the form of its load, the definitions of R, A and ok       *)
(* (kept out of the assumptions, where rewriting would expand them).         *)
(* ------------------------------------------------------------------------- *)

let s2n_sas_defs = ref ([]:thm list);;

let S2N_SAS_DEF v =
  find (fun th -> let c = concl th in is_forall c &&
          (let b = snd(dest_forall c) in is_iff b &&
           fst(strip_comb(lhand b)) = v)) !s2n_sas_defs;;

let S2N_SAS_CT_FACTS_TAC s =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `CT:armstate->bool`)) (concl th) &&
       not(can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "s2n_sas_frame_gcc13_O2")) (concl th))
    then MP_TAC(SPEC s th) else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[s2n_sas_data_gcc13_O2; s2n_sig_scheme_list_gcc13_O2] THEN
    STRIP_TAC];;

let S2N_SAS_CT_NOW_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_comb(`CT:armstate->bool`,s)) ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_sas_frame_gcc13_O2")) (concl th))) THEN
      EXISTS_TAC `s0:armstate` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[s2n_sas_frame_gcc13_O2;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_MONOTONE_MAYCHANGE_TAC];
      ALL_TAC] THEN
    S2N_SAS_CT_FACTS_TAC s);;

let S2N_SAS_LEN_TAC =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && rand c = `word(LENGTH(ss:int16 list)):byte` then
      ASSUME_TAC(CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV
        (REWR_CONV(GSYM WORD_ADD_ASSOC) THENC
         RAND_CONV(REWR_CONV(GSYM WORD_ADD) THENC
                   RAND_CONV NUM_REDUCE_CONV)))) th)
    else NO_TAC);;

(* The value of a register at the state before step k                        *)

let S2N_SAS_REGVAL k r asl =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let l = mk_comb(r,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                        lhand(concl th) = l) asl)));;

let S2N_SAS_SPECIAL_TM =
 `\i. (sch:num->int64) i = word(pc + data_s2n_rsa_pkcs1_sha1) \/
      sch i = word(pc + data_s2n_ecdsa_sha1)`;;

(* The calls in an iteration for the scheme i: s2n_signature_scheme_         *)
(* validate_for_recv, s2n_is_sig_scheme_valid_for_auth (with the data at     *)
(* the call and the nonoverlapping facts of the certificates for its frame)  *)
(* and the search of the peer's list (from the load of its length).          *)

let S2N_SAS_RECV_CALL =
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_SAS_EXEC,
    S2N_SIGNATURE_SCHEME_VALIDATE_FOR_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `sc:int64`; `v:byte`; `(minv:num->byte) i`;
    `(maxv:num->byte) i`; `(hash:num->int32) i`; `(alg:num->int32) i`;
    `cflags:byte`; `config:int64`; `fflags:byte`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`];;

let S2N_SAS_SUBREGION = prove
 (`!x n sp:int64.
     nonoverlapping (x,n) (word_sub sp (word 208),208)
     ==> nonoverlapping (x,n)
          (word_sub (word_sub sp (word 112)) (word 96),96)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let S2N_SAS_CERT_NONOVERLAP_TAC =
  SUBGOAL_THEN
   `!t. t < 4 /\
        ~(s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t) = word 0)
        ==> nonoverlapping
             (s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t),16)
             (word_sub (word_sub stackpointer (word 112)) (word 96),96) /\
            (~(ch t = word 0)
             ==> nonoverlapping (word_add (ch t) (word 8),8)
                  (word_sub (word_sub stackpointer (word 112)) (word 96),96) /\
                 (~(hd t = word 0)
                  ==> nonoverlapping (hd t,68)
                       (word_sub (word_sub stackpointer (word 112)) (word 96),
                        96)))`
   ASSUME_TAC THENL
   [X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "s2n_compatible_cert_gcc13_O2")) (concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th) &&
      can (find_term ((=) `word 208:int64`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_SAS_SUBREGION THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC S2N_SAS_SUBREGION THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        STRIP_TAC THEN
        MATCH_MP_TAC S2N_SAS_SUBREGION THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC];;

let S2N_SAS_AUTH_CALL k =
  S2N_SAS_CT_NOW_TAC THEN S2N_SAS_CERT_NONOVERLAP_TAC THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_SAS_EXEC,
    S2N_IS_SIG_SCHEME_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `sc:int64`; `secure:int64`; `cs:int64`; `v:byte`;
    `mode:int32`; `auth:int32`; `kex:int64`; `eph:byte`;
    `(alg:num->int32) i`; `(lnid:num->int16) i`; `(curve:num->int64) i`;
    `(cnid:num->int32) i`; `ex:byte`; `wc:byte`; `em:num->int64`;
    `wm:num->int64`; `config:int64`; `dc:num->int64`; `pk:num->int64`;
    `ch:num->int64`; `hd:num->int64`; `hpt:num->int32`; `hnid:num->int32`;
    `pc:num`; `read X30 s`; `word_sub stackpointer (word 112):int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_SAS_SEARCH_CALL k =
  S2N_SAS_CT_NOW_TAC THEN S2N_SAS_LEN_TAC THEN
  ARM_STEPS_TAC S2N_SAS_EXEC (k--(k+2)) THEN
  SUBGOAL_THEN `LENGTH(ss:int16 list) < 256` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_SAS_ZX16_64;
    MATCH_MP S2N_SAS_ZX8_WORD (ASSUME `LENGTH(ss:int16 list) < 256`)]) THEN
  S2N_SAS_CT_NOW_TAC THEN
  MP_TAC(SPECL [`pc:num`;
    `word_add conn
      (word s2n_connection__handshake_params__peer_sig_scheme_list):int64`;
    `ss:int16 list`; `(iana:num->int16) i`] S2N_SAS_SEARCH) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC S2N_SAS_EXEC ("s"^string_of_int(k+3)) THEN
  S2N_PC_TAC[];;

let S2N_SAS_CS_CALL k =
  S2N_CALCULATE_STACKTRACE_TAC S2N_SAS_EXEC [`pc:num`; `read X30 s`] k;;

let S2N_SAS_BRANCH_TAC =
  S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_SUB_0];;

(* The fallback update of the code (CMP, two CCMPs and CSEL), and the        *)
(* fallback after the scheme i when it is valid                              *)

let S2N_SAS_CSEL = prove
 (`!(a:int64) b x y.
     (if ~(if ~(if ~(val(word_sub x a) = 0) then val(word_sub x b) = 0
                else T)
           then val(word_sub y (word 0)) = 0 else T)
      then y else x) =
     (if x = a \/ x = b \/ y = word 0 then x else y)`,
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_SUB_0] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `x:int64 = a` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `x:int64 = b` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `y:int64 = word 0` THEN ASM_REWRITE_TAC[]);;

let S2N_SAS_FALLBACK_SUC = prove
 (`!ok sp (sch:num->int64) i.
     s2n_sig_fallback_gcc13_O2 ok sp sch (i + 1) =
     if ok i /\ (sp i \/ s2n_sig_fallback_gcc13_O2 ok sp sch i = word 0)
     then sch i else s2n_sig_fallback_gcc13_O2 ok sp sch i`,
  REWRITE_TAC[GSYM ADD1; s2n_sig_fallback_gcc13_O2]);;

(* The HI test of the loop: i + 1 against the count                          *)

let S2N_SAS_HI = prove
 (`!m n. m < 2 EXP 64 /\ n < 2 EXP 64
         ==> (val(word n:int64) <= val(word m:int64) /\
              ~(val(word_sub (word m) (word n:int64)) = 0) <=> n < m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN ARITH_TAC);;

let S2N_SAS_NEXT_CALL k =
  ARM_STEPS_TAC S2N_SAS_EXEC (k--(k+2)) THEN
  W(fun (asl,w) ->
    let s = rand w in
    let x20 = mk_comb(`read X20:armstate->int64`,s) in
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = x20
      then ASSUME_TAC(REWRITE_RULE[GSYM WORD_ADD] th) else NO_TAC)) THEN
  SUBGOAL_THEN `count < 256` ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
    let s = rand w in
    let x1 = mk_comb(`read X1:armstate->int64`,s) in
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = x1
      then ASSUME_TAC(REWRITE_RULE[MATCH_MP S2N_SAS_ZX8_WORD
                                    (ASSUME `count < 256`)] th)
      else NO_TAC)) THEN
  ARM_STEPS_TAC S2N_SAS_EXEC [k+3; k+4] THEN
  SUBGOAL_THEN `count < 2 EXP 64 /\ i + 1 < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  TRY(SUBGOAL_THEN `i + 1 < count` ASSUME_TAC THENL
       [S2N_VAL_ARITH_TAC; ALL_TAC]) THEN
  TRY(SUBGOAL_THEN `~(i + 1 < count)` ASSUME_TAC THENL
       [S2N_VAL_ARITH_TAC; ALL_TAC]) THEN
  S2N_PC_TAC[MATCH_MP S2N_SAS_HI
    (CONJ (ASSUME `count < 2 EXP 64`) (ASSUME `i + 1 < 2 EXP 64`))];;

(* The ends of an iteration: the next scheme (the induction hypothesis as a  *)
(* big step, with the facts of its precondition at the current state) and    *)
(* the end of the loop (S2N_SAS_EXIT).                                       *)

let S2N_SAS_IH_CALL k =
  S2N_SAS_CT_NOW_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i + 1` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
        (concl th))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `j:num = i` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REWRITE_TAC[S2N_SAS_DEF `ok:num->bool`] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN S2N_VAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_sas_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_SAS_EXEC ("s"^string_of_int k);;

let S2N_SAS_EXIT_CALL k =
  MP_TAC(SPECL [`pc:num`; `stackpointer:int64`;
    `s2n_sig_fallback_gcc13_O2 ok
      (\i. (sch:num->int64) i = word(pc + data_s2n_rsa_pkcs1_sha1) \/
           sch i = word(pc + data_s2n_ecdsa_sha1)) sch (i + 1)`;
    `chosen:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `ra:int64`; `x19:int64`; `x20:int64`; `x21:int64`;
    `x22:int64`; `x23:int64`; `x24:int64`; `x25:int64`; `x26:int64`;
    `x27:int64`; `x29:int64`] S2N_SAS_EXIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_sas_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_SAS_EXEC ("s"^string_of_int k);;

(* The fallback register at the end of an iteration, as the fallback after   *)
(* the scheme i (from the update for a valid scheme, or unchanged)           *)

let S2N_SAS_X21_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let x21 = mk_comb(`read X21:armstate->int64`,s) in
    let tm = mk_eq(x21,
      `s2n_sig_fallback_gcc13_O2 ok
        (\i. (sch:num->int64) i = word(pc + data_s2n_rsa_pkcs1_sha1) \/
             sch i = word(pc + data_s2n_ecdsa_sha1)) sch (i + 1)`) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = x21 then
        SUBGOAL_THEN tm ASSUME_TAC THENL
         [REWRITE_TAC[th; S2N_SAS_CSEL; S2N_SAS_FALLBACK_SUC] THEN
          CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[GSYM DISJ_ASSOC];
          ALL_TAC]
      else NO_TAC));;

let S2N_SAS_LOOP = prove
 (S2N_SAS_LOOP_STMT,
  let run subs = S2N_RUN_TAC (S2N_SAS_EXEC,
   [layout "s2n_calculate_stacktrace", S2N_SAS_CS_CALL;
    layout "s2n_signature_scheme_validate_for_recv", S2N_SAS_RECV_CALL;
    layout "s2n_is_sig_scheme_valid_for_auth", S2N_SAS_AUTH_CALL;
    0x8ad80, S2N_SAS_SEARCH_CALL;
    0x8aea0, S2N_SAS_NEXT_CALL] @ subs) in
  let okfact =
    (* ok i or ~ok i from the case facts *)
    W(fun (asl,w) ->
      let okth = SPEC `i:num` (S2N_SAS_DEF `ok:num->bool`) in
      let rth = REWRITE_RULE (map snd asl) okth in
      ASSUME_TAC rth) in
  let start =
    REWRITE_TAC[s2n_sas_frame_gcc13_O2;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    TRY(FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(kex:int64 = word 0)`
      then FIRST_ASSUM(fun kth ->
             if concl kth = `~(kex:int64 = word 0)`
             then ASSUME_TAC(MP th kth) else NO_TAC)
      else NO_TAC)) THEN
    S2N_SAS_CT_FACTS_TAC `s0:armstate` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `sarr:int64`)) (concl th) &&
      can (find_term ((=) `s0:armstate`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `read (memory :> bytes64 (word_add sarr (word (8 * val (word i:int64)))))
           s0 = sch i`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `val(word i:int64) = i` SUBST1_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        S2N_VAL_ARITH_TAC;
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    TRY(FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `curve:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    TRY(FIRST_ASSUM(fun th -> if concl th = `R(i:num):bool` then
      ASSUME_TAC(EQ_MP (SPEC `i:num` (S2N_SAS_DEF `R:num->bool`)) th)
      else NO_TAC)) THEN
    TRY(FIRST_ASSUM(fun th -> if concl th = `A(i:num):bool` then
      ASSUME_TAC(EQ_MP (SPEC `i:num` (S2N_SAS_DEF `A:num->bool`)) th)
      else NO_TAC)) THEN
    TRY(FIRST_ASSUM(fun th -> if concl th = `~R(i:num):bool` then
      ASSUME_TAC(REWRITE_RULE[SPEC `i:num` (S2N_SAS_DEF `R:num->bool`)] th)
      else NO_TAC)) THEN
    TRY(FIRST_ASSUM(fun th -> if concl th = `~A(i:num):bool` then
      ASSUME_TAC(REWRITE_RULE[SPEC `i:num` (S2N_SAS_DEF `A:num->bool`)] th)
      else NO_TAC)) THEN
    ABBREV_TAC `sc = (sch:num->int64) i` THEN
    ARM_STEPS_TAC S2N_SAS_EXEC [1] in
  (* The end of a path through the found code: the scheme i is chosen       *)
  let found_leaf =
    SUBGOAL_THEN `?j. j < count /\ ok j /\ MEM ((iana:num->int16) j) ss`
     (fun th -> REWRITE_TAC[th]) THENL
     [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] in
  (* The end of the loop after the last scheme                              *)
  let exit_leaf =
    SUBGOAL_THEN `count = i + 1` SUBST_ALL_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(?j. j < i + 1 /\ ok j /\ MEM ((iana:num->int16) j) ss)`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `j:num` THEN
      ASM_CASES_TAC `j:num = i` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
        STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `MEM:int16->int16 list->bool`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ok:num->bool`;
      `\i. (sch:num->int64) i = word(pc + data_s2n_rsa_pkcs1_sha1) \/
           sch i = word(pc + data_s2n_ecdsa_sha1)`;
      `sch:num->int64`; `i + 1`] S2N_SIG_FALLBACK_GCC13_O2_EQ_0) THEN
    ANTS_TAC THENL
     [W(fun _ -> MESON_TAC[S2N_SAS_DEF `ok:num->bool`]); ALL_TAC] THEN
    DISCH_THEN(fun eq0 ->
      SUBGOAL_THEN `(?j. j < i + 1 /\ (ok:num->bool) j) <=>
                    ~(s2n_sig_fallback_gcc13_O2 ok
                       (\i. (sch:num->int64) i =
                            word(pc + data_s2n_rsa_pkcs1_sha1) \/
                            sch i = word(pc + data_s2n_ecdsa_sha1)) sch
                       (i + 1) =
                      word 0)`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[eq0] THEN MESON_TAC[]; ALL_TAC]) THEN
    ASM_CASES_TAC `s2n_sig_fallback_gcc13_O2 ok
                     (\i. (sch:num->int64) i =
                          word(pc + data_s2n_rsa_pkcs1_sha1) \/
                          sch i = word(pc + data_s2n_ecdsa_sha1)) sch (i + 1) =
                    word 0` THEN
    FIRST_X_ASSUM(fun cth ->
      RULE_ASSUM_TAC(fun th -> if is_cond(concl th)
                               then REWRITE_RULE[cth] th else th) THEN
      ASSUME_TAC cth) THEN
    S2N_FINAL_TAC in
  (* An iteration: the case splits on the scheme, then the paths            *)
  let iter final_subs leaf =
    SUBGOAL_THEN `i < count` ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `i < 256` ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    let done_tac = NO_TAC in
    let path =
      okfact THEN start THEN run final_subs THEN leaf THEN done_tac in
    ASM_CASES_TAC `sch(i:num) = word 0:int64` THENL
     [path;
      ASM_CASES_TAC `(R:num->bool) i` THENL
       [ASM_CASES_TAC `(A:num->bool) i` THENL
         [ASM_CASES_TAC `MEM ((iana:num->int16) i) ss` THENL
           [okfact THEN start THEN run [] THEN found_leaf THEN done_tac;
            path];
          path];
        path]] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let ths = CONJUNCTS rest in
    let isdef th = let c = concl th in is_forall c &&
      (let b = snd(dest_forall c) in is_iff b &&
       mem (fst(strip_comb(lhand b)))
           [`R:num->bool`; `A:num->bool`; `ok:num->bool`]) in
    let defs,others = partition isdef ths in
    (fun g -> s2n_sas_defs := defs; ALL_TAC g) THEN
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY STRIP_ASSUME_TAC others) THEN
  ASM_CASES_TAC `kex:int64 = word 0` THEN
  TRY(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(kex:int64 = word 0)`
    then FIRST_ASSUM(fun kth ->
           if concl kth = `~(kex:int64 = word 0)`
           then STRIP_ASSUME_TAC(MP th kth) else NO_TAC)
    else NO_TAC)) THEN
  INDUCT_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THENL
   [iter [0x8aeb4, (fun k -> S2N_SAS_X21_TAC THEN S2N_SAS_EXIT_CALL k)]
         exit_leaf;
    iter [0x8ad58, (fun k -> S2N_SAS_X21_TAC THEN S2N_SAS_IH_CALL k)]
         S2N_FINAL_TAC;
    iter [0x8aeb4, (fun k -> S2N_SAS_X21_TAC THEN S2N_SAS_EXIT_CALL k)]
         exit_leaf;
    iter [0x8ad58, (fun k -> S2N_SAS_X21_TAC THEN S2N_SAS_IH_CALL k)]
         S2N_FINAL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main proof: the paths by the NULL pointers, the mode, the RSA key     *)
(* exchange, the version (s2n_signature_algorithms_get_legacy_default), the  *)
(* results of s2n_connection_get_signature_preferences and the count, and    *)
(* then the loop (S2N_SAS_LOOP) from the scheme 0.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_SAS_STACK_NONZERO = prove
 (`!sp:int64 a b.
     aligned 16 sp /\ b <= a /\ a < 2 EXP 64 /\ ~((a - b) MOD 16 = 0)
     ==> ~(word_add (word_sub sp (word a)) (word b) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add (word_sub sp (word a)) (word b):int64 =
                word_sub sp (word(a - b))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[WORD_SUB_EQ_0] THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (sp:int64)` THEN ASM_REWRITE_TAC[aligned] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(a - b) MOD 2 EXP 64 = a - b` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[DIVIDES_MOD; ARITH_EQ]);;

let S2N_SAS_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_SAS_NONZERO_TAC =
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 112)) (word 104):int64 = word 0)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SAS_STACK_NONZERO THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

let S2N_SAS_GSP_CALL k =
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_SAS_EXEC,
    S2N_CONNECTION_GET_SIGNATURE_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`;
    `word_add (word_sub stackpointer (word 112)) (word 104):int64`;
    `config:int64`; `override:int64`; `cpolicy:int64`; `prefs:int64`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_SAS_LEGACY_CALL k =
  W(fun (asl,w) ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (mk_eq(mk_comb(`read W1:armstate->int32`,s),`mode:int32`))
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV THEN
      NO_TAC;
      ALL_TAC] THEN
    let e = S2N_SAS_REGVAL k `read X2:armstate->int64` asl in
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_SAS_EXEC,
     S2N_SIGNATURE_ALGORITHMS_GET_LEGACY_DEFAULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`conn:int64`; `mode:int32`; e; `secure:int64`; `cs:int64`;
      `auth:int32`; `ptype:int32`; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);;

(* Byte zero extensions and the condition HI after CMP with #32 (the test    *)
(* of the version for the legacy default)                                    *)

let S2N_SAS_ZX8_64_32 = prove
 (`!b:byte. word_zx(word_zx b:int64):int32 = word_zx b`,
  GEN_TAC THEN MATCH_MP_TAC S2N_SAS_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_SAS_ZX8_VAL = prove
 (`!b:byte. val(word_zx b:int32) = val b`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_SAS_HI32 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 32:int32`] S2N_WORD_HI_LEMMA));;

(* A count of schemes that is not 0, as the byte that the code tests         *)

let S2N_SAS_COUNT_NZ = prove
 (`!n. n < 256 /\ ~(n = 0)
       ==> ~(word n:byte = word 0) /\ ~(word n:int32 = word 0) /\
           ~(word n:int64 = word 0)`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_8; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `n < 2 EXP 8 /\ n < 2 EXP 32 /\ n < 2 EXP 64`
   STRIP_ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* The structure s2n_rsa (the RSA key exchange) is not at address 0          *)

let S2N_SAS_RSA_NZ = prove
 (`!pc. aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
        ==> ~(word 0:int64 = word(pc + data_s2n_rsa))`,
  GEN_TAC THEN REWRITE_TAC[aligned; DIMINDEX_64] THEN STRIP_TAC THEN
  SUBGOAL_THEN `pc < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `pc + libs2n_size <= 2 EXP 64` THEN ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `4096 divides val(word pc:int64)` THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_64] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `4096 divides data_s2n_rsa` MP_TAC THENL
   [MATCH_MP_TAC DIVIDES_ADD_REVR THEN EXISTS_TAC `pc:num` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `2 EXP 64` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[DIVIDES_MOD]];
    REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* The hypothesis that defines ok, kept out of the assumptions               *)

let s2n_sas_okhyp = ref ([]:thm list);;

(* The data predicate at the entry, from the facts of the precondition       *)

let S2N_SAS_DATA0_TAC =
  SUBGOAL_THEN
   `s2n_sas_data_gcc13_O2 conn config sarr count sch iana hash alg minv maxv
     lnid curve cnid ex wc em wm dc pk ch hd hpt hnid ss s0`
   ASSUME_TAC THENL
   [REWRITE_TAC[s2n_sas_data_gcc13_O2] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

(* The data predicate at the state before step k, from that at s0 and the    *)
(* frame so far                                                              *)

let S2N_SAS_DATA_NOW_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let ct = `s2n_sas_data_gcc13_O2 conn config sarr count sch iana hash alg
             minv maxv lnid curve cnid ex wc em wm dc pk ch hd hpt hnid ss` in
  SUBGOAL_THEN (mk_comb(ct,s)) ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `config:int64`; `sarr:int64`; `count:num`;
      `sch:num->int64`; `iana:num->int16`; `hash:num->int32`;
      `alg:num->int32`; `minv:num->byte`; `maxv:num->byte`;
      `lnid:num->int16`; `curve:num->int64`; `cnid:num->int32`; `ex:byte`;
      `wc:byte`; `em:num->int64`; `wm:num->int64`; `dc:num->int64`;
      `pk:num->int64`; `ch:num->int64`; `hd:num->int64`; `hpt:num->int32`;
      `hnid:num->int32`; `ss:int16 list`; `stackpointer:int64`;
      `tlsb:int64`] S2N_SAS_DATA_PRESERVED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      TRY NONOVERLAPPING_TAC THEN TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
      NO_TAC;
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `s0:armstate` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[s2n_sas_frame_gcc13_O2;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      S2N_MONOTONE_MAYCHANGE_TAC];
    ALL_TAC];;

(* The loop from the scheme 0, at 0x8ad58, as a big step                     *)

let S2N_SAS_LOOP_CALL k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM WORD_ADD] o
    check (fun th -> is_eq(concl th) &&
      lhand(concl th) = mk_comb(`read X23:armstate->int64`,s))) THEN
  S2N_SAS_DATA_NOW_TAC k THEN
  W(fun (asl,w) ->
  let chosen = S2N_SAS_REGVAL (k) `read X22:armstate->int64` asl in
  MP_TAC(ISPECL [`conn:int64`; `secure:int64`; `cs:int64`; `mode:int32`;
    `v:byte`; `kex:int64`; `auth:int32`; `eph:byte`; `config:int64`;
    `cflags:byte`; `fflags:byte`; `prefs:int64`; `count:num`;
    `sarr:int64`; `sch:num->int64`; `iana:num->int16`;
    `hash:num->int32`; `alg:num->int32`; `minv:num->byte`;
    `maxv:num->byte`; `lnid:num->int16`; `curve:num->int64`;
    `cnid:num->int32`; `ex:byte`; `wc:byte`; `em:num->int64`;
    `wm:num->int64`; `dc:num->int64`; `pk:num->int64`; `ch:num->int64`;
    `hd:num->int64`; `hpt:num->int32`; `hnid:num->int32`;
    `ss:int16 list`; `ok:num->bool`;
    `\i. s2n_sig_scheme_recv_ok_gcc13_O2 v
          (bit 2 (cflags:byte) \/ bit 1 (fflags:byte))
          ((minv:num->byte) i) ((maxv:num->byte) i) ((hash:num->int32) i)
          ((alg:num->int32) i)`;
    `\i. s2n_sig_auth_error_gcc13_O2 v mode auth kex eph
          ((alg:num->int32) i) ((lnid:num->int16) i) ((cnid:num->int32) i)
          (\t. s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t))
          pk ch hd hpt hnid = 0`;
    chosen;
    `s2n_sas_data_gcc13_O2 conn config sarr count sch iana hash alg minv
      maxv lnid curve cnid ex wc em wm dc pk ch hd hpt hnid ss`;
    `pc:num`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `returnaddress:int64`;
    `x19_init:int64`; `x20_init:int64`; `x21_init:int64`;
    `x22_init:int64`; `x23_init:int64`; `x24_init:int64`;
    `x25_init:int64`; `x26_init:int64`; `x27_init:int64`;
    `x29_init:int64`] S2N_SAS_LOOP)) THEN
  ANTS_TAC THENL
   [CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ALL] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [NONOVERLAPPING_TAC;
           (* the validity from the hypothesis of the statement *)
           W(fun _ -> REWRITE_TAC[hd !s2n_sas_okhyp;
                                  s2n_sig_scheme_ok_gcc13_O2] THEN
                      ASM_REWRITE_TAC[] THEN NO_TAC);
           (* the preservation of the data by the frame of the loop *)
           MATCH_MP_TAC S2N_SAS_DATA_PRESERVED THEN
           ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
           TRY NONOVERLAPPING_TAC THEN
           TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN NO_TAC;
           REWRITE_TAC[] THEN NO_TAC;
           FIRST_ASSUM MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`count - 1`; `0`]) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [ASM_ARITH_TAC; ARITH_TAC]; ALL_TAC] THEN
  REWRITE_TAC[s2n_sas_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_sig_fallback_gcc13_O2] THEN
  ARM_BIGSTEP_TAC S2N_SAS_EXEC ("s"^string_of_int k);;

let S2N_SIGNATURE_ALGORITHM_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SIGNATURE_ALGORITHM_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let run = S2N_RUN_TAC (S2N_SAS_EXEC,
   [layout "s2n_calculate_stacktrace", S2N_SAS_CS_CALL;
    layout "s2n_connection_get_signature_preferences",
    (fun k -> S2N_SAS_NONZERO_TAC THEN S2N_SAS_GSP_CALL k);
    layout "s2n_signature_algorithms_get_legacy_default",
    S2N_SAS_LEGACY_CALL;
    0x8ad58, S2N_SAS_LOOP_CALL]) in
  let branch =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SAS_ZX8_64_32; S2N_SAS_HI32;
               NOCARRY_WORD_SUB; S2N_SAS_ZX8_VAL] THEN
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_SUB_0; NOT_LT] in
  let path data =
    REPEAT STRIP_TAC THEN S2N_SAS_VALS_TAC THEN
    ABBREV_TAC `pol = if override:int64 = word 0 then cpolicy:int64
                      else override` THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
    ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
    ENSURES_PRESERVED_TAC "x26_init" `X26` THEN
    ENSURES_PRESERVED_TAC "x27_init" `X27` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    (if data then S2N_SAS_DATA0_TAC else ALL_TAC) THEN
    run THEN REPEAT_N 8 (TRY(branch THEN run)) THEN
    S2N_FINAL_TAC THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN NO_TAC in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let bsplit t =
    ASM_CASES_TAC t THEN
    POP_ASSUM(fun th ->
      (if is_neg(concl th) then REWRITE_TAC[th]
       else REWRITE_TAC[EQT_INTRO th]) THEN ASSUME_TAC th) in
  (* After the version test: the paths by the results of                   *)
  (* s2n_connection_get_signature_preferences and the count                *)
  let main =
    bsplit `config:int64 = word 0` THENL [path false; ALL_TAC] THEN
    bsplit `override:int64 = word 0 /\ cpolicy:int64 = word 0` THENL
     [path false; ALL_TAC] THEN
    bsplit `prefs:int64 = word 0` THENL [path false; ALL_TAC] THEN
    ASM_CASES_TAC `count = 0` THENL
     [ASM_REWRITE_TAC[LT] THEN path false;
      FIRST_ASSUM(fun th -> if concl th = `~(count = 0)` then
        STRIP_ASSUME_TAC(MATCH_MP S2N_SAS_COUNT_NZ
          (CONJ (ASSUME `count < 256`) th)) else NO_TAC) THEN
      bsplit `kex:int64 = word 0` THENL
       [ASSUME_TAC(MATCH_MP S2N_SAS_RSA_NZ
          (CONJ (ASSUME `aligned 4096 (word pc:int64)`)
                (ASSUME `pc + libs2n_size <= 2 EXP 64`))) THEN
        path true;
        path true]] in
  let legacy_or_main legacy =
    bsplit `val(v:byte) <= 32` THENL [legacy; main] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `secure:int64`; `cs:int64`;
    `mode:int32`; `v:byte`; `kex:int64`; `auth:int32`; `eph:byte`;
    `cur:int64`; `ptype:int32`; `config:int64`; `override:int64`;
    `cpolicy:int64`; `prefs:int64`; `count:num`; `sarr:int64`;
    `sch:num->int64`; `iana:num->int16`; `hash:num->int32`;
    `alg:num->int32`; `minv:num->byte`; `maxv:num->byte`;
    `lnid:num->int16`; `curve:num->int64`; `cnid:num->int32`;
    `cflags:byte`; `fflags:byte`; `ex:byte`; `wc:byte`; `em:num->int64`;
    `wm:num->int64`; `dc:num->int64`; `pk:num->int64`; `ch:num->int64`;
    `hd:num->int64`; `hpt:num->int32`; `hnid:num->int32`;
    `ss:int16 list`; `ok:num->bool`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_sig_scheme_slot_gcc13_O2] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let cnt,rest = CONJ_PAIR rest in
    let len,rest = CONJ_PAIR rest in
    let okh,rest = CONJ_PAIR rest in
    (fun g -> s2n_sas_okhyp := [okh]; ALL_TAC g) THEN
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC cnt THEN ASSUME_TAC len THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  split `conn:int64 = word 0` THENL [path false; ALL_TAC] THEN
  split `secure:int64 = word 0` THENL [path false; ALL_TAC] THEN
  split `cs:int64 = word 0` THENL [path false; ALL_TAC] THEN
  bsplit `mode:int32 = word 1` THENL
   [legacy_or_main
     (bsplit `ptype = word 0 \/ ptype = word 1 \/ ptype = word 2:int32`
      THEN path false);
    bsplit `mode:int32 = word 0` THENL
     [bsplit `kex:int64 = word(pc + data_s2n_rsa)` THENL
       [bsplit `cur:int64 = word(pc + data_s2n_null_sig_scheme)` THEN
        path false;
        legacy_or_main (path false)];
      legacy_or_main (path false)]]);;
