(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Lemmas of the proof of the call of s2n_read_full_record of                *)
(* s2n_handshake_read_io (s2n_rio_rd_tls_proof.ml) that have no code or      *)
(* invariant in them:                                                        *)
(*  - the lift of a callee theorem whose ghosts are functions of the state  *)
(*    s0 at which they are read, to a statement at that state;               *)
(*  - the contracts of the digest group and of the AEAD open of AWS-LC with  *)
(*    a decoder that is a function of the decoder of the contract (the       *)
(*    frame of AWS-LC's region keeps the observation as it keeps the         *)
(*    decoder), and the contracts of nanosleep and RAND_public_bytes at a    *)
(*    larger window of stack.                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_callees_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_public_random_data_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono3_proof.ml";;
needs "common/tls13_server_trace.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_lift.ml";;

let rrt_has_const n tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = n)) tm;;

(* prove a goal with assumptions by a tactic, as prove does for a goal
   without (usable when a theorem is assumed: no VALID check) *)

let rrt_prove (asl:(string*thm) list) (c:term) (tac:tactic) : thm =
  let gs = mk_goalstate (asl,c) in
  let (_,sgs,just) = by tac gs in
  if sgs = [] then just null_inst []
  else failwith "rrt_prove: unsolved goals";;

let rrt_term_size (t:term) : int =
  let rec sz t = match t with
      Comb(l,r) -> sz l + sz r + 1 | Abs(_,b) -> sz b + 1 | _ -> 1 in
  sz t;;


let S2N_RRT_LIFT = prove
 (`!step (P:A->bool) (a:A->bool) (P':A->A->bool) Q (Q':A->A->bool)
    (C:A->A->bool) (C':A->A->A->bool).
     (!s. P s ==> a s /\ P' s s) /\
     (!s0. a s0 ==> ensures step (P' s0) (Q' s0) (C' s0)) /\
     (!s s'. P s /\ Q' s s' /\ C' s s s' ==> Q s' /\ C s s')
     ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "H1")
    (CONJUNCTS_THEN2 (LABEL_TAC "H2") (LABEL_TAC "H3"))) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A->bool) s /\ (P':A->A->bool) s s` STRIP_ASSUME_TAC THENL
   [USE_THEN "H1" (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  USE_THEN "H2" (MP_TAC o SPEC `s:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s':A` THEN BETA_TAC THEN STRIP_TAC THEN
  USE_THEN "H3" (MP_TAC o SPECL [`s:A`; `s':A`]) THEN ASM_MESON_TAC[]);;

let S2N_RRT_LIFTX = prove
 (`!step (P:A->bool) (W:B->A->bool) (P':B->A->A->bool) Q (Q':B->A->A->bool)
    (C:A->A->bool) (C':B->A->A->A->bool).
     (!s. P s ==> ?w. W w s /\ P' w s s) /\
     (!w s0. W w s0 ==> ensures step (P' w s0) (Q' w s0) (C' w s0)) /\
     (!w s s'. P s /\ W w s /\ Q' w s s' /\ C' w s s s' ==> Q s' /\ C s s')
     ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "H1")
    (CONJUNCTS_THEN2 (LABEL_TAC "H2") (LABEL_TAC "H3"))) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?w:B. (W:B->A->bool) w s /\ (P':B->A->A->bool) w s s`
    (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THENL
   [USE_THEN "H1" (fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually step (\s':A. (Q':B->A->A->bool) w s s' /\
                           (C':B->A->A->A->bool) w s s s') s`
  MP_TAC THENL
   [USE_THEN "H2" (MP_TAC o SPECL [`w:B`; `s:A`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s':A` THEN BETA_TAC THEN STRIP_TAC THEN
  USE_THEN "H3" (MP_TAC o SPECL [`w:B`; `s:A`; `s':A`]) THEN
  ASM_MESON_TAC[]);;

let S2N_RRT_ENSURES_POST = prove
 (`!(P:A->bool) C Q Q'.
     (!x. Q x ==> Q' x) ==> ensures step P Q C ==> ensures step P Q' C`,
  MESON_TAC[ENSURES_POSTCONDITION_THM]);;

(* ===== decoder coarsening for the AEAD open contract; windows ===== *)
let S2N_RRT_AEAD_FRAME_KO = prove
 (`!aeadv blkv cipv (ko1:num->K) (ko2:num->J) m xa xb xc m'.
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     aead_frame aeadv blkv cipv ko1 m xa xb xc m'
     ==> aead_frame aeadv blkv cipv ko2 m xa xb xc m'`,
  REWRITE_TAC[aead_frame] THEN MESON_TAC[]);;

let S2N_RRT_AEAD_OPEN_KO = prove
 (`!f ea el ev sk ka kl (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (ko1:num->K) (ko2:num->J)
    (OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option).
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_aead_ctx_open_contract f ea el ev sk ka kl aeadv blkv cipv ko1 OPEN
     ==> evp_aead_ctx_open_contract f ea el ev sk ka kl aeadv blkv cipv ko2
           OPEN`,
  REPEAT GEN_TAC THEN REWRITE_TAC[evp_aead_ctx_open_contract] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun h ->
    if is_forall(concl h) && rrt_has_const "ensures" (concl h)
    then MP_TAC(SPEC_ALL h) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC S2N_RRT_ENSURES_POST THEN
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_MESON_TAC[S2N_RRT_AEAD_FRAME_KO]);;

let S2N_RRT_NANOSLEEP_WINDOW = prove
 (`!f ea el ev sk w.
     sk <= w /\ nanosleep_contract f ea el ev sk
     ==> nanosleep_contract f ea el ev w`,
  S2N_SKM_CONTRACT_TAC nanosleep_contract);;

let S2N_RRT_RAND_WINDOW = prove
 (`!f ea el ev sk w ka kl (ko:num->R).
     sk <= w /\ rand_public_bytes_contract f ea el ev sk ka kl ko
     ==> rand_public_bytes_contract f ea el ev w ka kl ko`,
  S2N_SKM_CONTRACT_TAC rand_public_bytes_contract);;

let S2N_RRT_MD_FRAME_KO = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko1:num->K) (ko2:num->J) m p m'.
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_md_ctx_frame mdr ko1 m p m'
     ==> evp_md_ctx_frame mdr ko2 m p m'`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let rrt_md_ko_tac cdef =
  REPEAT GEN_TAC THEN REWRITE_TAC[cdef] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun h ->
    if is_forall(concl h) && rrt_has_const "ensures" (concl h)
    then MP_TAC(SPEC_ALL h) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC S2N_RRT_ENSURES_POST THEN
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_MESON_TAC[S2N_RRT_MD_FRAME_KO];;

let S2N_RRT_MD_COPY_KO = prove
 (`!f ea el ev sk ka kl (mdr:num->int64->num->byte list->bool)
    (ko1:num->K) (ko2:num->J).
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_md_ctx_copy_ex_contract f ea el ev sk ka kl mdr ko1
     ==> evp_md_ctx_copy_ex_contract f ea el ev sk ka kl mdr ko2`,
  rrt_md_ko_tac evp_md_ctx_copy_ex_contract);;

let S2N_RRT_MD_UPDATE_KO = prove
 (`!f ea el ev sk ka kl (mdr:num->int64->num->byte list->bool)
    (ko1:num->K) (ko2:num->J).
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_digestupdate_contract f ea el ev sk ka kl mdr ko1
     ==> evp_digestupdate_contract f ea el ev sk ka kl mdr ko2`,
  rrt_md_ko_tac evp_digestupdate_contract);;

let S2N_RRT_MD_FINAL_KO = prove
 (`!f ea el ev sk ka kl (mdr:num->int64->num->byte list->bool)
    (ko1:num->K) (ko2:num->J) (H:num->byte list->byte list) HL.
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_digestfinal_ex_contract f ea el ev sk ka kl mdr ko1 H HL
     ==> evp_digestfinal_ex_contract f ea el ev sk ka kl mdr ko2 H HL`,
  rrt_md_ko_tac evp_digestfinal_ex_contract);;

let S2N_RRT_MD_XOF_KO = prove
 (`!f ea el ev sk ka kl (mdr:num->int64->num->byte list->bool)
    (ko1:num->K) (ko2:num->J) (H:num->byte list->byte list) HL.
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_digestfinalxof_contract f ea el ev sk ka kl mdr ko1 H HL
     ==> evp_digestfinalxof_contract f ea el ev sk ka kl mdr ko2 H HL`,
  rrt_md_ko_tac evp_digestfinalxof_contract);;


(* ===== the wire of one record more ===== *)

let s2n_rrt_rec_ok = new_definition
 `s2n_rrt_rec_ok (P:tls_prims) (c:int16) (ss:byte list)
    (msh:(byte list)list) (sn:num) (ty:byte) (d:byte list) (p:bool)
    (r:byte list) <=>
    (ty = word 22 \/ ty = word 20 /\ d = [word 1] \/
     ty = word 21 /\ LENGTH d = 2 /\ EL 1 d = word 90) /\
    (if p then tls_unprotect (tls_p_OPEN P) (tls_suite_aead c)
         (tls_c_hs_key P c ss msh) (tls_c_hs_iv P c ss msh) sn r ty d
     else (?v. r = tls_record (ty,v,d) /\ LENGTH d <= 17535))`;;

let rrt_wire_pre_tac =
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `r0:byte list` (X_CHOOSE_THEN `R1:byte list`
       (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)))) ASSUME_TAC) THEN
  EXISTS_TAC `r0:byte list` THEN EXISTS_TAC `APPEND R1 (r:byte list)` THEN
  ASM_REWRITE_TAC[APPEND_ASSOC];;

let S2N_RRT_WIRE_APPEND = prove
 (`!P c ss msh (ri:tls_rec list) (R0:byte list) (sn:num) ty d p r.
     tls_wire_in P c ss msh sn ri R0 /\
     s2n_rrt_rec_ok P c ss msh (sn + LENGTH (FILTER tls_rec_prot ri))
                    ty d p r
     ==> tls_wire_in P c ss msh sn (APPEND ri [TlsRec ty d p])
                     (APPEND R0 r)`,
  REPEAT GEN_TAC THEN SPEC_TAC (`R0:byte list`,`R0:byte list`) THEN
  SPEC_TAC(`sn:num`,`sn:num`) THEN
  SPEC_TAC(`ri:tls_rec list`,`ri:tls_rec list`) THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_wire_in; APPEND; FILTER; LENGTH; ADD_CLAUSES;
                s2n_rrt_rec_ok] THEN
    MAP_EVERY X_GEN_TAC [`sn:num`; `R0:byte list`] THEN
    DISCH_THEN(fun th ->
      let (a,b) = CONJ_PAIR th in SUBST_ALL_TAC a THEN ASSUME_TAC b) THEN
    EXISTS_TAC `r:byte list` THEN EXISTS_TAC `[]:byte list` THEN
    ASM_REWRITE_TAC[APPEND_NIL; APPEND; tls_wire_in];
    ALL_TAC] THEN
  STRUCT_CASES_TAC (SPEC `h:tls_rec` (cases "tls_rec")) THEN
  MAP_EVERY X_GEN_TAC [`sn:num`; `R0:byte list`] THEN
  REWRITE_TAC[tls_wire_in; APPEND; FILTER; tls_rec_prot] THEN
  BOOL_CASES_TAC `a2:bool` THEN REWRITE_TAC[COND_CLAUSES; LENGTH] THENL
   [rrt_wire_pre_tac THEN
    SUBGOAL_THEN `(sn + 1) + LENGTH (FILTER tls_rec_prot (t:tls_rec list)) =
                  sn + SUC (LENGTH (FILTER tls_rec_prot t))` ASSUME_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`sn + 1`; `R1:byte list`]) THEN
    ASM_REWRITE_TAC[];
    rrt_wire_pre_tac THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`sn:num`; `R1:byte list`]) THEN
    ASM_REWRITE_TAC[]]);;

(* ===== bounds of live blocks and of the regions of the allocator ===== *)

let S2N_RRT_EX_BOUNDS = prove
 (`!(regions:(int64#num)list) (p:int64) n.
     ALL (nonoverlapping (word 0,1)) regions /\
     EX (contained (p,n)) regions /\ 0 < n
     ==> 0 < val p /\ val p + n <= 2 EXP 64`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `l:num`] THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`p:int64`; `n:num`; `a:int64`; `l:num`]
             ALLOC_IB_CONTAINED_SIMPLE) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ALLOC_IB_NOWRAP]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th))) THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_RRT_LIVE_BOUNDS = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    alloc free (h:H) (s:armstate) (p:int64) (n:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h) /\ 0 < n /\
     ALL (nonoverlapping (word 0,1)) regions
     ==> ~(p = word 0) /\ val p + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
    `p:int64`; `n:num`] S2N_RIO_LIVE_REGION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `p:int64`; `n:num`]
           S2N_RRT_EX_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_binary "<" (concl th))) THEN
  ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC);;

let S2N_RRT_NULL_REGIONS = prove
 (`!(R:(int64#num)list).
     ALL (nonoverlapping (word 0,4096)) R
     ==> ALL (nonoverlapping (word 0,1)) R`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [POP_ASSUM_LIST(fun ths -> MP_TAC(el 1 ths)) THEN
    SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `l:num`] THEN DISCH_TAC THEN
    MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`word 0:int64`; `4096`; `a:int64`; `l:num`] THEN
    ASM_REWRITE_TAC[CONTAINED_REFL] THEN
    MP_TAC(SPECL [`word 0:int64`; `0`; `1`; `4096`] S2N_HSL_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; DISCH_THEN ACCEPT_TAC];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ===== the slots of the imports and of the static data (loader) ===== *)

let S2N_RRT_ENV_GOTS = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + 1047856))) s =
         imp "__tls_get_addr" /\
         read (memory :> bytes64(word(pc + 1047032))) s =
         imp "__errno_location" /\
         read (memory :> bytes64(word(pc + 1047848))) s =
         imp "memmove" /\
         read (memory :> bytes64(word(pc + 1048016))) s =
         imp "memset" /\
         read (memory :> bytes64(word(pc + 1046064))) s =
         imp "nanosleep" /\
         read (memory :> bytes64(word(pc + 1046720))) s =
         imp "RAND_public_bytes" /\
         read (memory :> bytes64(word(pc + 1046952))) s =
         imp "EVP_MD_CTX_md" /\
         read (memory :> bytes64(word(pc + 1048032))) s =
         imp "EVP_MD_CTX_size" /\
         read (memory :> bytes64(word(pc + 1047744))) s =
         imp "EVP_DigestFinal_ex" /\
         read (memory :> bytes64(word(pc + 1047160))) s =
         imp "EVP_DigestFinalXOF" /\
         read (memory :> bytes64(word(pc + 1046800))) s =
         imp "EVP_MD_CTX_copy_ex" /\
         read (memory :> bytes64(word(pc + 1047984))) s =
         imp "EVP_DigestUpdate" /\
         read (memory :> bytes64(word(pc + 1046632))) s =
         imp "EVP_AEAD_CTX_open" /\
         read (memory :> bytes64(word(pc + 1047304))) s =
         imp "malloc" /\
         read (memory :> bytes64(word(pc + 1047736))) s =
         imp "free"`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xffd30; 0xff9f8; 0xffd28; 0xffdd0;
                                  0xff630; 0xff8c0; 0xff9a8; 0xffde0;
                                  0xffcc0; 0xffa78; 0xff910; 0xffdb0;
                                  0xff868; 0xffb08; 0xffcb8]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

let S2N_RRT_ENV_STATICS = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + 1048336))) s =
         word(pc + 1017784) /\
             read (memory :> bytes64(word(pc + 1017784 + 8))) s =
         word(pc + 230320) /\
             read (memory :> bytes64(word(pc + 1017680 + 32))) s =
         word(pc + 203728) /\
             read (memory :> bytes64(word(pc + 1017680 + 16))) s =
         word(pc + 203940) /\
             read (memory :> bytes64(word(pc + 1017680 + 24))) s =
         word(pc + 205392)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xfff10; 0xf87c0; 0xf8770; 0xf8760;
                                  0xf8768]) th))
    else NO_TAC) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[WORD_ADD] THEN MESON_TAC[]);;
