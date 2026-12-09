(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_key_share_recv meets the generalized contract of the recv      *)
(* callbacks of s2n_extension_recv_gen_spec.ml, in the instance of           *)
(* s2n_client_key_share_recv_gen_kv_spec.ml (the proof of                    *)
(* s2n_client_key_share_recv_gen_proof.ml for the theorem with the exact     *)
(* value of the client's key and the kept fields).                           *)
(*                                                                           *)
(* No code is simulated: the theorem of the function with its callees as     *)
(* contracts (s2n_client_key_share_recv_kv_spec.ml, an assumed spec here,    *)
(* and the only hypothesis of the result) is instantiated at the state of    *)
(* the contract, its frame is subsumed by the frame of the contract, and its *)
(* precondition and postcondition are related to those of the contract:      *)
(*  - the blocks of the caller are live, so they lie in the regions of the   *)
(*    allocator and are not at address 0, which the theorem needs to know    *)
(*    that they are apart from the blobs of the connection (an invariant of  *)
(*    the contract's states, added with ENSURES_PHI);                        *)
(*  - the separation facts of the theorem (its 3600 bytes of stack inside    *)
(*    the 65536 of the contract, the regions of the allocator, the           *)
(*    structures of the library and of the second region) follow from those  *)
(*    of the contract and from the environment hypothesis of the instance;   *)
(*  - six pieces of the connection are not in the frame of the function, so  *)
(*    they keep the bytes of cc: this invariant is added to the theorem      *)
(*    (ENSURES_FRAME_INVARIANT) and gives the keeping clause of the          *)
(*    instance;                                                              *)
(*  - the fields that the theorem reads (the connection's fields, the        *)
(*    slots of its curves and groups, the stuffer's cursors, the             *)
(*    configuration and the policy) are those of cc and of the environment;  *)
(*  - the postcondition of the theorem is a chain of the errors that the     *)
(*    data and the configuration determine, then the cases of success and    *)
(*    of the failures that the library may cause: each case is related to    *)
(*    the outcome that the instance allows. In the cases of success the      *)
(*    new clauses come from the conjuncts of the theorem: the value of the   *)
(*    key (S2N_CKSGK_CLAUSE_TAC: the reads of the curve and of the key are   *)
(*    fields of the bytes of the connection), the fields kept when a share   *)
(*    is kept (S2N_CKSGK_K3_KEPT_TAC; no share kept: the clause is vacuous), *)
(*    and the single share of a retried handshake, which is the negation of  *)
(*    the failure case that precedes the success cases.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_gen_kv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_helpers.ml";;

(* ------------------------------------------------------------------------- *)
(* A structure of the image, of the library's data or of the second region   *)
(* is apart from what these are apart from.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CKSGK_APART_ENV = prove
 (`!pc (xa:int64) xl (conn:int64) (sp:int64) (tlsb:int64) (stuffer:int64)
    (ka:int64) kl (regions:(int64#num)list) (r:int64#num).
     s2n_cksg_env_gcc13_O2 pc xa xl r /\
     ALL (nonoverlapping (word pc,libs2n_size))
      [conn,s2n_connection_size; word_sub sp (word 3600),3600;
       tlsb,libs2n_tls_size; stuffer,40; ka,kl] /\
     ALL (nonoverlapping (word(pc + libs2n_data),libs2n_data_size))
      [conn,s2n_connection_size; word_sub sp (word 3600),3600;
       tlsb,libs2n_tls_size; stuffer,40; ka,kl] /\
     ALL (nonoverlapping (xa,xl))
      [conn,s2n_connection_size; word_sub sp (word 3600),3600;
       tlsb,libs2n_tls_size; stuffer,40; ka,kl] /\
     ALL (nonoverlapping (word pc,libs2n_size)) regions /\
     ALL (nonoverlapping (word(pc + libs2n_data),libs2n_data_size)) regions /\
     ALL (nonoverlapping (xa,xl)) regions
     ==> s2n_ks_recv_apart_gcc13_O2 conn sp tlsb stuffer ka kl regions r`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_ks_recv_apart_gcc13_O2; s2n_cksg_env_gcc13_O2] THEN
  STRIP_TAC THENL
   [CONJ_TAC THEN
    S2N_ERGA_ALLC_TAC `word pc:int64` `(libs2n_size:num)` THEN
    ASM_REWRITE_TAC[];
    CONJ_TAC THEN
    S2N_ERGA_ALLC_TAC `word(pc + libs2n_data):int64`
                      `(libs2n_data_size:num)` THEN
    ASM_REWRITE_TAC[];
    CONJ_TAC THEN S2N_ERGA_ALLC_TAC `xa:int64` `xl:num` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pieces of the connection after the call, from the reads of them.      *)
(* ------------------------------------------------------------------------- *)

let S2N_CKSGK_KEEPS = prove
 (`!(conn:int64) cc s.
     read (memory :> bytes(conn,648)) s = s2n_elp_bytes_gcc13_O2 cc 0 648 /\
     read (memory :> bytes(word_add conn (word 664),104)) s =
     s2n_elp_bytes_gcc13_O2 cc 664 104 /\
     read (memory :> bytes(word_add conn (word 872),1156)) s =
     s2n_elp_bytes_gcc13_O2 cc 872 1156 /\
     read (memory :> bytes(word_add conn (word 2032),28)) s =
     s2n_elp_bytes_gcc13_O2 cc 2032 28 /\
     read (memory :> bytes(word_add conn (word 2064),2056)) s =
     s2n_elp_bytes_gcc13_O2 cc 2064 2056 /\
     read (memory :> bytes(word_add conn (word 4124),156)) s =
     s2n_elp_bytes_gcc13_O2 cc 4124 156
     ==> s2n_erg_keeps_gcc13_O2 s2n_cksg_kept_gcc13_O2 cc
          (read (memory :> bytes(conn,4280)) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_erg_keeps_gcc13_O2; s2n_cksg_kept_gcc13_O2; ALL] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`;
    `read (memory :> bytes(conn:int64,4280)) (s:armstate)`; `0`; `648`;
    `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`;
    `read (memory :> bytes(conn:int64,4280)) (s:armstate)`; `664`; `104`;
    `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`;
    `read (memory :> bytes(conn:int64,4280)) (s:armstate)`; `872`; `1156`;
    `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`;
    `read (memory :> bytes(conn:int64,4280)) (s:armstate)`; `2032`; `28`;
    `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`;
    `read (memory :> bytes(conn:int64,4280)) (s:armstate)`; `2064`; `2056`;
    `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`;
    `read (memory :> bytes(conn:int64,4280)) (s:armstate)`; `4124`; `156`;
    `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The state of the allocator for the empty KEM blobs of a fresh connection, *)
(* and the stack window of the theorem inside that of the contract.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CKSGK_HEAP_ZERO = prove
 (`!(live:H->(int64#num)list) h blocks.
     (!x. MEM x blocks ==> MEM x (live h)) /\
     (!p:int64 n:num. MEM (p,n) blocks ==> ~(p = word 0))
     ==> s2n_ks_recv_heap_gcc13_O2 live h blocks 0 0 0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_ks_recv_heap_gcc13_O2; ALL; s2n_blob_freeable;
              s2n_blobs_distinct; PAIRWISE; MAP; s2n_blobv_data;
              s2n_blobv_size; s2n_blobv_alloc; s2n_blobv_flags; MEM] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; FST] THEN ASM_MESON_TAC[]]);;

let S2N_CKSGK_STACK_EQ = prove
 (`!(sp:int64). word_sub sp (word 3600) =
                word_add (word_sub sp (word 65536)) (word 61936)`,
  GEN_TAC THEN CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The tactics of the proof.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The pieces of the connection that the function leaves, and the invariant  *)
(* J: they have the bytes of cc.                                             *)

let s2n_cksgk_pieces =
  [`memory :> bytes(conn:int64,648)`;
   `memory :> bytes(word_add (conn:int64) (word 664),104)`;
   `memory :> bytes(word_add (conn:int64) (word 872),1156)`;
   `memory :> bytes(word_add (conn:int64) (word 2032),28)`;
   `memory :> bytes(word_add (conn:int64) (word 2064),2056)`;
   `memory :> bytes(word_add (conn:int64) (word 4124),156)`];;

let s2n_cksgk_j =
  let lst = [`conn:int64`, 0, 648;
             `word_add (conn:int64) (word 664)`, 664, 104;
             `word_add (conn:int64) (word 872)`, 872, 1156;
             `word_add (conn:int64) (word 2032)`, 2032, 28;
             `word_add (conn:int64) (word 2064)`, 2064, 2056;
             `word_add (conn:int64) (word 4124)`, 4124, 156] in
  let s = `s:armstate` in
  let comp (a,k,l) =
    list_mk_comb(`read:(armstate,num)component->armstate->num`,
     [mk_comb(`(:>) memory:(int64->byte,num)component->
                            (armstate,num)component`,
        mk_comb(`bytes:int64#num->(int64->byte,num)component`,
                mk_pair(a,mk_small_numeral l))); s]) in
  let fact (a,k,l) =
    mk_eq(comp (a,k,l),
          list_mk_comb(`s2n_elp_bytes_gcc13_O2`,
                       [`cc:num`; mk_small_numeral k; mk_small_numeral l])) in
  mk_abs(s, list_mk_conj(map fact lst));;

(* A region of the connection that the frame of the function leaves is the   *)
(* same after the call: the frame is a sequence of regions and registers.    *)

let S2N_CKSGK_LEAF_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  W(fun (asl,w) ->
    let c = rand(rator(lhand w)) and s' = rand(lhand w) and s = rand(rand w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    MP_TAC pth THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC;
        ACCEPT_TAC mth];
      DISCH_THEN ACCEPT_TAC]);;

let S2N_CKSGK_CONTAINED_PIECE = prove
 (`!(a:int64) k l n. k + l <= n /\ n < 2 EXP 64
                     ==> contained (word_add a (word k),l) (a,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (a:int64) (word k)) a = word k`;
              VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_CKSGK_CONN_REGIONS_TAC =
  S2N_ERGA_ALLC_TAC `conn:int64` `4280` THEN CONJ_TAC THENL
   [FIRST [MATCH_MP_TAC S2N_ERGA_CONTAINED_SAME THEN ARITH_TAC;
           MATCH_MP_TAC S2N_CKSGK_CONTAINED_PIECE THEN CONJ_TAC THENL
            [ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]];
    FIRST_ASSUM ACCEPT_TAC];;

let S2N_CKSGK_REGIONS_LEAF_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  W(fun (asl,w) ->
    let c = rand(rator(lhand w)) and s' = rand(lhand w) and s = rand(rand w) in
    let (a,k) = dest_pair(rand(rand c)) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let rl = rand(rand(rator(rator(concl mth)))) in
    let pth = SPECL [a; k; rl; s; s']
                    (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES)) in
    MP_TAC pth THEN ANTS_TAC THENL
     [CONJ_TAC THENL [S2N_CKSGK_CONN_REGIONS_TAC; ACCEPT_TAC mth];
      DISCH_THEN ACCEPT_TAC]);;

let S2N_CKSGK_KEEP_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT(MATCH_MP_TAC SEQ_PRESERVES THEN CONJ_TAC) THEN
  FIRST [S2N_CKSGK_REGIONS_LEAF_TAC; S2N_CKSGK_LEAF_TAC];;

(* The reads of a field of the connection: from the bytes of the whole       *)
(* connection (a number), and the facts of the instance about its fields.    *)

let S2N_CKSGK_FIELD_TAC =
  REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN
  W(fun (asl,w) ->
    let rd = lhand w in
    let rd = if is_comb rd && (match rator rd with
                                 Const("word",_) -> true | _ -> false)
             then rand rd else rd in
    let s = rand rd in
    let cth = snd(find (fun (_,th) -> is_eq(concl th) &&
        lhand(concl th) = mk_comb(`read (memory :> bytes(conn:int64,4280))`,s))
        asl) in
    let (a,m) = dest_pair(rand(rand(rand(rator rd)))) in
    let k = if a = `conn:int64` then `0` else rand(rand a) in
    let side = mk_binop `(<=):num->num->bool`
                 (mk_binop `(+):num->num->num` k m) `4280` in
    let lth = TAC_PROOF((asl,side),
      FIRST [(CONV_TAC NUM_REDUCE_CONV THEN NO_TAC);
             (FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
                 Comb(Comb(Const("<",_),Var(_,_)),n) -> n = `4`
               | _ -> false)) THEN
              ARITH_TAC)]) in
    let th = MATCH_MP S2N_ERGA_READ_BYTES (CONJ cth lth) in
    let jtm = if is_numeral k then k else rand(rand k) in
    REWRITE_TAC[REWRITE_RULE[WORD_ADD_0] th] THEN
    FIRST [(ASM_REWRITE_TAC[WORD_VAL] THEN NO_TAC);
           FIRST_ASSUM(fun hth ->
             if is_forall(concl hth) &&
                can (find_term (fun t -> t = `s2n_elp_bytes_gcc13_O2`))
                    (concl hth)
             then
               MP_TAC(SPEC jtm hth) THEN
               ANTS_TAC THENL
                [FIRST_ASSUM ACCEPT_TAC;
                 DISCH_THEN(fun th2 ->
                   REWRITE_TAC[th2; WORD_VAL] THEN NO_TAC)]
             else NO_TAC)]);;

(* The separation facts of the structures that the instance reaches.         *)

let S2N_CKSGK_APART_FACT_TAC tm =
  SUBGOAL_THEN
   (mk_comb(`s2n_ks_recv_apart_gcc13_O2 conn stackpointer tlsb stuffer ka kl
              regions:int64#num->bool`, tm))
   (STRIP_ASSUME_TAC o REWRITE_RULE[s2n_ks_recv_apart_gcc13_O2]) THENL
   [MATCH_MP_TAC(SPECL [`pc:num`; `xa:int64`; `xl:num`] S2N_CKSGK_APART_ENV)
     THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC];;

let S2N_CKSGK_APART_TAC =
  MATCH_MP_TAC(SPECL [`pc:num`; `xa:int64`; `xl:num`] S2N_CKSGK_APART_ENV) THEN
  ASM_REWRITE_TAC[] THEN NO_TAC;;

let S2N_CKSGK_INST_TAC v nm =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> match t with Var(n,_) -> n = nm | _ -> false))
           (concl th) &&
       can (find_term (fun t -> is_const t &&
                                fst(dest_const t) = "s2n_cksg_env_gcc13_O2"))
           (concl th)
    then STRIP_ASSUME_TAC(MP (SPEC v th)
           (ASSUME (mk_binary "<"
              (v, if nm = "kg" then `nk:num` else `nc:num`))))
    else NO_TAC);;

(* A conjunct of the environment hypothesis, given its condition.            *)

let S2N_CKSGK_ENV_FACT_TAC cond =
  FIRST_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = cond &&
       can (find_term (fun t -> is_const t &&
                                fst(dest_const t) = "s2n_cksg_env_gcc13_O2"))
           (concl th)
    then STRIP_ASSUME_TAC(MP th (ASSUME cond)) else NO_TAC);;

(* The antecedent of the callee's theorem that is a conditional of the       *)
(* connection and the structures reached through the configuration.          *)

let S2N_CKSGK_NONOV_TAC =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_ERGA_NONOV_TAC;;

let S2N_CKSGK_REGIONS_TAC =
  REWRITE_TAC[ALLPAIRS; ALL] THEN REPEAT CONJ_TAC THEN S2N_ERGA_ALLREG_TAC;;

let S2N_CKSGK_ENV_TAC =
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (word pc:int64,libs2n_size))
     [(conn:int64),s2n_connection_size;
      word_sub (stackpointer:int64) (word 3600),3600;
      (tlsb:int64),libs2n_tls_size; (stuffer:int64),40; (ka:int64),kl]`
   ASSUME_TAC THENL [S2N_CKSGK_NONOV_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size))
     [(conn:int64),s2n_connection_size;
      word_sub (stackpointer:int64) (word 3600),3600;
      (tlsb:int64),libs2n_tls_size; (stuffer:int64),40; (ka:int64),kl]`
   ASSUME_TAC THENL [S2N_CKSGK_NONOV_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (xa:int64,xl))
     [(conn:int64),s2n_connection_size;
      word_sub (stackpointer:int64) (word 3600),3600;
      (tlsb:int64),libs2n_tls_size; (stuffer:int64),40; (ka:int64),kl]`
   ASSUME_TAC THENL [S2N_CKSGK_NONOV_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ERGA_ALLREG_TAC;
             S2N_CKSGK_NONOV_TAC;
             (ASM_ARITH_TAC THEN NO_TAC); (DISJ1_TAC THEN REFL_TAC);
             (REWRITE_TAC[] THEN NO_TAC);
             (MATCH_MP_TAC S2N_CKSGK_HEAP_ZERO THEN
              ASM_REWRITE_TAC[] THEN NO_TAC)]) THEN
  (* the structures reached through the configuration *)
  DISCH_TAC THEN
  S2N_CKSGK_ENV_FACT_TAC `~((config:int64) = word 0)` THEN
  S2N_CKSGK_APART_FACT_TAC `(config:int64,s2n_config_size)` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  (* the policy, the KEM groups and the ECC curves *)
  DISCH_TAC THEN
  S2N_CKSGK_ENV_FACT_TAC
   `~((override:int64) = word 0 /\ (cpolicy:int64) = word 0)` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    S2N_CKSGK_APART_TAC;
    S2N_CKSGK_APART_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    S2N_CKSGK_INST_TAC `j:num` "kg" THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; S2N_CKSGK_APART_TAC; S2N_CKSGK_APART_TAC;
      DISCH_TAC THEN
      S2N_CKSGK_ENV_FACT_TAC
       `~((kcv:num->int64) j = word 0) /\ ~((kkm:num->int64) j = word 0)` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; S2N_CKSGK_APART_TAC; S2N_CKSGK_APART_TAC]];
    DISCH_TAC THEN
    S2N_CKSGK_ENV_FACT_TAC `~((ep:int64) = word 0)` THEN
    REPEAT CONJ_TAC THENL
     [S2N_CKSGK_APART_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      S2N_CKSGK_INST_TAC `j:num` "cp" THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; S2N_CKSGK_APART_TAC; S2N_CKSGK_APART_TAC];
      FIRST_ASSUM ACCEPT_TAC]];;

(* The start: the intros of the contract and the live blocks are not at 0.   *)

let S2N_CKSGK_START_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_recv_recv_gcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC
   [`stuffer:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `m:num`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_ERGA_ENSURES_PHI THEN
  EXISTS_TAC `!p:int64 n:num. MEM (p,n) blocks ==> ~(p = word 0)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                   `heap_repr:H->armstate->bool`;
                   `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                   `free:H->int64->H`; `h:H`; `s:armstate`]
                  ALLOCATOR_MODEL_LIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    ASM_MESON_TAC[];
    DISCH_TAC];;

(* The theorem of the function, at the state of the contract.                *)

let S2N_CKSGK_INSTANCE_TAC =
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `ep:int64`; `kp:int64`; `nc:num`;
    `carr:int64`; `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
    `cnid:num->int32`; `cslot:num->int64`; `nk:num`; `garr:int64`;
    `kg:num->int64`; `kid:num->int16`; `kcv:num->int64`; `kkm:num->int64`;
    `knid:num->int32`; `kfirst:num->byte`; `kcs:num->byte`; `kcnid:num->int32`;
    `kpk:num->int16`; `kslot:num->int64`; `cc0:int64`; `word 0:int64`;
    `ck0:int64`; `ckm0:int64`; `ckc0:int64`; `0`; `0`; `0`; `word 0:int64`;
    `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`; `htype:int32`;
    `sm:int32`; `eds:int32`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `l:byte list`; `m:num`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`; `fm:int64`;
    `ff:int64`; `pnf:int64`; `stf:int64`; `s1f:int64`; `cnf:int64`;
    `pif:int64`; `scf:int64`; `pgf:int64`; `cff:int64`; `pff:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`; `pt:num->byte list->byte
    list`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`]
   S2N_CLIENT_KEY_SHARE_RECV_KV_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(ASM_ARITH_TAC THEN NO_TAC);
    ALL_TAC];;

(* The frame: the invariant J of the pieces of the connection is added to    *)
(* the theorem, the frame is subsumed by that of the contract, and the pre   *)
(* and postconditions are those of the contract (three goals: the            *)
(* precondition, the postcondition and the ensures with the invariant).      *)

let S2N_CKSGK_FRAME_TAC =
  DISCH_THEN(fun th_ens ->
    ASSUME_TAC(REWRITE_RULE[ASSUME `~((conn:int64) = word 0)`;
                            ASSUME `~((stuffer:int64) = word 0)`] th_ens)) THEN
  W(fun (asl,w) ->
    let th_ens = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Comb(Comb(Const("ensures",_),_),_),_),_) -> true
      | _ -> false) asl) in
    let (step,p,q,c) = match strip_comb(concl th_ens) with
        (_,[step;p;q;c]) -> (step,p,q,c)
      | _ -> failwith "S2N_CKSGK_FRAME_TAC" in
    let s = `s:armstate` and s' = `s':armstate` in
    let keep piece =
      TAC_PROOF((asl, mk_forall(s,mk_forall(s',mk_imp(list_mk_comb(c,[s;s']),
        mk_eq(list_mk_comb(`read:(armstate,num)component->armstate->num`,
                           [piece;s']),
              list_mk_comb(`read:(armstate,num)component->armstate->num`,
                           [piece;s])))))),
        S2N_CKSGK_KEEP_TAC) in
    let keeps = map keep s2n_cksgk_pieces in
    let lemma = BETA_RULE(ISPECL [step;p;q;c;s2n_cksgk_j]
                                 ENSURES_FRAME_INVARIANT) in
    let inv_goal = lhand(lhand(concl lemma)) in
    let inv_th = TAC_PROOF((asl,inv_goal),
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(fun cth ->
        if is_comb(concl cth) && is_comb(rator(concl cth)) &&
           rand(rator(concl cth)) = s && rand(concl cth) = s'
        then MAP_EVERY (fun kth ->
               ASSUME_TAC(MP (SPECL [s;s'] kth) cth)) keeps
        else NO_TAC) THEN
      ASM_REWRITE_TAC[]) in
    ASSUME_TAC(MATCH_MP lemma (CONJ inv_th th_ens))) THEN
  FIRST_X_ASSUM(fun th ->
    if (match concl th with
          Comb(Comb(Comb(Comb(Const("ensures",_),_),_),_),_) ->
            not(can (find_term (fun t -> match t with
                  Const("s2n_elp_bytes_gcc13_O2",_) -> true
                | _ -> false)) (concl th))
        | _ -> false)
    then ALL_TAC else NO_TAC) THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th))) THEN CONJ_TAC THENL
   [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                S2N_CKSGK_STACK_EQ] THEN
    CONV_TAC(BINOP_CONV S2N_ERGA_LEFT_ASSOC_CONV) THEN
    MATCH_MP_TAC S2N_ERGA_SUBSUMED_SEQ THEN SUBSUMED_MAYCHANGE_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  FIRST_ASSUM(fun th ->
    match strip_comb(concl th) with
      (_,[_;p;q;_]) -> MAP_EVERY EXISTS_TAC [p;q]
    | _ -> NO_TAC) THEN
  REPEAT CONJ_TAC;;

(* The precondition of the contract gives that of the theorem: the GOT and   *)
(* the data of the library by the hypothesis of the instance, the fields of  *)
(* the connection from its bytes.                                            *)

let S2N_CKSGK_PRE_TAC =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       type_of(fst(dest_forall(concl th))) = `:armstate` &&
       can (find_term (fun t -> match t with
             Const("s2n_ks_recv_gots_gcc13_O2",_) -> true | _ -> false))
           (concl th)
    then MP_TAC(SPEC `s:armstate` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST [FIRST_ASSUM ACCEPT_TAC;
             (GEN_TAC THEN DISCH_TAC THEN S2N_CKSGK_FIELD_TAC);
             S2N_CKSGK_FIELD_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A field of the connection as the bytes of the whole connection, and the   *)
(* tactics of the outcomes.                                                  *)
(* ------------------------------------------------------------------------- *)

(* A field of the connection as the bytes of the whole connection            *)

let S2N_CKSGK_FIELD8 = prove
 (`!(conn:int64) k (x:int64) (s:armstate).
     k + 8 <= 4280 /\
     read (memory :> bytes64(word_add conn (word k))) s = x
     ==> s2n_elp_bytes_gcc13_O2 (read (memory :> bytes(conn,4280)) s) k 8 =
         val x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`;
                 `read (memory :> bytes(conn:int64,4280)) (s:armstate)`;
                 `k:num`; `8`; `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [`word_add conn (word k):int64`; `8`;
                 `read (memory :> bytes(word_add conn (word k):int64,8))
                       (s:armstate)`; `s:armstate`] S2N_ERGA_READ_BOUND) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[S2N_ERGA_BYTES_WORD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  POP_ASSUM MP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_CKSGK_FIELD4 = prove
 (`!(conn:int64) k (x:int32) (s:armstate).
     k + 4 <= 4280 /\
     read (memory :> bytes32(word_add conn (word k))) s = x
     ==> s2n_elp_bytes_gcc13_O2 (read (memory :> bytes(conn,4280)) s) k 4 =
         val x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`;
                 `read (memory :> bytes(conn:int64,4280)) (s:armstate)`;
                 `k:num`; `4`; `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [`word_add conn (word k):int64`; `4`;
                 `read (memory :> bytes(word_add conn (word k):int64,4))
                       (s:armstate)`; `s:armstate`] S2N_ERGA_READ_BOUND) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[S2N_ERGA_BYTES_WORD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  POP_ASSUM MP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_CKSGK_KEX_TAC =
  FIRST_ASSUM(fun th ->
    match strip_comb(concl th) with
      Const("s2n_ks_recv_kex_gcc13_O2",_),[_;_;_;_;_;_;ce;kce] ->
        EXISTS_TAC ce THEN EXISTS_TAC kce THEN ACCEPT_TAC th
    | _ -> NO_TAC);;

let S2N_CKSGK_ERRNO_FACT asl =
  snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),_)),
           Comb(Const("word",_),_))
        -> (match c with
              Comb(Comb(Const(":>",_),_),
                   Comb(Const("bytes32",_),
                        Comb(Comb(Const("word_add",_),_),_))) -> true
            | _ -> false)
      | _ -> false) asl);;

let S2N_CKSGK_FAIL_TAC =
  STRIP_TAC THEN
  W(fun (asl,w) ->
    let eth = S2N_CKSGK_ERRNO_FACT asl in
    let code = rand(rand(concl eth)) in
    DISJ2_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[S2N_ERGA_W0] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC WORD_REDUCE_CONV;
      EXISTS_TAC code THEN CONJ_TAC THENL
       [ACCEPT_TAC eth;
        CONJ_TAC THENL
         [DISJ1_TAC THEN REWRITE_TAC[s2n_cksg_det_gcc13_O2] THEN
          ASM_REWRITE_TAC[];
          S2N_CKSGK_KEX_TAC]]]);;

let S2N_CKSGK_FAIL2_TAC =
  STRIP_TAC THEN
  W(fun (asl,w) ->
    let eth = S2N_CKSGK_ERRNO_FACT asl in
    let code = rand(rand(concl eth)) in
    DISJ2_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[S2N_ERGA_W0] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC WORD_REDUCE_CONV;
      EXISTS_TAC code THEN CONJ_TAC THENL
       [ACCEPT_TAC eth;
        CONJ_TAC THENL
         [DISJ2_TAC THEN CONJ_TAC THENL
           [REWRITE_TAC[s2n_cksg_det_gcc13_O2] THEN ASM_REWRITE_TAC[];
            CONV_TAC NUM_REDUCE_CONV];
          S2N_CKSGK_KEX_TAC]]]);;

let S2N_CKSGK_F8_TAC =
  MATCH_MP_TAC S2N_CKSGK_FIELD8 THEN
  CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];;

let S2N_CKSGK_F4_TAC =
  MATCH_MP_TAC S2N_CKSGK_FIELD4 THEN
  CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];;

(* The field of a 32-bit value v at the offset k: the numeral v              *)
let S2N_CKSGK_F4V_TAC k v =
  MP_TAC(ISPECL [`conn:int64`; mk_small_numeral k;
                 mk_comb(`word:num->int32`,mk_small_numeral v);
                 `s:armstate`] S2N_CKSGK_FIELD4) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
                  ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[th; VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CKSGK_KEYS0_TAC =
  REWRITE_TAC[s2n_cksg_keys_gcc13_O2] THEN
  FIRST_ASSUM(fun th ->
    match strip_comb(concl th) with
      Const("s2n_ks_recv_kex_gcc13_O2",_),[_;_;_;_;_;_;ce;kce] ->
        EXISTS_TAC ce THEN EXISTS_TAC kce THEN
        CONJ_TAC THENL [S2N_CKSGK_F8_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [S2N_CKSGK_F8_TAC; ACCEPT_TAC th]
    | _ -> NO_TAC);;

(* The exact value of the client's key: the conjunct of the theorem of the   *)
(* function (for the entries of the shares, with the reads of the curve and  *)
(* of the key as fields of the bytes of the connection)                      *)

let S2N_CKSGK_CLAUSE_TAC =
  MAP_EVERY X_GEN_TAC [`ks1:(int16#byte list)list`; `r1:byte list`] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun a2 ->
    FIRST_ASSUM(fun a1 ->
      if concl a1 = `s2n_get_key_shares_gcc13_O2 l =
                      SOME(ks:(int16#byte list)list,r:byte list)`
      then STRIP_ASSUME_TAC(REWRITE_RULE[option_INJ; PAIR_EQ]
                              (TRANS (SYM a2) a1))
      else failwith "S2N_CKSGK_CLAUSE_TAC")) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `ks1:(int16#byte list)list = ks`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `r1:byte list = r`)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `648`;
                 `read (memory :> bytes64(word_add conn (word 648))) s`;
                 `s:armstate`] S2N_CKSGK_FIELD8) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [ARITH_TAC; REFL_TAC]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `656`;
                 `read (memory :> bytes64(word_add conn (word 656))) s`;
                 `s:armstate`] S2N_CKSGK_FIELD8) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [ARITH_TAC; REFL_TAC]; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) &&
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "Evp_pkey_public"))
        (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_VAL; UNWIND_THM1] THEN
  TRY(DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_CKSGK_KEYS_TAC =
  REWRITE_TAC[s2n_cksgk_keys_gcc13_O2] THEN
  CONJ_TAC THENL [S2N_CKSGK_KEYS0_TAC; S2N_CKSGK_CLAUSE_TAC];;

let S2N_CKSGK_FIELDS_TAC hrr k3 =
  EXISTS_TAC `ks:(int16#byte list)list` THEN EXISTS_TAC `vc:bool list` THEN
  EXISTS_TAC `vk:bool list` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_cksg_fields_gcc13_O2] THEN REPEAT CONJ_TAC THEN
    S2N_CKSGK_F8_TAC;
    CONJ_TAC THENL
     [hrr; CONJ_TAC THENL
            [k3;
             FIRST_X_ASSUM(MP_TAC o check (fun th ->
               is_neg(concl th) &&
               can (find_term (fun t ->
                 t = `LENGTH(ks:(int16#byte list)list) = 1`)) (concl th))) THEN
             CONV_TAC TAUT]]];;

(* No share kept is not the case: the antecedent is false                    *)
let S2N_CKSGK_NOHRR_TAC =
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[];;

(* The HelloRetryRequest fields                                              *)
let S2N_CKSGK_HRR_TAC =
  DISCH_TAC THEN REWRITE_TAC[s2n_cksg_hrr_gcc13_O2] THEN
  REPEAT CONJ_TAC THENL
   [S2N_CKSGK_F4_TAC; S2N_CKSGK_F4V_TAC 2060 2; S2N_CKSGK_F4_TAC];;

(* The fields kept when a share is kept: the facts of the theorem           *)
let S2N_CKSGK_K3_KEPT_TAC =
  DISCH_TAC THEN REWRITE_TAC[s2n_cksgk_keep3_gcc13_O2] THEN
  REPEAT CONJ_TAC THEN S2N_CKSGK_F4_TAC;;

(* No share kept: the antecedent of the clause is false                     *)
let S2N_CKSGK_K3_HRR_TAC =
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_disj(dest_neg(concl th)))) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC TAUT;;

let S2N_CKSGK_OK_TAC hrr k3 =
  STRIP_TAC THEN
  DISJ1_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[S2N_ERGA_W0] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV;
    EXISTS_TAC `read (memory :> bytes(conn:int64,4280)) s` THEN CONJ_TAC THENL
     [REFL_TAC;
      CONJ_TAC THENL
       [REWRITE_TAC[s2n_cksg_det_gcc13_O2] THEN ASM_REWRITE_TAC[];
        CONJ_TAC THENL
         [MATCH_MP_TAC S2N_CKSGK_KEEPS THEN ASM_REWRITE_TAC[];
          CONJ_TAC THENL
           [S2N_CKSGK_KEYS_TAC; S2N_CKSGK_FIELDS_TAC hrr k3]]]]];;


(* The postcondition of the theorem gives that of the contract, by cases on  *)
(* the chain of its errors: those that the data and the configuration        *)
(* determine (S2N_CKSGK_FAIL_TAC), the failures of the library or of the     *)
(* checks of the handshake (S2N_CKSGK_FAIL2_TAC) and the successes           *)
(* (S2N_CKSGK_OK_TAC: a share kept, or none kept and the HelloRetryRequest   *)
(* set up). The outcome of the contract has the bytes of the connection with *)
(* the fields that the function writes, the keys of the client and the       *)
(* relation of AWS-LC's objects (the third conjunct of the postcondition of  *)
(* the theorem), and on failure the same relation of AWS-LC's objects.       *)

let S2N_CKSGK_POST_TAC =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  (* the resource facts of the theorem: the keeping form and the blocks *)
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("MEM",_),_),_)),_) -> NO_TAC
    | _ ->
      if can (term_match [] `s2n_ks_recv_kex_gcc13_O2
            (kv:num->int64->kex_obj option) (ko:num->K) (m:num) (ce0:int64)
            (kce0:int64) (m':num) (ce:int64) (kce:int64)`) (concl th)
      then ASSUME_TAC(last(CONJUNCTS(REWRITE_RULE
                         [s2n_ks_recv_kex_gcc13_O2] th)))
      else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `s2n_ks_recv_heap_gcc13_O2
          (live:H->(int64#num)list) (h:H) (bl:(int64#num)list)
          (b1:num) (b2:num) (b3:num)`) (concl th)
    then ASSUME_TAC(CONJUNCT1(REWRITE_RULE[s2n_ks_recv_heap_gcc13_O2] th))
    else NO_TAC) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `m':num` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]]] THEN
  (* the errors that the data and the configuration determine *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL_TAC; ALL_TAC] THEN
  (* the data parse: the shares exist *)
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?(ks:(int16#byte list)list) (r:byte list).
      s2n_get_key_shares_gcc13_O2 l = SOME(ks,r)` MP_TAC THENL
   [MP_TAC(ISPEC `s2n_get_key_shares_gcc13_O2 l` (cases "option")) THEN
    ASM_REWRITE_TAC[EXISTS_PAIR_THM];
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> t = `s2n_get_key_shares_gcc13_O2`)) (concl th)
    then MP_TAC(SPECL [`ks:(int16#byte list)list`; `r:byte list`] th)
    else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> t = `s2n_key_share_curve_gcc13_O2`)) (concl th)
    then STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th)
    else NO_TAC) THEN
  (* the failures after the parse, and the successes *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL2_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [S2N_CKSGK_OK_TAC S2N_CKSGK_NOHRR_TAC
                              S2N_CKSGK_K3_KEPT_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL2_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th)))
    THEN
  COND_CASES_TAC THENL
   [S2N_CKSGK_FAIL2_TAC; S2N_CKSGK_OK_TAC S2N_CKSGK_HRR_TAC
                    S2N_CKSGK_K3_HRR_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_RECV_GEN_KV_GCC13_O2 = prove
 (S2N_CLIENT_KEY_SHARE_RECV_GEN_KV_GCC13_O2_STMT,
  S2N_CKSGK_START_TAC THEN
  S2N_CKSGK_INSTANCE_TAC THENL
   [S2N_CKSGK_NONOV_TAC; S2N_CKSGK_NONOV_TAC; S2N_CKSGK_NONOV_TAC;
    S2N_CKSGK_REGIONS_TAC; S2N_CKSGK_ENV_TAC;
    S2N_CKSGK_FRAME_TAC THENL
     [S2N_CKSGK_PRE_TAC; S2N_CKSGK_POST_TAC; FIRST_ASSUM ACCEPT_TAC]]);;
