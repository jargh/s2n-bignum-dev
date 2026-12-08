(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the lemma of s2n_hssh_server_hello_send_kx_callbacks_spec.ml:    *)
(* the callbacks of the list of a TLS 1.3 ServerHello with the key-carrying  *)
(* contracts (jcontract of s2n_hssh_kx_spec.ml), as the proof of             *)
(* s2n_server_hello_send_callbacks_proof.ml (whose helpers it uses) with     *)
(* the send contracts replaced.                                              *)
(*                                                                           *)
(*  - supported_versions (type 0) and pre_shared_key (type 2): their         *)
(*    extended contracts leave AWS-LC's region and the kex_params as they    *)
(*    are, so the jcontract holds with the relation J of the unchanged       *)
(*    states: S2N_EXTENSION_SEND_SEND_JLIFT of s2n_hssh_kx_lift_spec.ml      *)
(*    (proved in s2n_hssh_kx_lift_proof.ml), whose flags clause is that of   *)
(*    the extended contracts.                                                *)
(*  - key_share (type 1, an ECDHE curve): S2N_SHKX_KEYSHARE, the jcontract   *)
(*    of s2n_server_key_share_send from its theorem with the flags byte      *)
(*    (s2n_server_key_share_send_fl_spec.ml: the statement as the            *)
(*    generalized one of s2n_server_key_share_send_gen_spec.ml, whose proof  *)
(*    it follows at the level of ensures, with the key pair of its           *)
(*    postcondition): the server's key object is a new key pair, the decoder *)
(*    kv is unchanged at the other pointers and so are the signing keys pkv  *)
(*    (from the tie s2n_hssh_pkv_tie, as the call keeps ko and kv there),    *)
(*    and the slots of the curve of the server, of the curve and the key of  *)
(*    the client, of the four mutually supported curves and of the six KEM   *)
(*    group pointers in the kex_params are not in the frame of the function  *)
(*    (an invariant of the frame, S2N_SHKX_ENSURES_KEEP, as in               *)
(*    s2n_hkdf_expand_label_proof.ml).                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_server_hello_send_kx_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_kx_lift_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_fl_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_send_callbacks_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_gen_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* Frames that keep a component: the reads of a component orthogonal to all  *)
(* those of a composition of MAYCHANGE lists (or of the owned regions of the *)
(* allocator, which are apart from the component) are the same after it. A   *)
(* theorem with an invariant J kept by its frame has a larger frame and a    *)
(* weaker postcondition (as in s2n_hkdf_expand_label_proof.ml, whose lemmas  *)
(* these are, with the regions of the allocator in the frame).               *)
(* ------------------------------------------------------------------------- *)

let S2N_SHKX_SEQ_KEEPS = prove
 (`!(r1:armstate->armstate->bool) r2 (c:(armstate,V)component).
     (!s s'. r1 s s' ==> read c s' = read c s) /\
     (!s s'. r2 s s' ==> read c s' = read c s)
     ==> !s s'. (r1 ,, r2) s s' ==> read c s' = read c s`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let S2N_SHKX_MAYCHANGE_KEEP_TAC : tactic =
  fun (asl,w) ->
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th ->
      match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allg = lhand(lhand(concl pth)) in
    let allth = TAC_PROOF((asl,allg),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w);;

let S2N_SHKX_CONTAINED_PIECE = prove
 (`!(a:int64) k l n. k + l <= n /\ n < 2 EXP 64
                     ==> contained (word_add a (word k),l) (a,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (a:int64) (word k)) a = word k`;
              VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_SHKX_ALL_PIECE = prove
 (`!(c:int64) k m regions.
     k + m <= 4280 /\ ALL (nonoverlapping (c,4280)) regions
     ==> ALL (nonoverlapping (word_add c (word k),m)) regions`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KSSG_ALL_CONTAINED THEN
  MAP_EVERY EXISTS_TAC [`c:int64`; `4280`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_SHKX_CONTAINED_PIECE THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_SHKX_REGIONS_BYTES64 = prove
 (`!(a:int64) regions s s'.
     ALL (nonoverlapping (a,8)) regions /\
     MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
     ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bytes64] THEN
  MP_TAC(ISPECL [`a:int64`; `8`; `asword:(num,int64)component`;
                `regions:(int64#num)list`; `s:armstate`; `s':armstate`]
   (CONJUNCT2(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
  ASM_REWRITE_TAC[]);;

let S2N_SHKX_REGIONS_KEEP_TAC : tactic =
  fun (asl,w) ->
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),
              Comb(Comb(Const("MAP",_),_),_)),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let rl = rand(rand(rator(rator(concl mth)))) in
    let a = rand(rand c) in
    let pth = SPECL [a; rl; s; s'] S2N_SHKX_REGIONS_BYTES64 in
    (MP_TAC pth THEN ANTS_TAC THENL
      [CONJ_TAC THENL
        [MATCH_MP_TAC(ISPEC `conn:int64` S2N_SHKX_ALL_PIECE) THEN
         CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
         ACCEPT_TAC mth];
       DISCH_THEN ACCEPT_TAC]) (asl,w);;

let rec S2N_SHKX_KEEPS_TAC g =
  ((MATCH_MP_TAC S2N_SHKX_SEQ_KEEPS THEN CONJ_TAC THEN
    S2N_SHKX_KEEPS_TAC) ORELSE
   (REPEAT GEN_TAC THEN DISCH_TAC THEN
    (S2N_SHKX_REGIONS_KEEP_TAC ORELSE S2N_SHKX_MAYCHANGE_KEEP_TAC))) g;;

let S2N_SHKX_INVARIANT_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  W(fun (asl,w) ->
    let s,w1 = dest_forall w in
    let s',w2 = dest_forall w1 in
    let ant = lhand w2 in
    let jt = lhand ant and ct = rand ant in
    let frame = rator(rator ct) in
    let keep c =
      let g = list_mk_forall([s; s'],
        mk_imp(list_mk_comb(frame,[s; s']),
               mk_eq(mk_comb(c,s'),mk_comb(c,s)))) in
      TAC_PROOF((asl,g),S2N_SHKX_KEEPS_TAC) in
    let kths = map (fun t -> keep(rator(lhs t))) (conjuncts jt) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(fun cth ->
      REWRITE_TAC(map (fun k -> MP (SPECL [s; s'] k) cth) kths)) THEN
    ASM_REWRITE_TAC[]);;

(* An ensures theorem with an invariant J kept by its frame C0, a weaker     *)
(* postcondition and a larger frame (KEEP).                                  *)

let S2N_SHKX_ENSURES_KEEP = prove
 (`!pre0 post0 frame0.
     ensures arm pre0 post0 frame0
     ==> !pre1 post1 frame1 (J:armstate->bool).
           frame0 subsumed frame1 /\
           (!s s'. J s /\ frame0 s s' ==> J s') /\
           (!s. pre1 s ==> pre0 s /\ J s) /\
           (!s. post0 s /\ J s ==> post1 s)
           ==> ensures arm pre1 post1 frame1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC `frame0:armstate->armstate->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
  EXISTS_TAC `\s:armstate. pre0 s /\ J s` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `\s:armstate. post0 s /\ J s` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The slots of the kex_params (8 bytes at the offset off of the connection, *)
(* in the 440 bytes at 592 whose contents are kx), and a ghost for the       *)
(* contents of the live blocks.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_SHKX_SLOT = prove
 (`!(conn:int64) s kx k.
     read (memory :> bytes(word_add conn (word 592),440)) s = kx /\
     k + 8 <= 440
     ==> read (memory :> bytes64(word_add conn (word(592 + k)))) s =
         s2n_hssh_slot kx (592 + k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`word_add conn (word 592):int64`; `440`; `kx:num`; `k:num`;
                `8`; `s:armstate`] S2N_KSSG_READ_PART) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_RULE `word_add (word_add (c:int64) (word 592)) (word k) =
                         word_add c (word(592 + k))`] THEN
  DISCH_TAC THEN
  REWRITE_TAC[S2N_KSSG_BYTES_WORD; s2n_hssh_slot;
              ARITH_RULE `(592 + k) - 592 = k`;
              CONJUNCT2(CONJUNCT2(CONJUNCT2 S2N_SHSC_WORD_BYTES))] THEN
  ASM_REWRITE_TAC[]);;

let S2N_SHKX_SLOTS = prove
 (`!(conn:int64) s kx.
     read (memory :> bytes(word_add conn (word 592),440)) s = kx
     ==> read (memory :> bytes64(word_add conn (word 600))) s =
         s2n_hssh_slot kx 600 /\
         read (memory :> bytes64(word_add conn (word 616))) s =
         s2n_hssh_slot kx 616 /\
         read (memory :> bytes64(word_add conn (word 624))) s =
         s2n_hssh_slot kx 624 /\
         read (memory :> bytes64(word_add conn (word 632))) s =
         s2n_hssh_slot kx 632 /\
         read (memory :> bytes64(word_add conn (word 640))) s =
         s2n_hssh_slot kx 640 /\
         read (memory :> bytes64(word_add conn (word 648))) s =
         s2n_hssh_slot kx 648 /\
         read (memory :> bytes64(word_add conn (word 656))) s =
         s2n_hssh_slot kx 656 /\
         read (memory :> bytes64(word_add conn (word 664))) s =
         s2n_hssh_slot kx 664 /\
         read (memory :> bytes64(word_add conn (word 672))) s =
         s2n_hssh_slot kx 672 /\
         read (memory :> bytes64(word_add conn (word 752))) s =
         s2n_hssh_slot kx 752 /\
         read (memory :> bytes64(word_add conn (word 768))) s =
         s2n_hssh_slot kx 768 /\
         read (memory :> bytes64(word_add conn (word 776))) s =
         s2n_hssh_slot kx 776 /\
         read (memory :> bytes64(word_add conn (word 856))) s =
         s2n_hssh_slot kx 856`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun k ->
      MP_TAC(SPECL [`conn:int64`; `s:armstate`; `kx:num`;
                    mk_small_numeral k] S2N_SHKX_SLOT))
   [8; 24; 32; 40; 48; 56; 64; 72; 80; 160; 176; 184; 264] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_SHKX_ENSURES_CHOOSE = prove
 (`!(step:A->A->bool) P Q C (R:B->A->bool) (K:B->bool).
     (!s. P s ==> ?x. K x /\ R x s) /\
     (!x. K x ==> ensures step (\s. P s /\ R x s) Q C)
     ==> ensures step P Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let S2N_SHKX_EQ_TRANS = prove
 (`!a:int64 b c. a = b /\ a = c ==> b = c`, MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The key-carrying contract of the send callback of key_share for an ECDHE  *)
(* curve: the statement of S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2 of   *)
(* s2n_server_key_share_send_gen_spec.ml (same variables and hypotheses,     *)
(* with the decoder pkv of the signing keys and the tie s2n_hssh_pkv_tie in  *)
(* addition) with the generalized contract replaced by the jcontract with    *)
(* the relation of the type 1 of the list of the TLS 1.3 ServerHello.        *)
(* ------------------------------------------------------------------------- *)

let S2N_SHKX_KEYSHARE_STMT =
  let vs,body =
    strip_forall S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2_STMT in
  let hyp,concl = dest_imp body in
  let _,args = strip_comb concl in
  let var n = find (fun v -> fst(dest_var v) = n) vs in
  let ko = var "ko" and pkv = `pkv:num->int64->num option` in
  let j = list_mk_icomb "s2n_shkx_J_gcc13_O2"
            [var "kv"; pkv; var "pub"; var "ciana"; var "cnid"; var "ccs";
             `1`] in
  let tie = list_mk_icomb "s2n_hssh_pkv_tie" [var "kv"; ko; pkv] in
  let rec split n l = if n = 0 then [],l else
    let a,b = split (n-1) (tl l) in (hd l)::a,b in
  let a1,a2 = split 16 args in
  let jc = list_mk_icomb "s2n_extension_send_send_jcontract_gcc13_O2"
             (a1 @ [ko] @ a2 @ [j]) in
  list_mk_forall(vs @ [pkv],mk_imp(mk_conj(tie,hyp),jc));;

(* ------------------------------------------------------------------------- *)
(* The proof: as that of S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2 (the   *)
(* contents of the live blocks and the allocator's state are chosen at each  *)
(* state, the theorem of s2n_server_key_share_send is applied to them, its   *)
(* frame lies in that of the contract) with the invariant of the three slots *)
(* that the frame leaves.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_SHKX_KEYSHARE = prove
 (S2N_SHKX_KEYSHARE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_jcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `kx:num`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `m:num`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  (* The ghosts of the theorem: the contents of the live blocks at the     *)
  (* state                                                                  *)
  MATCH_MP_TAC(INST_TYPE [`:int64#num->num`,`:B`] S2N_SHKX_ENSURES_CHOOSE) THEN
  EXISTS_TAC
   `\(c:int64#num->num) (s:armstate).
      ALL (\blk. read (memory :> bytes blk) s = c blk)
          ((live:H->(int64#num)list) (h:H))` THEN
  EXISTS_TAC `\(c:int64#num->num). !bb. MEM bb blocks ==> c bb = cont bb` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `\blk:int64#num. read (memory :> bytes blk) s` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks`)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `cont':int64#num->num` THEN BETA_TAC THEN DISCH_TAC THEN
  (* The two bytes at ckem + 14 of the state: the ghost pklen of the       *)
  (* theorem (the statement has them under ~(ckem = word 0) only)          *)
  MATCH_MP_TAC(INST_TYPE [`:int16`,`:B`] S2N_SHKX_ENSURES_CHOOSE) THEN
  EXISTS_TAC
   `\(x:int16) (s:armstate).
      read (memory :> bytes16(word_add ckem
             (word s2n_kem__public_key_length))) s = x` THEN
  EXISTS_TAC `\(x:int16). T` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `read (memory :> bytes16(word_add ckem
                  (word s2n_kem__public_key_length))) s` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `pk2:int16` THEN BETA_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  (* The theorem of the function for those contents                        *)
  ABBREV_TAC `kp:int64#H = (alloc:H->num->int64#H) (h:H) 0` THEN
  MP_TAC(SPECL
   [`conn:int64`; `out:int64`; `curve:int64`; `word 0:int64`; `sm:int32`;
    `htype:int32`; `mn:int32`; `hs12:num`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `eprefs:int64`; `ccurve:int64`;
    `cpkey:int64`; `ciana:int16`; `cnid:int32`; `ccs:byte`; `cgk:int64`;
    `skem:int64`; `kprefs:int64`; `cnt:byte`; `groups:int64`;
    `g:num->int64`; `ids:num->int16`; `word 0:int16`; `word 0:int64`;
    `ckg:int64`; `ckem:int64`; `pk2:int16`; `cpkdata:int64`;
    `cpksz:int32`; `word 0:int64`; `word 0:byte`; `word 0:int64`;
    `word 0:int32`; `word 0:int16`; `word 0:int16`; `[]:byte list`;
    `hcurve:int64`; `hnid:int32`; `hcs:byte`; `hgk:int64`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `m:num`; `h:H`; `cont':int64#num->num`;
    `FST(kp:int64#H)`; `SND(kp:int64#H)`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `fm:int64`; `ff:int64`; `sk:num`; `tga:int64`;
    `msf:int64`; `mmf:int64`; `cnf:int64`; `pif:int64`; `scf:int64`;
    `pgf:int64`; `cxf:int64`; `kif:int64`; `kgf:int64`; `pff:int64`;
    `cff:int64`; `gef:int64`; `osf:int64`; `nrf:int64`; `enf:int64`;
    `ka:int64`; `kl:num`; `kv:num->int64->kex_obj option`; `ko:num->K`;
    `pub:num->num->byte list`; `kct:num->byte list->num->byte list`;
    `kss:num->byte list->num->byte list`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`]
   S2N_SERVER_KEY_SHARE_SEND_FL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL
   [(* The hypotheses of the theorem *)
    SUBGOAL_THEN
     `nonoverlapping (out:int64,40) (word_add conn (word 592),440)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_CASES_TAC `ins:bool` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
        NONOVERLAPPING_TAC;
        NONOVERLAPPING_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun t -> match t with
                Const("MEM",_) -> true | _ -> false)) (concl th) &&
         can (find_term (fun t -> match t with
                Const("contained",_) -> true | _ -> false)) (concl th)
      then
        ASSUME_TAC(REWRITE_RULE[MEM] (SPEC `curve:int64,32` th)) THEN
        ASSUME_TAC S2N_KSSG_FIRST_PAGE
      else NO_TAC) THEN
    MP_TAC(SPEC `conn:int64` S2N_KSSG_CONN_NULL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[ALL; ALLPAIRS; PAIR; VAL_WORD_0] THEN
    REPEAT(CONJ_TAC ORELSE DISCH_TAC) THEN S2N_KSSG_MP_TAC THEN
    S2N_KSSG_SIDE_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  (* The separation of the stuffer from the kex_params, and the theorem    *)
  (* with the invariant of the slots of the curve of the server and of the *)
  (* curve and the key of the client, which its frame leaves               *)
  SUBGOAL_THEN
   `nonoverlapping (out:int64,40) (word_add conn (word 592),440)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_CASES_TAC `ins:bool` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
      NONOVERLAPPING_TAC;
      NONOVERLAPPING_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP S2N_SHKX_ENSURES_KEEP o
     check (fun th -> match concl th with
       Comb(Comb(Comb(Comb(Const("ensures",_),_),_),_),_) -> true
     | _ -> false)) THEN
  EXISTS_TAC
   `\s:armstate.
      read (memory :> bytes64(word_add conn (word 600))) s =
      s2n_hssh_slot kx 600 /\
      read (memory :> bytes64(word_add conn (word 616))) s =
      s2n_hssh_slot kx 616 /\
      read (memory :> bytes64(word_add conn (word 624))) s =
      s2n_hssh_slot kx 624 /\
      read (memory :> bytes64(word_add conn (word 632))) s =
      s2n_hssh_slot kx 632 /\
      read (memory :> bytes64(word_add conn (word 640))) s =
      s2n_hssh_slot kx 640 /\
      read (memory :> bytes64(word_add conn (word 648))) s =
      s2n_hssh_slot kx 648 /\
      read (memory :> bytes64(word_add conn (word 656))) s =
      s2n_hssh_slot kx 656 /\
      read (memory :> bytes64(word_add conn (word 664))) s =
      s2n_hssh_slot kx 664 /\
      read (memory :> bytes64(word_add conn (word 672))) s =
      s2n_hssh_slot kx 672 /\
      read (memory :> bytes64(word_add conn (word 752))) s =
      s2n_hssh_slot kx 752 /\
      read (memory :> bytes64(word_add conn (word 768))) s =
      s2n_hssh_slot kx 768 /\
      read (memory :> bytes64(word_add conn (word 776))) s =
      s2n_hssh_slot kx 776 /\
      read (memory :> bytes64(word_add conn (word 856))) s =
      s2n_hssh_slot kx 856` THEN
  REPEAT CONJ_TAC THENL
   [(* The frame *)
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_KSSG_FRAME_TAC;
    (* The invariant *)
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN S2N_SHKX_INVARIANT_TAC;
    (* The precondition: the slots from the kex_params *)
    X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `ins:bool`; `cc:num`; `kx:num`; `wc:int32`;
                  `hwm:int32`; `fl:byte`; `s:armstate`] S2N_KSSG_KEX_READ) THEN
    ASM_REWRITE_TAC[GSYM s2n_esg_conn_gcc13_O2] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(SPECL [`conn:int64`; `s:armstate`; `kx:num`] S2N_SHKX_SLOTS) THEN
      ASM_REWRITE_TAC[]] THEN
    FIRST_ASSUM(fun th ->
      if can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "s2n_kssg_kex_gcc13_O2")) (concl th)
      then MP_TAC(SPEC `s:armstate`
             (REWRITE_RULE[s2n_kssg_kex_gcc13_O2] th))
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "aligned_bytes_loaded")) (concl th)
      then MP_TAC(SPEC `s:armstate` th) else NO_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes32(word_add conn
        (word s2n_connection__handshake__state_machine))) s = sm /\
      read (memory :> bytes32(word_add conn
        (word s2n_connection__handshake__handshake_type))) s = htype /\
      read (memory :> bytes32(word_add conn
        (word s2n_connection__handshake__message_number))) s = mn /\
      read (memory :> bytes64(word_add conn
        (word s2n_connection__config))) s = config /\
      read (memory :> bytes64(word_add conn
        (word s2n_connection__security_policy_override))) s = override`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN S2N_KSSG_FIELD_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `ckem:int64 = word 0` then SUBST_ALL_TAC th
      else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    (* The postcondition: the key pair, the keeping of ko, the relation J *)
    X_GEN_TAC `s:armstate` THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
        `ALL (\blk. read (memory :> bytes blk) s = c blk) l`) (concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
        `!bb. MEM bb blocks ==> c bb = d bb`) (concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
        `!b. MEM b blocks ==> MEM b l`) (concl th))) THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
      EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `read (memory :> bytes(word_add conn (word 592),440)) s` THEN
      REWRITE_TAC[];
      EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o REWRITE_RULE[evp_kex_frame] o
        check (fun th -> can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "evp_kex_frame")) (concl th))) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      (* The outcome: the slots of the kex_params after the call, and the  *)
      (* pointer of the new key *)
      MP_TAC(SPECL [`conn:int64`; `s:armstate`;
                    `read (memory :> bytes(word_add conn (word 592),440)) s`]
                   S2N_SHKX_SLOTS) THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`conn:int64`; `s:armstate`;
                    `read (memory :> bytes(word_add conn (word 592),440)) s`;
                    `16`] S2N_SHKX_SLOT) THEN
      REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_CASES_TAC `read X0 s = word 0` THEN ASM_REWRITE_TAC[] THENL
       [STRIP_TAC THEN REWRITE_TAC[S2N_KSSG_W0] THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN
        CONJ_TAC THENL [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
        EXISTS_TAC `tls_key_share_server
                     (ciana,(pub:num->num->byte list) (val(cnid:int32))
                            (k:num))` THEN
        REPEAT CONJ_TAC THENL
         [EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[S2N_KSSG_LENGTH_ENTRY];
          REWRITE_TAC[];
          REWRITE_TAC[s2n_shkx_J_gcc13_O2; s2n_hssh_jks; LET_DEF;
                      LET_END_DEF] THEN
          EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL
           [(* the signing keys of the other pointers, from the tie *)
            FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[evp_kex_frame] o
              check (fun th -> can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "evp_kex_frame")) (concl th))) THEN
            FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `m':num`; `pk:int64`] o
              REWRITE_RULE[s2n_hssh_pkv_tie] o
              check (fun th -> can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "s2n_hssh_pkv_tie")) (concl th))) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
            X_GEN_TAC `q:int64` THEN STRIP_TAC THEN
            CONJ_TAC THEN
            FIRST_ASSUM(fun th -> MP_TAC(SPEC `q:int64` th) THEN
              ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                              DISCH_THEN ACCEPT_TAC]);
            (* the slots that the frame leaves *)
            REPEAT CONJ_TAC THENL
             (map (fun off -> MATCH_MP_TAC S2N_SHKX_EQ_TRANS THEN
               EXISTS_TAC (vsubst [mk_small_numeral off,`off:num`]
                 `read (memory :> bytes64(word_add conn (word off))) s`) THEN
               CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)
               [600; 648; 656; 616; 624; 632; 640;
                664; 672; 752; 768; 776; 856])]];
        STRIP_TAC THEN REWRITE_TAC[S2N_KSSG_W0] THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The relation of the types other than key_share (0 and 2).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SHKX_J_OTHER = prove
 (`!(kv:num->int64->kex_obj option) (pkv:num->int64->num option)
    (pub:num->num->byte list) (ciana:int16) (cnid:int32) (ccs:byte).
     s2n_shkx_J_gcc13_O2 kv pkv pub ciana cnid ccs 0 =
     (\d kx kx' m m'. kx' = kx /\ m' = m) /\
     s2n_shkx_J_gcc13_O2 kv pkv pub ciana cnid ccs 2 =
     (\d kx kx' m m'. kx' = kx /\ m' = m)`,
  REWRITE_TAC[FUN_EQ_THM; s2n_shkx_J_gcc13_O2; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The lemma.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SHKX_TLS13_KXCALLBACKS_GCC13_O2 = prove
 (S2N_SHKX_TLS13_KXCALLBACKS_GCC13_O2_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`r:byte list`; `v:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  let cc' = `s2n_esg_conn_gcc13_O2 T
              (s2n_extension_send_put_gcc13_O2
                (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v)
              kx wc hwm fl` in
  let base = [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
              `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let should th extra =
    MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT THEN
    MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_XCONTRACT THEN
    MP_TAC(SPECL (base @ [`conn:int64`; cc'] @ extra) th) THEN
    S2N_SHSC_FIELDS_TAC
  and send th extra =
    MATCH_MP_TAC S2N_EXTENSION_SEND_SEND_JLIFT THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`;
                          `free:H->int64->H`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(SPECL (base @ [`xa:int64`; `xl:num`; `xv:num`; `T`;
                          `conn:int64`; cc'] @ extra) th) THEN
    S2N_SHSC_FIELDS_TAC in
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_shsc_should_gcc13_O2; s2n_shsc_send_gcc13_O2;
              s2n_shsc_ps_gcc13_O2; s2n_shsc_b_gcc13_O2;
              s2n_shsc_l_gcc13_O2; s2n_shsc_d_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[ARITH_RULE `(0 < 2 <=> T) /\ (1 < 2 <=> T) /\
                          (2 < 2 <=> F) /\ (SUC 0 < 2 <=> T) /\
                          (SUC 1 < 2 <=> F) /\ (SUC 2 < 2 <=> F)`] THEN
  REWRITE_TAC[ETA_AX; S2N_SHKX_J_OTHER] THEN
  REPEAT CONJ_TAC THENL
   [(* supported_versions *)
    should S2N_SV_SHOULD_SEND
     [`word(cc DIV 2 EXP (8 * 163)):byte`; `word(cc DIV 2 EXP (8 * 92)):int32`;
      `word(cc DIV 2 EXP (8 * 161)):byte`;
      `word(cc DIV 2 EXP (8 * 162)):byte`];
    send S2N_SV_SEND [`word(cc DIV 2 EXP (8 * 162)):byte`];
    (* key_share *)
    should S2N_EXTENSION_ALWAYS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT [];
    MP_TAC(INST [`T`,`ins:bool`;
                 `s2n_extension_send_put_gcc13_O2
                   (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v`,
                 `cc:num`]
            (SPEC_ALL S2N_SHKX_KEYSHARE)) THEN
    CONV_TAC(DEPTH_CONV(S2N_SHSC_COND_CONV S2N_SHSC_BASE_BYTES)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[s2n_server_hello_send_conn_gcc13_O2] THEN
      REPEAT(MATCH_MP_TAC S2N_SHSC_PUT_BOUND THEN
             CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    (* pre_shared_key *)
    should S2N_CD1_SERVER_PSK_SHOULD_SEND [];
    send S2N_CD1_SERVER_PSK_SEND []]);;
