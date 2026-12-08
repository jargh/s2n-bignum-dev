(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorems of s2n_server_key_share_send_gen_spec.ml, from the  *)
(* theorems of s2n_server_key_share_send at the level of ensures (no         *)
(* simulation): for each state, the contents of the live blocks and of       *)
(* AWS-LC's region are chosen as those of that state; the precondition of    *)
(* the generalized contract gives that of the theorem (the fields of the     *)
(* connection from its bytes and from the kex_params, the rest from the      *)
(* environment hypothesis), the case of its postcondition for the group      *)
(* gives the postcondition of the contract, and its frame lies in the frame  *)
(* of the contract. For a KEM group (S2N_SERVER_KEY_SHARE_SEND_GEN_KEM_      *)
(* GCC13_O2, with the theorem of s2n_server_key_share_send_live_spec.ml)     *)
(* the choice also gives the facts about the frozen blocks that hold in the  *)
(* state (the block of the key is live and in an owned region, and the       *)
(* contents chosen are those of the frozen blocks), and the cases of a pure  *)
(* and a hybrid group are split on.                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a choice of ghosts per state at the level of ensures, words of    *)
(* the bytes of the connection, and the length of a KeyShareEntry.          *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSG_ENSURES_CHOOSE = prove
 (`!(step:A->A->bool) P Q C (R:B->D->A->bool) (K:B->D->bool).
     (!s. P s ==> ?x y. K x y /\ R x y s) /\
     (!x y. K x y ==> ensures step (\s. P s /\ R x y s) Q C)
     ==> ensures step P Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let S2N_KSSG_READ_PART = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_extension_send_bytes_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_KSSG_BYTES_WORD = prove
 (`(!(a:int64) s. read (memory :> bytes64 a) s =
                  word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s. read (memory :> bytes32 a) s =
                  word(read (memory :> bytes(a,4)) s))`,
  REWRITE_TAC[bytes64; bytes32; asword; through; read;
              READ_COMPONENT_COMPOSE]);;

let S2N_KSSG_GBYTES_CONV =
  SIMP_CONV[s2n_esg_conn_gcc13_O2; S2N_EXTENSION_SEND_IO_BYTES;
            S2N_EXTENSION_SEND_PUT_BYTES; ARITH];;

(* A word field of the connection outside the kex_params and the fields of   *)
(* the stuffer, from the base cc of its bytes                                *)

let S2N_KSSG_FIELD_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand w) in
    let cth = snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = mk_comb(`read (memory :> bytes(conn:int64,4280))`,s))
      asl) in
    REWRITE_TAC[S2N_KSSG_BYTES_WORD] THEN
    W(fun (asl,w) ->
      let rd = rand(lhand w) in
      let a,m = dest_pair(rand(rand(rand(rator rd)))) in
      let k = rand(rand a) in
      let th = MATCH_MP S2N_KSSG_READ_PART
                (CONJ cth (EQT_ELIM(NUM_REDUCE_CONV
                  (mk_binop `(<=):num->num->bool`
                    (mk_binop `(+):num->num->num` k m) `4280`)))) in
      REWRITE_TAC[CONV_RULE(RAND_CONV S2N_KSSG_GBYTES_CONV) th]) THEN
    ASM_REWRITE_TAC[WORD_VAL]);;

let S2N_KSSG_LENGTH_ENTRY = prove
 (`!g p. LENGTH(tls_key_share_server(g,p)) = 4 + LENGTH p`,
  REWRITE_TAC[tls_key_share_server; tls_key_share_entry; LENGTH_APPEND;
              LENGTH_TLS_U16; LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_KSSG_W0 = prove
 (`!s. read W0 s = word_zx (read X0 s)`,
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]);;

let S2N_KSSG_KEX_READ = prove
 (`!(conn:int64) ins cc0 kx wc hwm fl s.
     kx < 2 EXP (8 * 440) /\
     read (memory :> bytes(conn,4280)) s =
     s2n_extension_send_io_gcc13_O2 ins
      (s2n_extension_send_put_gcc13_O2 cc0 592 440 kx) wc hwm fl
     ==> read (memory :> bytes(word_add conn (word 592),440)) s = kx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ins:bool`; `s2n_extension_send_put_gcc13_O2 cc0 592 440 kx`;
                 `wc:int32`; `hwm:int32`; `fl:byte`; `592`; `440`]
                S2N_EXTENSION_SEND_IO_BYTES) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_PUT_BYTES] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The separations that the theorem needs: the window of its stack inside    *)
(* that of the contract, and the structures inside the library's data or    *)
(* the second region.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSG_STACK_CONTAINED = prove
 (`!(sp:int64) sk.
     sk + 352 <= 65536
     ==> contained (word_sub sp (word(sk + 352)),sk + 352)
                   (word_sub sp (word 65536),65536)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_sub (x:int64) a) (word_sub x b) = word_sub b a`] THEN
  SUBGOAL_THEN `word_sub (word 65536) (word(sk + 352)):int64 =
                word(65536 - (sk + 352))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB]; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(65536 - (sk + 352)) MOD 2 EXP 64 = 65536 - (sk + 352)`
  SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_KSSG_ALL_CONTAINED = prove
 (`!(a:int64) n (b:int64) m l.
     contained (a,n) (b,m) /\ ALL (nonoverlapping (b,m)) l
     ==> ALL (nonoverlapping (a,n)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`c:int64`; `k:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(b:int64,m:num)` THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_SIMP_TAC[]);;

(* The two bytes at ckem + 14 of a NULL ckem (the public key length of the   *)
(* KEM of the client, which an ECDHE group does not have) lie in the first   *)
(* page, which every contract has apart from its stack window and the TLS    *)
(* block                                                                     *)

let S2N_KSSG_FIRST_PAGE = prove
 (`contained (word_add (word 0:int64) (word s2n_kem__public_key_length),2)
             (word 0,4096)`,
  MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (word 0:int64) x) (word 0) = x`;
              VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* A goal nonoverlapping x y with x (or y) the window of the stack or a      *)
(* structure contained in a region apart from the other one                  *)

let S2N_KSSG_NONOV_TAC =
  let stk = `word_sub stackpointer (word(sk + 352)):int64,sk + 352` in
  let big = `word_sub stackpointer (word 65536):int64,65536` in
  let side_tac x =
    if x = stk then
      MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC big THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_KSSG_STACK_CONTAINED THEN FIRST_ASSUM ACCEPT_TAC;
        NONOVERLAPPING_TAC]
    else
      W(fun (asl,w) ->
        let cths = mapfilter (fun (_,th) ->
          match concl th with
            Comb(Comb(Const("\\/",_),
              Comb(Comb(Const("contained",_),x1),z1)),
              Comb(Comb(Const("contained",_),x2),z2)) when x1 = x && x2 = x ->
              th
          | Comb(Comb(Const("contained",_),x1),_) when x1 = x -> th
          | _ -> failwith "") asl in
        let cth = hd cths in
        (if is_disj(concl cth) then DISJ_CASES_TAC cth else ALL_TAC) THEN
        MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
        FIRST_ASSUM(fun th -> match concl th with
            Comb(Comb(Const("contained",_),x1),z1) when x1 = x ->
              EXISTS_TAC z1 THEN CONJ_TAC THENL
               [ACCEPT_TAC th; TRY(MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
                 EXISTS_TAC big THEN CONJ_TAC THENL
                  [MATCH_MP_TAC S2N_KSSG_STACK_CONTAINED THEN
                   FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
                NONOVERLAPPING_TAC]
          | _ -> NO_TAC)) in
  FIRST [NONOVERLAPPING_TAC;
         W(fun (asl,w) -> side_tac (lhand w));
         ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
         W(fun (asl,w) -> side_tac (lhand w))];;

let S2N_KSSG_SIDE_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         W(fun (asl,w) -> match w with
             Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),x)),l)
               when x = `word_sub stackpointer (word(sk + 352)):int64,
                         sk + 352` ->
               MATCH_MP_TAC S2N_KSSG_ALL_CONTAINED THEN
               MAP_EVERY EXISTS_TAC
                [`word_sub stackpointer (word 65536):int64`; `65536`]
               THEN CONJ_TAC THENL
                [MATCH_MP_TAC S2N_KSSG_STACK_CONTAINED THEN
                 FIRST_ASSUM ACCEPT_TAC;
                 FIRST_ASSUM ACCEPT_TAC]
           | Comb(Comb(Const("ALL",_),_),_) -> ALL_NONOVERLAPPING_TAC
           | _ -> NO_TAC);
         S2N_KSSG_NONOV_TAC];;

(* The implications of the hypotheses about the containment of a structure, *)
(* with their antecedents among the assumptions                              *)

let S2N_KSSG_MP_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) &&
       can (find_term (fun t -> match t with
              Const("contained",_) -> true | _ -> false)) (concl th)
    then
      W(fun (asl,w) ->
        let cjs = conjuncts(lhand(concl th)) in
        let aths = map (fun c -> snd(find (fun (_,a) -> concl a = c) asl))
                       cjs in
        ASSUME_TAC(MP th (end_itlist CONJ aths)))
    else NO_TAC));;

let S2N_KSSG_CONN_NULL = prove
 (`!(c:int64). val c + 4280 <= 2 EXP 64
               ==> nonoverlapping (word_add c (word 592),440) (word 0,1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nonoverlapping; VAL_WORD_ADD; VAL_WORD_0; VAL_WORD;
              DIMINDEX_64] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN DISJ2_TAC THEN
  SUBGOAL_THEN `(val(c:int64) + 592 MOD 2 EXP 64) MOD 2 EXP 64 =
                val c + 592` SUBST1_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN MATCH_MP_TAC MOD_LT;
    ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The frame of the theorem inside that of the contract: the frame before    *)
(* the owned regions as plain MAYCHANGE, then the regions.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSG_LEFT_ASSOC_CONV = REPEATC(GEN_REWRITE_CONV I [SEQ_ASSOC]);;

let S2N_KSSG_SUBSUMED_SEQ = prove
 (`!(a:A->A->bool) b c.
     a subsumed b ==> (a ,, c) subsumed (b ,, c)`,
  REWRITE_TAC[subsumed; seq] THEN MESON_TAC[]);;

(* The window of the theorem's stack at an offset from that of the         *)
(* contract, so that the containment is arithmetic on the offsets            *)

let S2N_KSSG_STACK_EQ = prove
 (`!(sp:int64) sk.
     sk + 352 <= 65536
     ==> word_sub sp (word(sk + 352)) =
         word_add (word_sub sp (word 65536)) (word(65536 - (sk + 352)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE);;

let S2N_KSSG_FRAME_TAC =
  FIRST_ASSUM(fun th ->
    if concl th = `sk + 352 <= 65536`
    then REWRITE_TAC[MATCH_MP S2N_KSSG_STACK_EQ th] else NO_TAC) THEN
  CONV_TAC(BINOP_CONV S2N_KSSG_LEFT_ASSOC_CONV) THEN
  MATCH_MP_TAC S2N_KSSG_SUBSUMED_SEQ THEN SUBSUMED_MAYCHANGE_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2 = prove
 (S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_gcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `kx:num`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  (* The ghosts of the theorem: the contents of the live blocks and of     *)
  (* AWS-LC's region at the state                                          *)
  MATCH_MP_TAC(INST_TYPE [`:int64#num->num`,`:B`; `:num`,`:D`]
    S2N_KSSG_ENSURES_CHOOSE) THEN
  EXISTS_TAC
   `\(c:int64#num->num) (m:num) (s:armstate).
      ALL (\blk. read (memory :> bytes blk) s = c blk)
          ((live:H->(int64#num)list) (h:H)) /\
      read (memory :> bytes(ka,kl)) s = m` THEN
  EXISTS_TAC
   `\(c:int64#num->num) (m:num). !bb. MEM bb blocks ==> c bb = cont bb` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `\blk:int64#num. read (memory :> bytes blk) s` THEN
    EXISTS_TAC `read (memory :> bytes(ka,kl)) s` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks`)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`cont':int64#num->num`; `m:num`] THEN
  BETA_TAC THEN DISCH_TAC THEN
  (* The two bytes at ckem + 14 of the state: the ghost pklen of the        *)
  (* theorem (the statement has them under ~(ckem = word 0) only)           *)
  MATCH_MP_TAC(INST_TYPE [`:int16`,`:B`; `:num`,`:D`]
    S2N_KSSG_ENSURES_CHOOSE) THEN
  EXISTS_TAC
   `\(x:int16) (y:num) (s:armstate).
      read (memory :> bytes16(word_add ckem
             (word s2n_kem__public_key_length))) s = x` THEN
  EXISTS_TAC `\(x:int16) (y:num). T` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`read (memory :> bytes16(word_add ckem
         (word s2n_kem__public_key_length))) s`; `0`] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`pk2:int16`; `y:num`] THEN
  BETA_TAC THEN DISCH_THEN(K ALL_TAC) THEN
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
   S2N_SERVER_KEY_SHARE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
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
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th))) THEN CONJ_TAC THENL
   [(* The frame *)
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_KSSG_FRAME_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  FIRST_ASSUM(fun th ->
    let _,[_;p;q;_] = strip_comb(concl th) in
    MAP_EVERY EXISTS_TAC [p; q]) THEN
  REPEAT CONJ_TAC THENL
   [(* The precondition *)
    X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `ins:bool`; `cc:num`; `kx:num`; `wc:int32`;
                  `hwm:int32`; `fl:byte`; `s:armstate`] S2N_KSSG_KEX_READ) THEN
    ASM_REWRITE_TAC[GSYM s2n_esg_conn_gcc13_O2] THEN DISCH_TAC THEN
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
    (* The postcondition *)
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
      FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_CASES_TAC `read X0 s = word 0` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN REWRITE_TAC[S2N_KSSG_W0] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN FIRST
       [REWRITE_TAC[WORD_ADD; WORD_VAL] THEN NO_TAC;
        AP_TERM_TAC THEN ARITH_TAC;
        EXISTS_TAC `tls_key_share_server
                     (ciana,(pub:num->num->byte list) (val(cnid:int32))
                            (k:num))` THEN
        ASM_REWRITE_TAC[S2N_KSSG_LENGTH_ENTRY] THEN
        EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]]];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The statement for a KEM group: helpers.                                   *)
(* ------------------------------------------------------------------------- *)

(* The bytes of a frozen block from its contents                             *)

let S2N_KSSGK_KEY_READ = prove
 (`!(l:(int64#num)list) (c:int64#num->num) a n (pkb:byte list) s.
     MEM (a,n) l /\ ALL (\b. read (memory :> bytes b) s = c b) l /\
     LENGTH pkb = n /\ c (a,n) = num_of_bytelist pkb
     ==> read (memory :> bytelist(a,n)) s = pkb`,
  REWRITE_TAC[GSYM ALL_MEM; READ_BYTELIST_EQ_BYTES] THEN MESON_TAC[]);;

(* The length of the key_exchange of a KEM group                             *)

let S2N_KSSGK_LENGTH_KE = prove
 (`!pure kf (ct:byte list) ecc.
     LENGTH(s2n_kss_ke_gcc13_O2 pure kf ct ecc) =
     if pure then LENGTH ct else LENGTH ct + LENGTH ecc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_kss_ke_gcc13_O2] THEN
  ASM_CASES_TAC `pure:bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `kf:bool` THEN ASM_REWRITE_TAC[LENGTH_APPEND] THEN
  ARITH_TAC);;

(* The facts nonoverlapping (cpkdata,val pklen) x for the regions x apart    *)
(* from the owned regions, from the block of the key in one of them          *)

let S2N_KSSGK_KEY_NONOV_TAC =
  W(fun (asl,w) ->
    let eth = snd(find (fun (_,th) -> concl th =
      `EX (contained (cpkdata:int64,val(pklen:int16)))
          (regions:(int64#num)list)`) asl) in
    let alls = mapfilter (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),r)
          when r = `regions:(int64#num)list` -> th
      | _ -> fail()) asl in
    MAP_EVERY (fun th ->
      ASSUME_TAC(MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ eth th))) alls);;

(* A goal ALL (nonoverlapping r) regions for a structure r contained in the  *)
(* library's data or in the second region                                    *)

let S2N_KSSGK_REGIONS_TAC =
  W(fun (asl,w) -> match w with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),rl)
        when rl = `regions:(int64#num)list` ->
        let cth = snd(find (fun (_,th) -> match concl th with
            Comb(Comb(Const("\\/",_),
              Comb(Comb(Const("contained",_),x1),_)),
              Comb(Comb(Const("contained",_),x2),_)) -> x1 = r && x2 = r
          | Comb(Comb(Const("contained",_),x1),_) -> x1 = r
          | _ -> false) asl) in
        let one th =
          let z = rand(concl th) in
          MATCH_MP_TAC S2N_KSSG_ALL_CONTAINED THEN
          MAP_EVERY EXISTS_TAC [fst(dest_pair z); snd(dest_pair z)] THEN
          CONJ_TAC THENL [ACCEPT_TAC th; FIRST_ASSUM ACCEPT_TAC] in
        if is_disj(concl cth) then
          DISJ_CASES_THEN one cth
        else one cth
    | _ -> NO_TAC);;

(* The containments of the KEM preferences and of their entries for an      *)
(* index j among the assumptions                                             *)

let S2N_KSSGK_PREFS_TAC =
  let find_uth asl =
    snd(find (fun (_,th) ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `groups:int64`)) (concl th) &&
      can (find_term (fun t -> match t with
             Const("contained",_) -> true | _ -> false)) (concl th)) asl) in
  TRY(W(fun (asl,w) ->
    let uth = find_uth asl in
    MP_TAC(SPEC `kprefs:int64,32` uth) THEN
    ANTS_TAC THENL [DISJ1_TAC THEN REWRITE_TAC[MEM]; DISCH_TAC])) THEN
  TRY(W(fun (asl,w) ->
    let uth = find_uth asl in
    let jth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("<",_),Var(_,_)),
             Comb(Const("val",_),Var("cnt",_))) -> true
      | _ -> false) asl) in
    let j = lhand(concl jth) in
    let inst r =
      MP_TAC(SPEC r uth) THEN
      ANTS_TAC THENL
       [DISJ2_TAC THEN EXISTS_TAC j THEN ASM_REWRITE_TAC[]; DISCH_TAC] in
    inst (vsubst [j,`j:num`] `word_add groups (word(8 * j)):int64,8`) THEN
    inst (vsubst [j,`j:num`]
      `word_add ((g:num->int64) j) (word s2n_kem_group__iana_id),2`)));;

let S2N_KSSGK_SIDE_TAC =
  FIRST [S2N_KSSGK_REGIONS_TAC; S2N_KSSG_SIDE_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof for a KEM group.                                                *)
(* ------------------------------------------------------------------------- *)

(* The implications among the assumptions whose antecedent is an assumption *)

let S2N_KSSGK_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if aconv (concl ath) (lhand(concl th))
        then MAP_EVERY ASSUME_TAC (CONJUNCTS(MP th ath)) else NO_TAC)
    else NO_TAC));;

let S2N_KSSGK_HYPS_TAC =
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
       can (find_term (fun t -> t = `s2n_kem_group_size:num`)) (concl th)
    then
      ASSUME_TAC(REWRITE_RULE[MEM]
        (SPEC `kg:int64,s2n_kem_group_size:num` th))
      THEN
      ASSUME_TAC(REWRITE_RULE[MEM] (SPEC `ckem:int64,48` th)) THEN
      ASSUME_TAC(REWRITE_RULE[MEM]
        (SPEC `word_add ckem (word s2n_kem__public_key_length):int64,2`
              th))
    else NO_TAC) THEN
  MP_TAC(SPEC `conn:int64` S2N_KSSG_CONN_NULL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[ALL; ALLPAIRS; PAIR; VAL_WORD_0] THEN
  REPEAT(CONJ_TAC ORELSE DISCH_TAC ORELSE GEN_TAC) THEN
  S2N_KSSG_MP_TAC THEN S2N_KSSGK_PREFS_TAC THEN
  S2N_KSSGK_SIDE_TAC;;

let S2N_KSSGK_PRE_TAC =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  REWRITE_TAC[s2n_kssg_frozen_repr_gcc13_O2] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `ins:bool`; `cc:num`; `kx:num`; `wc:int32`;
                `hwm:int32`; `fl:byte`; `s:armstate`] S2N_KSSG_KEX_READ) THEN
  ASM_REWRITE_TAC[GSYM s2n_esg_conn_gcc13_O2] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_kssg_kem_kex_gcc13_O2")) (concl th)
    then MP_TAC(SPEC `s:armstate`
           (REWRITE_RULE[s2n_kssg_kem_kex_gcc13_O2] th))
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "aligned_bytes_loaded")) (concl th)
    then MP_TAC(SPEC `s:armstate` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  S2N_KSSGK_RESOLVE_TAC THEN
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
  SUBGOAL_THEN
   `read (memory :> bytelist(cpkdata:int64,val(pklen:int16))) s = pkb`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KSSGK_KEY_READ THEN
    MAP_EVERY EXISTS_TAC [`bl:(int64#num)list`; `cv:int64#num->num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[];;

(* The live blocks of h are live in the state h' after the call             *)

let S2N_KSSGK_LIVE_TAC =
  FIRST_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  COND_CASES_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MEM] THEN
  TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM] THEN MESON_TAC[];;

(* The lengths of the pieces of the key_exchange put into the assumptions    *)

let S2N_KSSGK_LENGTHS_TAC =
  ASSUM_LIST(fun ths ->
    let lths = filter (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Const("LENGTH",_),_)),_) -> true
      | _ -> false) ths in
    RULE_ASSUM_TAC(REWRITE_RULE(S2N_KSSGK_LENGTH_KE :: lths)) THEN
    MAP_EVERY ASSUME_TAC lths);;

let S2N_KSSGK_POST_TAC =
  let blocks_th = `!bb. MEM bb (blocks:(int64#num)list)
                        ==> (c:int64#num->num) bb = cont bb`
  and bl_th = `!bb. MEM bb (bl:(int64#num)list)
                    ==> (c:int64#num->num) bb = cv bb`
  and allc s =
    vsubst [s,`s:armstate`]
     `ALL (\blk. read (memory :> bytes blk) s = (c:int64#num->num) blk)
          ((live:H->(int64#num)list) h)` in
  let get t = FIRST_ASSUM(fun th -> if aconv (concl th) t then MP_TAC th
                                    else NO_TAC) in
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. MEM b ((live:H->(int64#num)list) h) ==> MEM b (live (h':H))`
  ASSUME_TAC THENL [S2N_KSSGK_LIVE_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    get (allc `s:armstate`) THEN get blocks_th THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> can (term_match []
      `!b. MEM b (blocks:(int64#num)list) ==> ~MEM b bl /\ MEM b l`)
      (concl th))) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    EXISTS_TAC `h':H` THEN
    REWRITE_TAC[s2n_kssg_frozen_repr_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
    get (allc `s:armstate`) THEN get bl_th THEN
    get `ALL (\b. MEM b ((live:H->(int64#num)list) h)) bl` THEN
    get `!b. MEM b ((live:H->(int64#num)list) h) ==> MEM b (live (h':H))` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    EXISTS_TAC `read (memory :> bytes(word_add conn (word 592),440)) s` THEN
    REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_CASES_TAC `read X0 s = word 0` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REWRITE_TAC[S2N_KSSG_W0] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN
    S2N_KSSGK_LENGTHS_TAC THEN ASM_REWRITE_TAC[S2N_KSSGK_LENGTH_KE] THEN
    REPEAT CONJ_TAC THEN FIRST
     [REWRITE_TAC[WORD_ADD; WORD_VAL] THEN NO_TAC;
      AP_TERM_TAC THEN ARITH_TAC;
      W(fun (asl,w) ->
        let bth = snd(find (fun (_,th) -> match concl th with
            Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),_)),
                 Comb(Const("tls_key_share_server",_),_)) -> true
          | _ -> false) asl) in
        let d = rhs(concl bth) in
        let ke = snd(dest_pair(rand d)) in
        let ct,ecc = match snd(strip_comb ke) with
            [_;_;a;b] -> a,b | _ -> failwith "ke" in
        EXISTS_TAC d THEN
        REWRITE_TAC[s2n_kssg_kem_d_gcc13_O2; S2N_KSSG_LENGTH_ENTRY;
                    S2N_KSSGK_LENGTH_KE] THEN
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY EXISTS_TAC [rand ct; rand ecc] THEN
        ASM_REWRITE_TAC[])]];;

(* One case of the kind of group (pure or hybrid), with the case fact cth as *)
(* the last assumption: the theorem for a live key, its hypotheses, its      *)
(* frame, its precondition and its postcondition.                            *)

let S2N_KSSGK_CASE_TAC =
  FIRST_X_ASSUM(fun cth ->
    let rth = if is_neg(concl cth) then EQF_INTRO cth else EQT_INTRO cth in
    RULE_ASSUM_TAC(REWRITE_RULE[s2n_kssg_kem_l_gcc13_O2; rth]) THEN
    REWRITE_TAC[s2n_kssg_kem_l_gcc13_O2; rth] THEN ASSUME_TAC cth) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
    else NO_TAC)) THEN
  S2N_KSSGK_RESOLVE_TAC THEN
  MP_TAC(SPECL
   [`conn:int64`; `out:int64`; `word 0:int64`; `kg:int64`; `sm:int32`;
    `htype:int32`; `mn:int32`; `hs12:num`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `eprefs:int64`; `ccurve:int64`;
    `cpkey:int64`; `word 0:int16`; `word 0:int32`; `word 0:byte`;
    `word 0:int64`; `skem:int64`; `kprefs:int64`; `cnt:byte`;
    `groups:int64`; `g:num->int64`; `ids:num->int16`; `kgiana:int16`;
    `kgkem:int64`; `ckg:int64`; `ckem:int64`; `pklen:int16`;
    `cpkdata:int64`; `cpksz:int32`; `kgcurve:int64`; `kfirst:byte`;
    `enc:int64`; `knid:int32`; `ksslen:int16`; `kctlen:int16`;
    `pkb:byte list`; `hcurve:int64`; `hnid:int32`; `hcs:byte`;
    `hgk:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `m:num`; `h:H`; `c:int64#num->num`;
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
   S2N_SERVER_KEY_SHARE_SEND_LIVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL [S2N_KSSGK_HYPS_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th))) THEN CONJ_TAC THENL
   [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_KSSG_FRAME_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  FIRST_ASSUM(fun th ->
    let _,[_;p;q;_] = strip_comb(concl th) in
    MAP_EVERY EXISTS_TAC [p; q]) THEN
  REPEAT CONJ_TAC THENL
   [S2N_KSSGK_PRE_TAC; S2N_KSSGK_POST_TAC; FIRST_ASSUM ACCEPT_TAC];;

let S2N_SERVER_KEY_SHARE_SEND_GEN_KEM_GCC13_O2 = prove
 (S2N_SERVER_KEY_SHARE_SEND_GEN_KEM_GCC13_O2_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_gcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `kx:num`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; s2n_kssg_frozen_live_gcc13_O2; MEM_FILTER] THEN
  STRIP_TAC THEN
  (* The ghosts of the theorem: the contents of the live blocks and of     *)
  (* AWS-LC's region at the state, with the facts about the frozen blocks  *)
  MATCH_MP_TAC(INST_TYPE [`:int64#num->num`,`:B`; `:num`,`:D`]
    S2N_KSSG_ENSURES_CHOOSE) THEN
  EXISTS_TAC
   `\(c:int64#num->num) (m:num) (s:armstate).
      ALL (\blk. read (memory :> bytes blk) s = c blk)
          ((live:H->(int64#num)list) (h:H)) /\
      read (memory :> bytes(ka,kl)) s = m` THEN
  EXISTS_TAC
   `\(c:int64#num->num) (m:num).
      (!bb. MEM bb blocks ==> c bb = cont bb) /\
      (!bb. MEM bb (bl:(int64#num)list) ==> c bb = (cv:int64#num->num) bb) /\
      ALL (\b. MEM b ((live:H->(int64#num)list) h)) bl /\
      EX (contained (cpkdata:int64,val(pklen:int16)))
         (regions:(int64#num)list)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
    REWRITE_TAC[s2n_kssg_frozen_repr_gcc13_O2] THEN STRIP_TAC THEN
    EXISTS_TAC `\blk:int64#num. read (memory :> bytes blk) s` THEN
    EXISTS_TAC `read (memory :> bytes(ka,kl)) s` THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                  `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    MAP_EVERY (fun t -> MP_TAC(ASSUME t))
     [`ALL (\blk. read (memory :> bytes blk) s = cont blk)
          (blocks:(int64#num)list)`;
      `ALL (\b. read (memory :> bytes b) s = (cv:int64#num->num) b)
          (bl:(int64#num)list)`;
      `ALL (\b. EX (contained b) regions) ((live:H->(int64#num)list) h)`;
      `ALL (\b. MEM b ((live:H->(int64#num)list) h)) bl`;
      `MEM (cpkdata:int64,val(pklen:int16)) bl`] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:int64#num->num`; `m:num`] THEN
  BETA_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `MEM (cpkdata:int64,val(pklen:int16)) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `ALL (\b. MEM b ((live:H->(int64#num)list) h)) bl`) THEN
    MP_TAC(ASSUME `MEM (cpkdata:int64,val(pklen:int16)) bl`) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  S2N_KSSGK_KEY_NONOV_TAC THEN
  ABBREV_TAC
   `kp:int64#H = (alloc:H->num->int64#H) (h:H) (val(ksslen:int16))` THEN
  ASM_CASES_TAC `kgcurve:int64 = word(pc + data_s2n_ecc_curve_none)` THEN
  S2N_KSSGK_CASE_TAC);;
