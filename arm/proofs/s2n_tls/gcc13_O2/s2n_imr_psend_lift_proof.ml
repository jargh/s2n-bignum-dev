(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ======================================================================= *)
(* THE POST-HANDSHAKE SEND IN THE TAIL OF s2n_negotiate_impl: the lift     *)
(* S2N_IMR_PSEND of s2n_negotiate_impl_tail_spec.ml (the call of           *)
(* s2n_post_handshake_send at the end of the handshake, with nothing to    *)
(* send), from the theorem of the committed callees version of the         *)
(* function (s2n_post_handshake_send_callees_spec.ml).                     *)
(*                                                                         *)
(* The callee finds nothing pending in the stuffer handshake.io of the     *)
(* connection: it wipes it (its cursors and its mark are 0 and its tainted *)
(* flag is clear) and releases its blob when the stuffer is growable and   *)
(* the blob is not empty. The heap of the allocator is then the heap       *)
(* without that block (the other live blocks keep their contents, except   *)
(* the 40 bytes of the stuffer inside the block of the connection, which   *)
(* the callee writes), and the stuffer has the blob NULL, of size 0. The   *)
(* function returns 0.                                                     *)
(*                                                                         *)
(* The lift takes the invariant of the end of the call, s2n_imt_done, to   *)
(* the same invariant at the heap and at the state after the call, in the  *)
(* two cases of the callee: the blob is released (its size is not 0:       *)
(* S2N_IMT_PS_BLIND_F), or it is empty already and nothing is released     *)
(* (S2N_IMT_PS_BLIND_N). The zone of the call is the block of the          *)
(* connection without the 40 bytes of the stuffer (a window of the call),  *)
(* the known regions and the live blocks other than the one released; the  *)
(* parts of the invariant that do not read the stuffer or the heap are     *)
(* transferred to the state after the call by the lemmas that the          *)
(* generator of s2n_ikh_gen.ml makes for the zone (for states that agree   *)
(* outside the window except on the free bytes of the allocator: the       *)
(* regions of the allocator are in the frame of the callee). The parts     *)
(* that mention the heap (the blocks that the connection owns, the blobs   *)
(* of its stuffers, the stored ClientHello, the output buffer) are first   *)
(* moved to the heap without the blob: none of the blocks that they        *)
(* mention is the blob (S2N_IMT_HEAP_SHRINK and the lemmas before it). The *)
(* heap part of the invariant and the stuffer handshake.io are shown by    *)
(* hand: the list of the owned blocks has the blob of handshake.io as a    *)
(* parameter (s2n_imt_owned).                                              *)
(*                                                                         *)
(* The hypothesis left is the statement of the callee.                     *)
(* ======================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_tail_lib2.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_post_handshake_send_callees_spec.ml";;
needs "arm/proofs/utils/alloc_inblock.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_post_handshake_send"; "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__blob__allocated";
   "s2n_connection__handshake__io__blob__growable";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__handshake__io__alloced"; "s2n_connection_size";
   "s2n_connection__header_in"; "s2n_connection__buffer_in";
   "s2n_connection__in"; "s2n_connection__out"; "s2n_connection__alert_in";
   "s2n_connection__prf_space"; "s2n_connection__handshake__hashes";
   "s2n_connection__initial"; "s2n_connection__secure";
   "s2n_connection__client_hello__raw_message__data";
   "s2n_connection__client_hello__raw_message__size";
   "s2n_connection__config"; "s2n_config__domain_name_to_cert_map";
   "s2n_map__table"; "s2n_map__capacity";
   "s2n_cert_chain_and_key__private_key"; "libs2n_tls_size"];;

(* ----------------------------------------------------------------------- *)
(* Pure lemmas: the splice of the 40 bytes of the stuffer into the block   *)
(* of the connection, the application of the heap facts, zero words.       *)
(* ----------------------------------------------------------------------- *)

let S2N_IMT_ZERO64 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes64 a) s = word 0
     ==> read (memory :> bytes(a,8)) s = 0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64; VAL_WORD_0] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_IMT_BYTELIST_LEN = prove
 (`!(a:int64) n (s:armstate).
     LENGTH(read (memory :> bytelist(a,n)) s) = n`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_IMT_BYTELIST_READ;
              LENGTH_BYTELIST_OF_NUM]);;


let S2N_IMT_NUM_REPL0 = prove
 (`!n. num_of_bytelist (REPLICATE n (word 0:byte)) = 0`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[REPLICATE; num_of_bytelist; VAL_WORD_0] THEN ARITH_TAC);;
let S2N_IMT_TLS_NUM_ZEROS = prove
 (`!n. tls_num (tls_zeros n) = 0`,
  REWRITE_TAC[tls_num; tls_zeros; S2N_IMT_REV_REPL; S2N_IMT_NUM_REPL0]);;

let S2N_IMT_SPLICE_ARITH = prove
 (`!lo lo' mid H H' L M.
     lo < L /\ lo' < L /\ 0 < M /\
     lo' + L * (mid + M * H') = lo + L * (mid + M * H)
     ==> lo' = lo /\ H' = H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lo' + L * (mid + M * H')`; `L:num`; `mid + M * H'`;
                `lo':num`] DIVMOD_UNIQ) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [CONV_TAC NUM_RING; ASM_REWRITE_TAC[]];
                  ALL_TAC] THEN
  DISCH_THEN(fun th1 ->
   MP_TAC(SPECL [`lo + L * (mid + M * H)`; `L:num`; `mid + M * H`;
                 `lo:num`] DIVMOD_UNIQ) THEN
   ANTS_TAC THENL [CONJ_TAC THENL [CONV_TAC NUM_RING; ASM_REWRITE_TAC[]];
                   ALL_TAC] THEN
   DISCH_THEN(fun th2 ->
    FIRST_ASSUM(fun a0 ->
      if concl a0 = `lo' + L * (mid + M * H') = lo + L * (mid + M * H)`
      then
        let th1' = REWRITE_RULE[a0] th1 in
        let q = TRANS (SYM (CONJUNCT1 th1')) (CONJUNCT1 th2) in
        let r = TRANS (SYM (CONJUNCT2 th1')) (CONJUNCT2 th2) in
        MP_TAC q THEN MP_TAC r
      else NO_TAC))) THEN
  REWRITE_TAC[EQ_ADD_LCANCEL; EQ_MULT_LCANCEL] THEN
  DISCH_THEN(fun r -> DISCH_THEN(DISJ_CASES_THEN2
    (fun m0 -> ASSUME_TAC m0 THEN ASM_ARITH_TAC)
    (fun hq -> ASM_REWRITE_TAC[r; hq]))));;

let S2N_IMT_SPLICE_ARITH2 = prove
 (`!lo lo' mid H H' L M K.
     lo < L /\ lo' < L /\ 0 < M /\ K = L * M /\
     (lo' + L * mid) + K * H' = lo + L * (mid + M * H)
     ==> lo' = lo /\ H' = H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_IMT_SPLICE_ARITH THEN
  MAP_EVERY EXISTS_TAC [`mid:num`; `L:num`; `M:num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      can (find_term (fun t -> t = `H':num`)) (concl th)
    then MP_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `K:num = L * M`
    then SUBST1_TAC th else NO_TAC) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_RING) THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_ASSUM(fun th -> MP_TAC th THEN
    CONV_TAC (LAND_CONV NUM_RING) THEN CONV_TAC (RAND_CONV NUM_RING) THEN
    DISCH_THEN ACCEPT_TAC));;

let S2N_IMT_SPLICE_PARTS = prove
 (`!(b:int64) off n d (s:armstate) (s':armstate).
     read (memory :> bytes(b,(off + n) + d)) s' =
     alloc_ib_splice (read (memory :> bytes(b,(off + n) + d)) s) off n
       (read (memory :> bytes(word_add b (word off),n)) s')
     ==> read (memory :> bytes(b,off)) s' = read (memory :> bytes(b,off)) s /\
         read (memory :> bytes(word_add b (word (off + n)),d)) s' =
         read (memory :> bytes(word_add b (word (off + n)),d)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; alloc_ib_splice] THEN
  ABBREV_TAC `m = read memory (s:armstate)` THEN
  ABBREV_TAC `m' = read memory (s':armstate)` THEN
  REWRITE_TAC[READ_BYTES_MOD; READ_BYTES_DIV; READ_BYTES_MOD_LEN] THEN
  REWRITE_TAC[ARITH_RULE `MIN ((off + n) + d) off = off`;
              ARITH_RULE `((off + n) + d) - (off + n) = d`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(SPECL [`read (bytes(b:int64,off)) (m:int64->byte)`;
                      `read (bytes(b:int64,off)) (m':int64->byte)`;
                      `read (bytes(word_add b (word off),n)) (m':int64->byte)`;
                      `read (bytes(word_add b (word (off + n)),d))
                         (m:int64->byte)`;
                      `read (bytes(word_add b (word (off + n)),d))
                         (m':int64->byte)`;
                      `2 EXP (8 * off)`; `2 EXP (8 * n)`;
                      `2 EXP (8 * (off + n))`] S2N_IMT_SPLICE_ARITH2) THEN
  ASM_REWRITE_TAC[READ_BYTES_BOUND; LEFT_ADD_DISTRIB; EXP_ADD] THEN
  REWRITE_TAC[EXP_LT_0; ARITH]);;

let S2N_IMT_BYTE_SPLIT = prove
 (`!(x:int64) (b:int64).
     contained (x,1) (b,4280) /\ ~contained (x,1) (word_add b (word 1872),40)
     ==> contained (x,1) (b,1872) \/
         contained (x,1) (word_add b (word 1912),2368)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLOC_IB_CONTAINED_BYTE] THEN
  REWRITE_TAC[WORD_RULE `word_sub x (word_add b (word k)):int64 =
                         word_sub (word_sub x b) (word k)`] THEN
  ABBREV_TAC `y = word_sub (x:int64) b` THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `y:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_IMT_SPLICE_BYTE = prove
 (`!(x:int64) (b:int64) (s:armstate) (s':armstate).
     read (memory :> bytes(b,4280)) s' =
     alloc_ib_splice (read (memory :> bytes(b,4280)) s) 1872 40
       (read (memory :> bytes(word_add b (word 1872),40)) s') /\
     contained (x,1) (b,4280) /\
     nonoverlapping (x,1) (word_add b (word 1872),40)
     ==> read (memory :> bytes8 x) s' = read (memory :> bytes8 x) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `1872`; `40`; `2368`; `s:armstate`; `s':armstate`]
               S2N_IMT_SPLICE_PARTS) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`x:int64`; `b:int64`] S2N_IMT_BYTE_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `nonoverlapping (x:int64,1) (word_add b (word 1872),40)` THEN
    REWRITE_TAC[ALLOC_IB_NONOVERLAPPING_BYTES] THEN
    MESON_TAC[CONTAINED_REFL];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC S2N_IMT_BYTE_IN_BLOCK THEN EXISTS_TAC `(b:int64,1872)` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_IMT_BYTE_IN_BLOCK THEN
    EXISTS_TAC `(word_add (b:int64) (word 1912),2368)` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_IMT_APART = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (hd:int64) (hs:num).
     s2n_int_heap pc cfg conn live h ms s /\
     read (memory :> bytes64 (word_add conn (word 1872))) s = hd /\
     val(read (memory :> bytes32 (word_add conn (word 1880))) s) = hs /\
     ~(hd = word 0) /\ ~(hs = 0)
     ==> s2n_ikh_apart conn [(hd,hs)] [1632;1672;1712;1752;1816] s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun hp ->
    if negw_has_head "s2n_int_heap" hp then
      let cs = CONJUNCTS (REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF]
                            hp) in
      let pw = find (fun t -> ikh_head_is "PAIRWISE" (concl t)) cs in
      let cfgap = find (fun t -> ikh_is_all (concl t) &&
         ikh_has_const "s2n_owned" (concl t) &&
         ikh_has_const "nonoverlapping" (concl t) &&
         not (ikh_has_const "MEM" (concl t)) &&
         not (ikh_has_const "s2n_fp_foreign" (concl t))) cs in
      MAP_EVERY ASSUME_TAC
        (CONJUNCTS (MATCH_MP S2N_IKH_PW12
           (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] pw)) @
         CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL]
                      cfgap))
    else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  SUBGOAL_THEN
    `s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 1872)))
                   (s:armstate))
                (val (read (memory :> bytes32 (word_add conn (word 1880)))
                        s)) = (hd:int64,hs:num)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[s2n_fp_blk]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 1872)))
                  (s:armstate))
               (val (read (memory :> bytes32 (word_add conn (word 1880)))
                       s)) = (hd:int64,hs:num)`]) THEN
  SUBGOAL_THEN
   `nonoverlapping (hd:int64,hs:num)
      (read (memory :> bytes64 (word_add conn (word 8))) (s:armstate),552)`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_disj(concl th) &&
         (try aconv (lhand(concl th)) `hs:num = 0` with Failure _ -> false)
      then DISJ_CASES_THEN2 (fun h0 -> CONTR_TAC(MP (NOT_ELIM(ASSUME
             `~(hs:num = 0)`)) h0)) ACCEPT_TAC th
      else NO_TAC);
    ALL_TAC] THEN
  REWRITE_TAC[s2n_ikh_apart; ALL; S2N_WORD_ADD_NEST; MEM] THEN
  CONV_TAC(DEPTH_CONV (NUM_EQ_CONV ORELSEC NUM_ADD_CONV)) THEN
  REWRITE_TAC[IMP_CLAUSES; NOT_CLAUSES; OR_CLAUSES; AND_CLAUSES] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         DISCH_THEN(fun bit0 -> ASSUME_TAC bit0 THEN
                      RULE_ASSUM_TAC(REWRITE_RULE[bit0])) THEN
         FIRST [FIRST_ASSUM ACCEPT_TAC;
                ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
                FIRST_ASSUM ACCEPT_TAC];
         ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ----------------------------------------------------------------------- *)
(* The zone of the call (the connection without the 40 bytes of the        *)
(* stuffer handshake.io, the known regions) and its table of transfer      *)
(* lemmas.                                                                 *)
(* ----------------------------------------------------------------------- *)

let imt_ps_cp = `[(0,1872); (1912,2368)]:(num#num)list`;;
let imt_ps_k =
  `[word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
    ka:int64,kl:num; io:int64,iol:num]`;;
let imt_ps_sel = `[1632;1672;1712;1752;1816]:num list`;;
let (imt_ps_tbl, imt_ps_extra, imt_ps_tie, imt_ps_unc) =
  imt_build_table true imt_ps_cp imt_ps_k imt_ps_sel;;

(* ----------------------------------------------------------------------- *)
(* The heap part of the invariant with the blob of handshake.io as a pair  *)
(* of parameters, the shape with them, and their transfer.                 *)
(* ----------------------------------------------------------------------- *)

(* the blocks of the connection, as a function of the blob of handshake.io *)
let s2n_imt_owned = new_definition
 `s2n_imt_owned (conn:int64) (s:armstate) (hdp:int64) (hsn:num) :
    (int64#num)list =
    let rd64 = (\off. read (memory :> bytes64 (word_add conn (word off))) s)
    and rd32 = (\off. val(read (memory :> bytes32
                           (word_add conn (word off))) s))
    and rd8 = (\off. read (memory :> bytes8 (word_add conn (word off))) s) in
    let stf = (\off. if bit 0 (rd8 (off + 36))
                     then s2n_fp_blk (rd64 off) (rd32 (off + 8))
                     else (word 0,0)) in
    [conn,s2n_connection_size;
     s2n_fp_blk (rd64 s2n_connection__prf_space) s2n_prf_working_space_size;
     s2n_fp_blk (rd64 s2n_connection__handshake__hashes)
                s2n_handshake_hashes_size;
     s2n_fp_blk (rd64 s2n_connection__initial) s2n_crypto_parameters_size;
     s2n_fp_blk (rd64 s2n_connection__secure) s2n_crypto_parameters_size;
     stf s2n_connection__header_in; stf s2n_connection__buffer_in;
     stf s2n_connection__in; stf s2n_connection__out;
     stf s2n_connection__alert_in;
     s2n_fp_blk hdp hsn;
     s2n_fp_blk (rd64 s2n_connection__client_hello__raw_message__data)
                (rd32 s2n_connection__client_hello__raw_message__size)]`;;

(* the shape, with the blob of handshake.io as parameters *)
let s2n_imt_shape = new_definition
 `s2n_imt_shape (conn:int64) (s:armstate) (hdp:int64) (hsw:int32) <=>
    read (memory :> bytes64
      (word_add conn (word s2n_connection__header_in))) s =
    word_add conn (word s2n_connection__header_in_data) /\
    read (memory :> bytes32
      (word_add conn (word (s2n_connection__header_in + 8)))) s = word 5 /\
    bit 0 (read (memory :> bytes8
      (word_add conn (word (s2n_connection__buffer_in + 36)))) s) /\
    bit 0 (read (memory :> bytes8
      (word_add conn (word (s2n_connection__out + 36)))) s) /\
    ALL (\off. read (memory :> bytes64 (word_add conn (word off))) s = word 0
               ==> read (memory :> bytes32
                     (word_add conn (word (off + 8)))) s = word 0)
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__out; s2n_connection__alert_in] /\
    (hdp = word 0 ==> hsw = word 0) /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__alert_in))) s =
    word_add conn (word s2n_connection__alert_in_data) /\
    read (memory :> bytes32
      (word_add conn (word (s2n_connection__alert_in + 8)))) s = word 2`;;

(* the heap part of the invariant with the list of the owned blocks and the *)
(* shape as parameters *)
let s2n_imt_heap_p = new_definition
 `s2n_imt_heap_p (pc:num) (cfg:tls_cfg) (conn:int64)
    (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s:armstate) (ow:(int64#num)list) (shp:bool) <=>
    shp /\ s2n_int_blobs conn live h s /\
    ALL (\b. SND b = 0 \/ MEM b (live h)) ow /\
    PAIRWISE nonoverlapping ow /\
    (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
     MEM (config,s2n_config_size) (live h) /\
     ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size) (live h) /\
              MEM (read (memory :> bytes64
                    (word_add (SND p)
                      (word s2n_cert_chain_and_key__private_key))) s,48)
                  (live h))
         (s2n_default_certs config s)) /\
    (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
     let map = read (memory :> bytes64
                (word_add config (word s2n_config__domain_name_to_cert_map)))
                s in
     let tbl = read (memory :> bytes64
                (word_add map (word s2n_map__table))) s
     and cap = val(read (memory :> bytes32
                (word_add map (word s2n_map__capacity))) s) in
     ALL (\r. SND r = 0 \/ nonoverlapping r (config,s2n_config_size))
         (APPEND (s2n_fp_certs (s2n_default_certs config s)
                               (tls_cfg_certs cfg) s)
                 (if map = word 0 then []
                  else APPEND [map,24; tbl,48 * cap]
                              (s2n_fp_map_only tbl cap s)))) /\
    ALL (\r. EX (contained r) [word 0,4096; word pc,libs2n_size;
                               word(pc + libs2n_data),libs2n_data_size] \/
             (EX (contained r) (live h) /\ ALL (nonoverlapping r) ow))
        (s2n_fp_foreign cfg conn ms s) /\
    (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
     ALL (\r. SND r = 0 \/ nonoverlapping r (config,s2n_config_size)) ow)`;;

let S2N_IMT_HEAP_P = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_heap pc cfg conn live h ms s <=>
     s2n_imt_heap_p pc cfg conn live h ms s (s2n_owned conn s)
       (s2n_int_shape conn s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_heap; s2n_imt_heap_p; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[CONJ_ASSOC]);;

(* the blocks and the shape of the connection at the state s with the blob *)
(* of handshake.io read from the state                                     *)
let S2N_IMT_OWNED_READ = prove
 (`!(conn:int64) (s:armstate).
     s2n_owned conn s =
     s2n_imt_owned conn s
       (read (memory :> bytes64 (word_add conn
          (word s2n_connection__handshake__io__blob__data))) s)
       (val(read (memory :> bytes32 (word_add conn
          (word s2n_connection__handshake__io__blob__size))) s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_owned; s2n_imt_owned; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REFL_TAC);;

let S2N_IMT_SHAPE_READ = prove
 (`!(conn:int64) (s:armstate).
     s2n_int_shape conn s <=>
     s2n_imt_shape conn s
       (read (memory :> bytes64 (word_add conn
          (word s2n_connection__handshake__io__blob__data))) s)
       (read (memory :> bytes32 (word_add conn
          (word s2n_connection__handshake__io__blob__size))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_shape; s2n_imt_shape; ALL] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[CONJ_ASSOC]);;

(* the blocks of the connection before and after the blob of handshake.io *)
let s2n_imt_owa = new_definition
 `s2n_imt_owa (conn:int64) (s:armstate) : (int64#num)list =
    let rd64 = (\off. read (memory :> bytes64 (word_add conn (word off))) s)
    and rd32 = (\off. val(read (memory :> bytes32
                           (word_add conn (word off))) s))
    and rd8 = (\off. read (memory :> bytes8 (word_add conn (word off))) s) in
    let stf = (\off. if bit 0 (rd8 (off + 36))
                     then s2n_fp_blk (rd64 off) (rd32 (off + 8))
                     else (word 0,0)) in
    [conn,s2n_connection_size;
     s2n_fp_blk (rd64 s2n_connection__prf_space) s2n_prf_working_space_size;
     s2n_fp_blk (rd64 s2n_connection__handshake__hashes)
                s2n_handshake_hashes_size;
     s2n_fp_blk (rd64 s2n_connection__initial) s2n_crypto_parameters_size;
     s2n_fp_blk (rd64 s2n_connection__secure) s2n_crypto_parameters_size;
     stf s2n_connection__header_in; stf s2n_connection__buffer_in;
     stf s2n_connection__in; stf s2n_connection__out;
     stf s2n_connection__alert_in]`;;

let s2n_imt_owb = new_definition
 `s2n_imt_owb (conn:int64) (s:armstate) : (int64#num)list =
    [s2n_fp_blk (read (memory :> bytes64 (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s)
        (val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__client_hello__raw_message__size))) s))]`;;

let S2N_IMT_OWNED_SPLIT = prove
 (`!(conn:int64) (s:armstate) (hdp:int64) hsn.
     s2n_imt_owned conn s hdp hsn =
     APPEND (s2n_imt_owa conn s)
            (CONS (s2n_fp_blk hdp hsn) (s2n_imt_owb conn s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_imt_owned; s2n_imt_owa; s2n_imt_owb; LET_DEF;
              LET_END_DEF; APPEND] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REFL_TAC);;

let S2N_IMT_HEAP_P_SPLIT = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate) ow
    shp.
     s2n_imt_heap_p pc cfg conn live h ms s ow shp <=>
     shp /\ s2n_imt_heap_p pc cfg conn live h ms s ow T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_imt_heap_p] THEN CONV_TAC TAUT);;

let S2N_IMT_SHAPE_ZERO = prove
 (`!(conn:int64) (s:armstate) (hdp:int64) (hsw:int32).
     s2n_imt_shape conn s hdp hsw
     ==> s2n_imt_shape conn s (word 0) (word 0)`,
  REWRITE_TAC[s2n_imt_shape] THEN CONV_TAC TAUT);;

let s2n_imt_fpl_hi_c = new_definition
 `s2n_imt_fpl_hi_c (conn:int64) : (int64#num)list =
    APPEND (s2n_fpl_hi_stuffer conn s2n_connection__header_in)
     (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__buffer_in)
      (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__in)
       (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__out)
        (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__alert_in)
          [word_add conn (word s2n_connection__prf_space),8;
           word_add conn (word s2n_connection__handshake__hashes),8;
           word_add conn (word s2n_connection__initial),8;
           word_add conn (word s2n_connection__secure),8;
           word_add conn
             (word s2n_connection__client_hello__raw_message__data),8;
           word_add conn
             (word s2n_connection__client_hello__raw_message__size),4]))))`;;

let s2n_imt_fpl_heap = new_definition
 `s2n_imt_fpl_heap (cfg:tls_cfg) (conn:int64) (ms:(byte list)list)
                   (s:armstate) : (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    APPEND (s2n_imt_fpl_hi_c conn)
     (APPEND (s2n_fpl_roots conn s)
      (APPEND (s2n_fpl_map conn s)
       (APPEND (s2n_fp_default_certs config)
        (APPEND (s2n_fp_default_pkeys config s)
         (APPEND (s2n_fp_certs (s2n_default_certs config s)
                               (tls_cfg_certs cfg) s)
                 (s2n_fp_foreign cfg conn ms s))))))`;;

let S2N_IMT_OWNED_EQ = prove
 (`!(conn:int64) (s:armstate) (s':armstate) (hdp:int64) (hsn:num).
     s2n_agree (s2n_imt_fpl_hi_c conn) s s'
     ==> s2n_imt_owned conn s' hdp hsn = s2n_imt_owned conn s hdp hsn`,
  S2N_AGREE_LEAF_TAC [s2n_imt_fpl_hi_c; s2n_fpl_hi_stuffer]
    [s2n_imt_owned; s2n_fp_blk] []);;

let S2N_IMT_AGREE_HEAP_P = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (s':armstate) (ow:(int64#num)list) (shp:bool).
     s2n_agree (s2n_imt_fpl_heap cfg conn ms s) s s'
     ==> (s2n_imt_heap_p pc cfg conn live h ms s' ow shp <=>
          s2n_imt_heap_p pc cfg conn live h ms s ow shp)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0` THEN
  DISCH_TAC THEN
  S2N_AGREE_BODY_TAC
   [s2n_imt_fpl_heap; s2n_imt_fpl_hi_c; s2n_fpl_hi_stuffer; s2n_fpl_map;
    s2n_fpl_map_c; s2n_fpl_map_f]
   [s2n_imt_heap_p; s2n_int_blobs; ALL]
   [S2N_AGREE_DEFAULT_CERTS; S2N_FP_CERTS_AGREE; S2N_FP_MAP_ONLY_EQ;
    S2N_FP_FOREIGN_EQ; S2N_HEAP_PKEYS_AGREE_N]);;

let S2N_IMT_AGREE_SHAPE = prove
 (`!(conn:int64) (s:armstate) (s':armstate) (hdp:int64) (hsw:int32).
     s2n_agree (s2n_imt_fpl_hi_c conn) s s'
     ==> (s2n_imt_shape conn s' hdp hsw <=> s2n_imt_shape conn s hdp hsw)`,
  S2N_AGREE_LEAF_TAC [s2n_imt_fpl_hi_c; s2n_fpl_hi_stuffer]
    [s2n_imt_shape; ALL] []);;

let imt_heap_p_template : string * term * tactic =
 "HEAP_P",
  `s2n_cfg_rel (pkv:num->int64->num option) ka kl (conn:int64) cfg
     (s:armstate) /\
   s2n_ikh_pkg conn (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_imt_fpl_heap cfg conn ms s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_ikh_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_IKH_PKG_FACTS pk) else NO_TAC) THEN
  REWRITE_TAC[s2n_imt_fpl_heap; LET_DEF; LET_END_DEF; S2N_IKH_ZC_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [(* the fields of the connection *)
    S2N_IKH_FIELDS_TAC [s2n_imt_fpl_hi_c; s2n_fpl_hi_stuffer];
    (* the roots *)
    REWRITE_TAC[s2n_fpl_roots; LET_DEF; LET_END_DEF; S2N_IKH_ZC_NIL;
                S2N_IKH_ZC_CONS; S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IKH_ATOM_TAC];
    (* the map *)
    REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; S2N_IKH_ZC_APPEND;
                S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
    CONJ_TAC THENL
     [S2N_IKH_ATOM_TAC;
      MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
      EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s:armstate)` THEN
      ASM_REWRITE_TAC[S2N_FPL_MAP_F_IN_CFG_OK]];
    (* the slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_certs; MAP; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
                S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IKH_ATOM_TAC];
    (* the private key slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_pkeys] THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
      `\p:num#int64. (word_add (SND p)
                       (word s2n_cert_chain_and_key__private_key),8)`
      S2N_IKH_ZC_MAP_LIST)) THEN
    X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                  `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `p:num#int64`]
                 S2N_CFG_REL_CERT_MEM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[SND] THEN
    MATCH_MP_TAC S2N_IKH_ZC_MEM2 THEN
    EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
    EXISTS_TAC `SND (p:num#int64)` THEN
    EXISTS_TAC `(s2n_cert_chain_and_key_size:num)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    (* the certificates of cfg_rel *)
    MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[S2N_FP_CERTS_IN_CFG_REL];
    (* the foreign regions *)
    REWRITE_TAC[s2n_fp_foreign; S2N_IKH_ZC_APPEND] THEN ASM_REWRITE_TAC[]];;

let imt_shape_template : string * term * tactic =
 "SHAPE_P",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms0:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_imt_fpl_hi_c conn)`,
  STRIP_TAC THEN
  REWRITE_TAC[s2n_imt_fpl_hi_c; S2N_IKH_ZC_APPEND] THEN
  S2N_IKH_FIELDS_TAC [s2n_imt_fpl_hi_c; s2n_fpl_hi_stuffer];;
let imt_ps_heap_zc = ikh_prove_one imt_ps_cp imt_ps_k imt_ps_sel
  imt_heap_p_template;;
let imt_ps_shape_zc = ikh_prove_one imt_ps_cp imt_ps_k imt_ps_sel
  imt_shape_template;;

let imt_ps_heap_xf = s2n_ikh_xf_build_rio S2N_IMT_AGREE_HEAP_P imt_ps_heap_zc;;
let imt_ps_shape_xf = s2n_ikh_xf_build_rio S2N_IMT_AGREE_SHAPE
  imt_ps_shape_zc;;
let imt_ps_keys_zc = ikh_prove_one imt_ps_cp imt_ps_k imt_ps_sel
  imt_keys_template;;
let imt_ps_keys_xf = s2n_ikh_xf_build_rio S2N_IMT_KEYS_KEEP imt_ps_keys_zc;;

let S2N_IMT_OWNED_IFF = prove
 (`!(conn:int64) (s:armstate) (s':armstate) (hdp:int64) hsn
    (ow:(int64#num)list).
     s2n_agree (s2n_imt_fpl_hi_c conn) s s'
     ==> (s2n_imt_owned conn s' hdp hsn = ow <=>
          s2n_imt_owned conn s hdp hsn = ow)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`; `hdp:int64`;
                `hsn:num`] S2N_IMT_OWNED_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let imt_ps_owned_xf = s2n_ikh_xf_build_rio S2N_IMT_OWNED_IFF imt_ps_shape_zc;;

let S2N_IMT_FLAGS_BITS = prove
 (`!fl:byte. (bit 0 (word_and fl (word 251)) <=> bit 0 fl) /\
             (bit 1 (word_and fl (word 251)) <=> bit 1 fl) /\
             ~bit 2 (word_and fl (word 251))`,
  GEN_TAC THEN CONV_TAC(BITBLAST_RULE));;

let S2N_IMT_BYTELIST_NIL = prove
 (`!(a:int64) (s:armstate). read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_IMT_BYTELIST_READ;
              bytelist_of_num]);;

(* ----------------------------------------------------------------------- *)
(* The release of the blob: the live blocks of the allocator other than    *)
(* it, the lists of the owned blocks, the foreign regions.                 *)
(* ----------------------------------------------------------------------- *)

let S2N_IMT_NOV_EMPTY = prove
 (`!(a:int64) (b:int64) n.
     nonoverlapping (a,0) (b,n) /\ nonoverlapping (b,n) (a,0)`,
  REWRITE_TAC[NONOVERLAPPING; LT] THEN MESON_TAC[]);;
let S2N_IMT_CONT_EMPTY = prove
 (`!(a:int64) (b:int64) n. contained (a,0) (b,n)`,
  REWRITE_TAC[CONTAINED; LT]);;

let S2N_IMT_CONT_NOV_EMPTY = prove
 (`!(a:int64) m (b:int64) n.
     contained (a,m) (b,n) /\ nonoverlapping (a,m) (b,n) ==> m = 0`,
  REWRITE_TAC[CONTAINED; NONOVERLAPPING] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `0 < m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th -> is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  ASM_MESON_TAC[]);;

let S2N_IMT_LIVE_NE = prove
 (`!(l:(int64#num)list) (b:int64#num) (hd:int64) hs.
     ALL (\(q:int64,m:num). q = hd ==> m = hs) l /\ MEM b l /\
     nonoverlapping b (hd,hs) /\ ~(hs = 0)
     ==> ~(FST b = hd)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`; `hd:int64`; `hs:num`] THEN
  REWRITE_TAC[FST; GSYM ALL_MEM; FORALL_PAIR_THM] THEN STRIP_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`hd:int64`; `m:num`] o
    check (fun th -> is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `nonoverlapping (hd:int64,hs:num) (hd,hs)` THEN
  REWRITE_TAC[NONOVERLAPPING] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < hs <=> ~(hs = 0)`]);;

let S2N_IMT_MEM_SHRINK = prove
 (`!(l:(int64#num)list) (l1:(int64#num)list) (b:int64#num) (hd:int64).
     l1 = FILTER (\(q:int64,n:num). ~(q = hd)) l
     ==> (MEM b l1 <=> MEM b l /\ ~(FST b = hd))`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`b:int64#num`,`b:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MEM_FILTER; FST] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC TAUT);;

(* an element of a list of regions that is a live block other than that of *)
(* handshake.io stays live when it is released                              *)
let S2N_IMT_OW_ELEM = prove
 (`!(l:(int64#num)list) (l1:(int64#num)list) (b:int64#num) (hd:int64) hs.
     l1 = FILTER (\(q:int64,n:num). ~(q = hd)) l /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) l /\ ~(hs = 0) /\
     (SND b = 0 \/ MEM b l) /\ nonoverlapping b (hd,hs)
     ==> SND b = 0 \/ MEM b l1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(fun th -> if is_disj(concl th) then DISJ_CASES_TAC th
                          else NO_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN
  MP_TAC(SPECL [`l:(int64#num)list`; `l1:(int64#num)list`; `b:int64#num`;
                `hd:int64`] S2N_IMT_MEM_SHRINK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`l:(int64#num)list`; `b:int64#num`; `hd:int64`; `hs:num`]
               S2N_IMT_LIVE_NE) THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMT_OW_MEM = prove
 (`!(l:(int64#num)list) (l1:(int64#num)list) A B (hd:int64) hs.
     l1 = FILTER (\(q:int64,n:num). ~(q = hd)) l /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) l /\ ~(hs = 0) /\
     ALL (\b. SND b = 0 \/ MEM b l) (APPEND A (CONS (hd,hs) B)) /\
     PAIRWISE nonoverlapping (APPEND A (CONS (hd,hs) B))
     ==> ALL (\b. SND b = 0 \/ MEM b l1)
           (APPEND A (CONS (word 0:int64,0) B))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL_APPEND; ALL; PAIRWISE_APPEND; PAIRWISE] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[SND] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_IMT_OW_ELEM THEN
    MAP_EVERY EXISTS_TAC [`l:(int64#num)list`; `hd:int64`; `hs:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ALL (\b:int64#num. SND b = 0 \/ MEM b l) A` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `b:int64#num`) THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th ->
        if is_forall(concl th) &&
           can (find_term (fun t -> t = `A:(int64#num)list`)) (concl th)
        then MP_TAC(SPECL [`b:int64#num`; `(hd:int64,hs:num)`] th)
        else NO_TAC) THEN
      ASM_REWRITE_TAC[MEM]];
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_IMT_OW_ELEM THEN
    MAP_EVERY EXISTS_TAC [`l:(int64#num)list`; `hd:int64`; `hs:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ALL (\b:int64#num. SND b = 0 \/ MEM b l) B` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `b:int64#num`) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_IMT_NOV_SYM THEN
      UNDISCH_TAC `ALL (nonoverlapping (hd:int64,hs:num)) B` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `b:int64#num`) THEN ASM_REWRITE_TAC[]]]);;

let S2N_IMT_OW_PAIRWISE = prove
 (`!A B (hd:int64) hs.
     PAIRWISE nonoverlapping (APPEND A (CONS (hd,hs) B))
     ==> PAIRWISE nonoverlapping (APPEND A (CONS (word 0:int64,0) B))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; S2N_IMT_NOV_EMPTY];
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:int64#num`; `y:int64#num`] THEN
    REWRITE_TAC[MEM] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; S2N_IMT_NOV_EMPTY];
      FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
          can (find_term (fun t -> t = `A:(int64#num)list`)) (concl th)
        then MP_TAC(SPECL [`x:int64#num`; `y:int64#num`] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[MEM]]]);;

let S2N_IMT_ALL_REPL = prove
 (`!(P:A->bool) A B x y.
     ALL P (APPEND A (CONS x B)) /\ P y ==> ALL P (APPEND A (CONS y B))`,
  REWRITE_TAC[ALL_APPEND; ALL] THEN MESON_TAC[]);;

let S2N_IMT_FOREIGN_ELEM = prove
 (`!(r:int64#num) (l:(int64#num)list) (l1:(int64#num)list) (b0:int64#num)
    A B (hd:int64) hs.
     l1 = FILTER (\(q:int64,n:num). ~(q = hd)) l /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) l /\ ~(hs = 0) /\
     MEM b0 l1 /\
     EX (contained r) l /\ ALL (nonoverlapping r) (APPEND A (CONS (hd,hs) B))
     ==> EX (contained r) l1 /\
         ALL (nonoverlapping r) (APPEND A (CONS (word 0:int64,0) B))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `EX (contained (r:int64#num)) (l:(int64#num)list)` THEN
    REWRITE_TAC[GSYM EX_MEM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[GSYM EX_MEM] THEN
    ASM_CASES_TAC `FST (b:int64#num) = hd` THENL
     [(* b is the block of handshake.io *)
      SUBGOAL_THEN `b:int64#num = (hd,hs)` ASSUME_TAC THENL
       [UNDISCH_TAC `MEM (b:int64#num) l` THEN
        UNDISCH_TAC `ALL (\(q:int64,m:num). q = hd ==> m = hs) l` THEN
        UNDISCH_TAC `FST (b:int64#num) = hd` THEN
        SPEC_TAC(`b:int64#num`,`b:int64#num`) THEN
        REWRITE_TAC[FORALL_PAIR_THM; FST; GSYM ALL_MEM] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `SND (r:int64#num) = 0` ASSUME_TAC THENL
       [MP_TAC(SPECL [`FST (r:int64#num)`; `SND (r:int64#num)`;
                      `hd:int64`; `hs:num`] S2N_IMT_CONT_NOV_EMPTY) THEN
        REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THENL
         [ASM_MESON_TAC[];
          UNDISCH_TAC `ALL (nonoverlapping (r:int64#num))
            (APPEND A (CONS (hd:int64,hs:num) B))` THEN
          REWRITE_TAC[ALL_APPEND; ALL] THEN MESON_TAC[]];
        ALL_TAC] THEN
      EXISTS_TAC `b0:int64#num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `SND (r:int64#num) = 0` THEN
      SPEC_TAC(`r:int64#num`,`r:int64#num`) THEN
      SPEC_TAC(`b0:int64#num`,`b0:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; SND] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[S2N_IMT_CONT_EMPTY];
      EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`l:(int64#num)list`; `l1:(int64#num)list`;
                    `b:int64#num`; `hd:int64`] S2N_IMT_MEM_SHRINK) THEN
      ASM_REWRITE_TAC[]];
    UNDISCH_TAC `ALL (nonoverlapping (r:int64#num))
       (APPEND A (CONS (hd:int64,hs:num) B))` THEN
    REWRITE_TAC[ALL_APPEND; ALL] THEN
    SPEC_TAC(`r:int64#num`,`r:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; S2N_IMT_NOV_EMPTY] THEN MESON_TAC[]]);;

let S2N_IMT_HEAP_SHRINK = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) ms
    (s:armstate) A B (hd:int64) hs (b0:int64#num).
     s2n_imt_heap_p pc cfg conn live h ms s
       (APPEND A (CONS (hd,hs) B)) T /\
     live h1 = FILTER (\(q:int64,n:num). ~(q = hd)) (live h) /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) (live h) /\ ~(hs = 0) /\
     MEM b0 (live h1) /\ s2n_int_blobs conn live h1 s /\
     (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
      MEM (config,s2n_config_size) (live h1) /\
      ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size) (live h1) /\
               MEM (read (memory :> bytes64
                     (word_add (SND p)
                       (word s2n_cert_chain_and_key__private_key))) s,48)
                   (live h1))
          (s2n_default_certs config s))
     ==> s2n_imt_heap_p pc cfg conn live h1 ms s
           (APPEND A (CONS (word 0:int64,0) B)) T`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_imt_heap_p] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [(* the blocks of ow are live or empty *)
    MP_TAC(SPECL [`live (h:H):(int64#num)list`; `live (h1:H):(int64#num)list`;
                  `A:(int64#num)list`; `B:(int64#num)list`; `hd:int64`;
                  `hs:num`] S2N_IMT_OW_MEM) THEN
    ASM_REWRITE_TAC[];
    (* pairwise *)
    MP_TAC(SPECL [`A:(int64#num)list`; `B:(int64#num)list`; `hd:int64`;
                  `hs:num`] S2N_IMT_OW_PAIRWISE) THEN
    ASM_REWRITE_TAC[];
    (* the foreign regions *)
    FIRST_X_ASSUM(fun th ->
      if is_comb(concl th) && ikh_head_is "ALL" (concl th) &&
         can (find_term (fun t -> try fst(dest_const t) = "s2n_fp_foreign"
                                  with Failure _ -> false)) (concl th)
      then MP_TAC th else NO_TAC) THEN
    MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `r:int64#num` THEN BETA_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
      (fun th -> DISJ2_TAC THEN ASSUME_TAC th)) THEN
    MP_TAC(SPECL [`r:int64#num`; `live (h:H):(int64#num)list`;
                  `FILTER (\(q:int64,n:num). ~(q = hd)) (live (h:H))`;
                  `b0:int64#num`; `A:(int64#num)list`; `B:(int64#num)list`;
                  `hd:int64`; `hs:num`] S2N_IMT_FOREIGN_ELEM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REFL_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(fun th -> if concl th = `MEM (b0:int64#num) (live (h1:H))`
          then MP_TAC th else NO_TAC) THEN
        FIRST_ASSUM(fun th -> if concl th =
           `live (h1:H) = FILTER (\(q:int64,n:num). ~(q = hd)) (live (h:H))`
           then SUBST1_TAC th else NO_TAC) THEN
        DISCH_THEN ACCEPT_TAC;
        FIRST_ASSUM(fun th -> if is_conj(concl th) &&
           ikh_head_is "EX" (lhand(concl th)) then
           ACCEPT_TAC(CONJUNCT1 th) else NO_TAC);
        FIRST_ASSUM(fun th -> if is_conj(concl th) &&
           ikh_head_is "EX" (lhand(concl th)) then
           ACCEPT_TAC(CONJUNCT2 th) else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    (* the last conjunct *)
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC S2N_IMT_ALL_REPL THEN EXISTS_TAC `(hd:int64,hs:num)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        let c = concl th in
        if is_comb c && is_comb (rator c) &&
           (match rator(rator c) with Const("LET",_) -> true | _ -> false) &&
           can (find_term (fun t -> t = `hs:num`)) c
        then MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) else NO_TAC) THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN DISCH_THEN ACCEPT_TAC;
      BETA_TAC THEN REWRITE_TAC[]]]);;

(* ----------------------------------------------------------------------- *)
(* The parts of the invariant that mention the heap, at the heap without   *)
(* the blob (the blocks that they mention are not the blob).               *)
(* ----------------------------------------------------------------------- *)

(* generic membership lemmas for the pre-state shrink *)
let S2N_IMT_MEM_NOV = prove
 (`!(l:(int64#num)list) (l1:(int64#num)list) (b:int64#num) (hd:int64) hs.
     l1 = FILTER (\(q:int64,n:num). ~(q = hd)) l /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) l /\ ~(hs = 0) /\
     MEM b l /\ nonoverlapping b (hd,hs)
     ==> MEM b l1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`l:(int64#num)list`; `l1:(int64#num)list`; `b:int64#num`;
                `hd:int64`] S2N_IMT_MEM_SHRINK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`l:(int64#num)list`; `b:int64#num`; `hd:int64`; `hs:num`]
               S2N_IMT_LIVE_NE) THEN
  ASM_REWRITE_TAC[]);;

(* a conditional pointer to a block that is apart from the released one *)
let S2N_IMT_PTR_SHRINK = prove
 (`!(l:(int64#num)list) (l1:(int64#num)list) (p:int64) n (hd:int64) hs.
     l1 = FILTER (\(q:int64,n:num). ~(q = hd)) l /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) l /\ ~(hs = 0) /\
     (~(p = word 0) ==> MEM (p,n) l) /\
     nonoverlapping (s2n_fp_blk p n) (hd,hs)
     ==> (~(p = word 0) ==> MEM (p,n) l1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  DISCH_TAC THEN MATCH_MP_TAC S2N_IMT_MEM_NOV THEN
  MAP_EVERY EXISTS_TAC [`l:(int64#num)list`; `hd:int64`; `hs:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `~(p:int64 = word 0) ==> MEM (p,n) (l:(int64#num)list)` THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `nonoverlapping (s2n_fp_blk (p:int64) n) (hd:int64,hs:num)`
      THEN
    ASM_REWRITE_TAC[s2n_fp_blk]]);;

let S2N_IMT_SRV_HEAP_SHRINK = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) (s:armstate)
    (hd:int64) hs sel.
     live h1 = FILTER (\(q:int64,n:num). ~(q = hd)) (live h) /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) (live h) /\ ~(hs = 0) /\
     s2n_ikh_apart conn [(hd,hs)] sel s /\
     MEM (conn,s2n_connection_size) (live h1) /\
     s2n_srv_heap conn live h s
     ==> s2n_srv_heap conn live h1 s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_heap; s2n_ikh_apart; ALL; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC S2N_IMT_PTR_SHRINK THEN
  EXISTS_TAC `live (h:H):(int64#num)list` THEN
  EXISTS_TAC `hd:int64` THEN EXISTS_TAC `hs:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMT_STF_ABS0 = prove
 (`!(d:int64) n (l:(int64#num)list) (l1:(int64#num)list) (hd:int64) hs.
     l1 = FILTER (\(q:int64,n:num). ~(q = hd)) l /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) l /\ ~(hs = 0) /\
     ~(hd = word 0) /\
     nonoverlapping (s2n_fp_blk d n) (hd,hs) /\
     (d = word 0 \/ MEM (d,n) l)
     ==> (d = word 0 \/ MEM (d,n) l1) /\ ~(d = hd)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_CASES_TAC `d:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> if concl th = `~(hd:int64 = word 0)`
      then MP_TAC th else NO_TAC) THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (d:int64,n:num) (l:(int64#num)list)` ASSUME_TAC THENL
   [UNDISCH_TAC `d:int64 = word 0 \/ MEM (d,n) (l:(int64#num)list)` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (d:int64,n:num) (hd:int64,hs:num)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `nonoverlapping (s2n_fp_blk (d:int64) (n:num))
     (hd:int64,hs:num)` THEN
    ASM_REWRITE_TAC[s2n_fp_blk]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d:int64 = hd)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`l:(int64#num)list`; `d:int64,n:num`; `hd:int64`; `hs:num`]
                 S2N_IMT_LIVE_NE) THEN
    ASM_REWRITE_TAC[FST]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_IMT_MEM_NOV THEN
  MAP_EVERY EXISTS_TAC [`l:(int64#num)list`; `hd:int64`; `hs:num`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMT_STF_ABS = prove
 (`!(d:int64) n (fl:bool) (l:(int64#num)list) (l1:(int64#num)list)
    (hd:int64) hs.
     l1 = FILTER (\(q:int64,n:num). ~(q = hd)) l /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) l /\ ~(hs = 0) /\
     ~(hd = word 0) /\
     (fl ==> nonoverlapping (s2n_fp_blk d n) (hd,hs)) /\
     (fl ==> d = word 0 \/ MEM (d,n) l)
     ==> (fl ==> d = word 0 \/ MEM (d,n) l1) /\ (fl ==> ~(d = hd))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `fl:bool` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`d:int64`; `n:num`; `l:(int64#num)list`;
                `l1:(int64#num)list`; `hd:int64`; `hs:num`] S2N_IMT_STF_ABS0)
                  THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMT_STF_SHRINK = prove
 (`!(st:int64) (live:H->(int64#num)list) (h:H) (h1:H) (s:armstate)
    (hd:int64) hs.
     live h1 = FILTER (\(q:int64,n:num). ~(q = hd)) (live h) /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) (live h) /\ ~(hs = 0) /\
     ~(hd = word 0) /\
     (bit 0 (read (memory :> bytes8 (word_add st (word 36))) s)
      ==> nonoverlapping
            (s2n_fp_blk (read (memory :> bytes64 st) s)
               (val(read (memory :> bytes32 (word_add st (word 8))) s)))
            (hd,hs)) /\
     s2n_int_stuffer st live h s
     ==> s2n_int_stuffer st live h1 s /\
         (bit 0 (read (memory :> bytes8 (word_add st (word 36))) s)
          ==> ~(read (memory :> bytes64 st) s = hd))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`read (memory :> bytes64 (st:int64)) (s:armstate)`;
                `val(read (memory :> bytes32 (word_add st (word 8))) s)`;
                `bit 0 (read (memory :> bytes8 (word_add st (word 36))) s)`;
                `live (h:H):(int64#num)list`; `live (h1:H):(int64#num)list`;
                `hd:int64`; `hs:num`] S2N_IMT_STF_ABS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let imt_ps_stf_inst (off:int) =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_WORD_ADD_NEST]
     (SPECL [mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
                     mk_comb(`word:num->int64`,mk_small_numeral off));
             `live:H->(int64#num)list`; `h:H`; `h1:H`; `s:armstate`;
             `hd:int64`; `hs:num`] S2N_IMT_STF_SHRINK));;

let S2N_IMT_NOHIO_SHRINK = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) (s:armstate)
    (hd:int64) hs.
     live h1 = FILTER (\(q:int64,n:num). ~(q = hd)) (live h) /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) (live h) /\ ~(hs = 0) /\
     ~(hd = word 0) /\
     s2n_ikh_apart conn [(hd,hs)] [1632;1672;1712;1752;1816] s /\
     s2n_hsl_int_bufs_nohio conn live h s
     ==> s2n_hsl_int_bufs_nohio conn live h1 s /\
         ALL (\off. bit 0 (read (memory :> bytes8
                     (word_add conn (word (off + 36)))) s)
                    ==> ~(read (memory :> bytes64
                            (word_add conn (word off))) s = hd))
             [1632;1672;1712;1752;1816]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hsl_int_bufs_nohio; s2n_ikh_apart; ALL; MEM; LET_DEF;
              LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[IMP_CLAUSES; NOT_CLAUSES; OR_CLAUSES; AND_CLAUSES] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MAP_EVERY (fun off ->
    MP_TAC(imt_ps_stf_inst off) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];
      STRIP_TAC])
    [1632;1672;1712;1752;1816] THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMT_BLOB_ABS = prove
 (`!(l:(int64#num)list) (l1:(int64#num)list) (hd:int64) (d:int64) alc
    (fl:bool) (A:bool) (B:bool).
     (!b:int64#num. MEM b l1 <=> MEM b l /\ ~(FST b = hd)) /\
     (fl ==> ~(d = hd)) /\
     (fl ==> A /\ (d = word 0 ==> B) /\ (~(d = word 0) ==> MEM (d,alc) l))
     ==> (fl ==> A /\ (d = word 0 ==> B) /\
                 (~(d = word 0) ==> MEM (d,alc) l1))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `fl:bool` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[FST] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMT_MEM_SHRINK_ALL = prove
 (`!(l:(int64#num)list) (l1:(int64#num)list) (hd:int64).
     l1 = FILTER (\(q:int64,n:num). ~(q = hd)) l
     ==> (!b:int64#num. MEM b l1 <=> MEM b l /\ ~(FST b = hd))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC S2N_IMT_MEM_SHRINK THEN ASM_REWRITE_TAC[]);;

let imt_ps_bits_tac : tactic =
  W(fun (asl,_) ->
    let bits = filter (fun th -> ikh_head_is "bit" (concl th)) (map snd asl) in
    RULE_ASSUM_TAC(fun th ->
      if is_imp(concl th) && not (can (find_term is_forall) (concl th))
      then REWRITE_RULE bits th else th));;

let S2N_IMT_BLOBS_SHRINK = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) (s:armstate)
    (hd:int64).
     (!b:int64#num. MEM b (live h1) <=> MEM b (live h) /\ ~(FST b = hd)) /\
     ALL (\off. bit 0 (read (memory :> bytes8
                 (word_add conn (word (off + 36)))) s)
                ==> ~(read (memory :> bytes64
                        (word_add conn (word off))) s = hd))
         [1632;1672;1712;1752;1816] /\
     s2n_int_blobs conn live h s
     ==> s2n_int_blobs conn live h1 s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_blobs; ALL; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN
  REWRITE_TAC[S2N_WORD_ADD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  imt_ps_bits_tac THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN
  REPEAT STRIP_TAC THEN imt_ps_bits_tac THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN
  TRY(ASM_MESON_TAC[]));;

let S2N_IMT_CH_SHRINK = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) (s:armstate)
    (ms:(byte list)list) (hd:int64) hs.
     live h1 = FILTER (\(q:int64,n:num). ~(q = hd)) (live h) /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) (live h) /\ ~(hs = 0) /\
     ~(hd = word 0) /\
     s2n_ikh_apart conn [(hd,hs)] [1632;1672;1712;1752;1816] s /\
     s2n_int_ch conn live h ms s
     ==> s2n_int_ch conn live h1 ms s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_ch; s2n_ikh_apart; ALL; MEM; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN
  REWRITE_TAC[S2N_WORD_ADD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[IMP_CLAUSES; NOT_CLAUSES; OR_CLAUSES; AND_CLAUSES] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `!b:int64#num. MEM b (live (h1:H)) <=>
                              MEM b (live (h:H)) /\ ~(FST b = hd)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMT_MEM_SHRINK_ALL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> if is_imp(concl th) &&
        ikh_has_const "FILTER" (lhand(concl th)) &&
        not (is_neg(lhand(concl th)))
      then ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_imp c && is_neg(lhand c) && ikh_has_const "FILTER" (lhand c) &&
       ikh_has_const "LAST" (rand c)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th (ASSUME (lhand c))))
    else NO_TAC) THEN
  MP_TAC(SPECL [`read (memory :> bytes64 (word_add conn (word 2752)))
    (s:armstate)`;
                `val(read (memory :> bytes32 (word_add conn (word 2760)))
                  (s:armstate))`;
                `live (h:H):(int64#num)list`; `live (h1:H):(int64#num)list`;
                `hd:int64`; `hs:num`] S2N_IMT_STF_ABS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[FST]);;

let imt_ps_asm_tac : tactic =
  W(fun (asl,_) ->
    let facts = filter (fun th -> not (is_imp (concl th)) &&
                                  not (is_forall (concl th)) &&
                                  not (is_conj (concl th)) &&
                                  not (is_disj (concl th)))
                       (map snd asl) in
    RULE_ASSUM_TAC(fun th ->
      if is_imp(concl th) && not (can (find_term is_forall) (concl th))
      then REWRITE_RULE facts th else th));;

let S2N_IMT_OUT_SHRINK = prove
 (`!pc (conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) g (s:armstate)
    (hd:int64).
     (!b:int64#num. MEM b (live h1) <=> MEM b (live h) /\ ~(FST b = hd)) /\
     (bit 0 (read (memory :> bytes8 (word_add conn (word 1788))) s)
      ==> ~(read (memory :> bytes64 (word_add conn (word 1752))) s = hd)) /\
     s2n_int_out pc conn live h g s
     ==> s2n_int_out pc conn live h1 g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_out; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN
  REWRITE_TAC[S2N_WORD_ADD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `bit 0 (read (memory :> bytes8 (word_add conn (word 1788)))
    (s:armstate))`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONV_TAC(REWRITE_CONV[BIT_WORD; DIMINDEX_8] THENC NUM_REDUCE_CONV);
    ALL_TAC] THEN
  imt_ps_bits_tac THEN
  ASM_REWRITE_TAC[FST] THEN
  REPEAT STRIP_TAC THEN imt_ps_asm_tac THEN ASM_REWRITE_TAC[FST]);;

let S2N_IMT_MEM_SIZE = prove
 (`!(l:(int64#num)list) (l1:(int64#num)list) (q:int64) m (hd:int64) hs.
     (!b:int64#num. MEM b l1 <=> MEM b l /\ ~(FST b = hd)) /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) l /\
     MEM (q,m) l /\ ~(m = hs)
     ==> MEM (q,m) l1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ALL (\(q:int64,m:num). q = hd ==> m = hs) (l:(int64#num)list)`
    THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`hd:int64`; `m:num`]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMT_CFG_SHRINK = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) (s:armstate)
    (hd:int64) hs.
     (!b:int64#num. MEM b (live h1) <=> MEM b (live h) /\ ~(FST b = hd)) /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) (live h) /\
     ~(hs = s2n_config_size) /\ ~(hs = s2n_cert_chain_and_key_size) /\
     ~(hs = 48) /\
     (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
      MEM (config,s2n_config_size) (live h) /\
      ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size) (live h) /\
               MEM (read (memory :> bytes64
                     (word_add (SND p)
                       (word s2n_cert_chain_and_key__private_key))) s,48)
                   (live h))
          (s2n_default_certs config s))
     ==> (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
      MEM (config,s2n_config_size) (live h1) /\
      ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size) (live h1) /\
               MEM (read (memory :> bytes64
                     (word_add (SND p)
                       (word s2n_cert_chain_and_key__private_key))) s,48)
                   (live h1))
          (s2n_default_certs config s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMT_MEM_SIZE THEN
    MAP_EVERY EXISTS_TAC [`live (h:H):(int64#num)list`; `hd:int64`;
                          `hs:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th -> if ikh_head_is "ALL" (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "s2n_default_certs"
                                 with Failure _ -> false)) (concl th)
      then MP_TAC th else NO_TAC) THEN
    MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `p:num#int64` THEN BETA_TAC THEN
    STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC S2N_IMT_MEM_SIZE THEN
    MAP_EVERY EXISTS_TAC [`live (h:H):(int64#num)list`; `hd:int64`;
                          `hs:num`] THEN ASM_REWRITE_TAC[]]);;

let S2N_IMT_FILTER_ID = prove
 (`!l:(int64#num)list. FILTER (\b. ~(MEM b ([]:(int64#num)list))) l = l`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[FILTER; MEM; NOT_CLAUSES; COND_CLAUSES]);;

let S2N_IMT_FILTER_CONG = prove
 (`!(P:A->bool) (Q:A->bool) (l:A list).
     ALL (\x. P x <=> Q x) l ==> FILTER P l = FILTER Q l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[FILTER; ALL] THEN BETA_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun ih -> ASSUME_TAC(MP ih (ASSUME
    `ALL (\x:A. (P:A->bool) x <=> (Q:A->bool) x) (t:A list)`))) THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMT_FILTER_EQ = prove
 (`!(l:(int64#num)list) (l1:(int64#num)list) (hd:int64) hs.
     l1 = FILTER (\(q:int64,n:num). ~(q = hd)) l /\
     ALL (\(q:int64,m:num). q = hd ==> m = hs) l
     ==> FILTER (\b. ~(MEM b [(hd,hs)])) l =
         FILTER (\b. ~(MEM b ([]:(int64#num)list))) l1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_IMT_FILTER_ID] THEN
  MATCH_MP_TAC S2N_IMT_FILTER_CONG THEN
  UNDISCH_TAC `ALL (\(q:int64,m:num). q = hd ==> m = hs) (l:(int64#num)list)`
    THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN
  REWRITE_TAC[MEM; PAIR_EQ; NOT_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  CONV_TAC TAUT);;

let S2N_IMT_OWNED_MEM = prove
 (`!(conn:int64) (s:armstate) (hdp:int64) hsn.
     ~(hdp = word 0) ==> MEM (hdp,hsn) (s2n_imt_owned conn s hdp hsn)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_IMT_OWNED_SPLIT; MEM_APPEND; MEM; s2n_fp_blk] THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMT_NIL_NE_CONS = prove
 (`!(h:A) (t:A list). ~([] = CONS h t)`,
  REWRITE_TAC[GSYM NOT_CONS_NIL] THEN MESON_TAC[]);;

let S2N_IMT_FILTER_NULL = prove
 (`!(l:(int64#num)list) (blk:int64#num) (d:int64).
     MEM blk l /\ ALL (\(p:int64,n:num). ~(p = word 0)) l /\ d = word 0
     ==> MEM blk (FILTER (\(q:int64,n:num). ~(q = d)) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM_FILTER] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ALL (\(p:int64,n:num). ~(p = word 0)) (l:(int64#num)list)` THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `blk:int64#num`) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`blk:int64#num`,`blk:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[]);;

let S2N_IMT_HIO_FREED = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_hio conn live h ms s /\
     ~(read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__io__blob__size))) s = word 0)
     ==> bit 0 (read (memory :> bytes8 (word_add conn
           (word s2n_connection__handshake__io__alloced))) s) /\
         bit 1 (read (memory :> bytes8 (word_add conn
           (word s2n_connection__handshake__io__alloced))) s) /\
         ~(read (memory :> bytes64 (word_add conn
           (word s2n_connection__handshake__io__blob__data))) s = word 0) /\
         MEM (read (memory :> bytes64 (word_add conn
                (word s2n_connection__handshake__io__blob__data))) s,
              val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__io__blob__size))) s))
             (live h) /\
         17413 <= val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__io__blob__size))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `~(read (memory :> bytes32 (word_add conn (word 1880)))
      (s:armstate) = word 0)` THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC]);;

let S2N_IMT_HIO_NOTFREED = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_hio conn live h ms s /\
     read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__io__blob__size))) s = word 0
     ==> bit 0 (read (memory :> bytes8 (word_add conn
           (word s2n_connection__handshake__io__alloced))) s) /\
         bit 1 (read (memory :> bytes8 (word_add conn
           (word s2n_connection__handshake__io__alloced))) s) /\
         read (memory :> bytes64 (word_add conn
           (word s2n_connection__handshake__io__blob__data))) s = word 0 /\
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__handshake__io__blob__allocated))) s =
         word 0 /\
         tls_nfin ms = 2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `17413 <= val (read (memory :> bytes32 (word_add conn (word
      1880))) (s:armstate))` THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_IMT_FRAME_LIST4 = prove
 (`!(R1:armstate->armstate->bool) R2 a1 a2 a3 a4 L.
        R1 ,, R2 ,, MAYCHANGE [memory :> bytes a1; memory :> bytes a2;
                               memory :> bytes a3; memory :> bytes a4] ,,
        MAYCHANGE (MAP (\r. memory :> bytes r) L) =
        (R1 ,, R2) ,,
        MAYCHANGE (MAP (\r. memory :> bytes r)
                       (CONS a1 (CONS a2 (CONS a3 (CONS a4 L)))))`,
  REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC]);;

let S2N_IMT_EX_NOV = prove
 (`!(rs:(int64#num)list) (x:int64#num) (b:int64#num).
     EX (contained b) rs /\ ALL (nonoverlapping x) rs ==> nonoverlapping x b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC S2N_IMT_NOV_SYM THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING
     THEN
    EXISTS_TAC `h:int64#num` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ----------------------------------------------------------------------- *)
(* The callee theorem at the variables of the lift, its ghosts and the     *)
(* facts of the entry state.                                               *)
(* ----------------------------------------------------------------------- *)

let s2n_imt_ps_thm =
  SPECL [`conn:int64`; `cfgp:int64`; `tk:byte`; `cpar:int64`; `cs:int64`;
         `ra:int64`; `lim:int64`; `l:byte list`; `data:int64`; `size:int32`;
         `allocated:int32`; `bg:byte`; `fl:byte`; `irc:int32`; `h:H`;
         `cont:int64#num->num`; `pc:num`; `returnaddress:int64`;
         `stackpointer:int64`; `sk:num`; `regions:(int64#num)list`;
         `align:num`; `heap_repr:H->armstate->bool`;
         `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
         `free:H->int64->H`; `imp "malloc":int64`; `imp "free":int64`;
         `imp "__tls_get_addr":int64`; `imp "memset":int64`;
         `imp "memmove":int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
        S2N_POST_HANDSHAKE_SEND_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_IMT_PSEND_INTRO_TAC =
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
  THEN S2N_IMW_ENV_TAC THEN
  GHOST_INTRO_TAC `cfgp:int64`
    `read (memory :> bytes64 (word_add conn (word s2n_connection__config)))`
  THEN
  GHOST_INTRO_TAC `tk:byte`
    `read (memory :> bytes8 (word_add cfgp (word s2n_config__use_tickets)))`
  THEN
  GHOST_INTRO_TAC `cpar:int64`
    `read (memory :> bytes64 (word_add conn (word s2n_connection__secure)))`
  THEN
  GHOST_INTRO_TAC `cs:int64` `read (memory :> bytes64 cpar)` THEN
  GHOST_INTRO_TAC `ra:int64`
    `read (memory :> bytes64 (word_add cs (word
      s2n_cipher_suite__record_alg)))`
  THEN
  GHOST_INTRO_TAC `lim:int64`
    `read (memory :> bytes64 (word_add ra
       (word s2n_record_algorithm__encryption_limit)))` THEN
  GHOST_INTRO_TAC `l:byte list`
    `read (memory :> bytelist (word_add cpar
       (word s2n_crypto_parameters__server_sequence_number),8))` THEN
  GHOST_INTRO_TAC `data:int64`
    `read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data)))` THEN
  GHOST_INTRO_TAC `size:int32`
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size)))` THEN
  GHOST_INTRO_TAC `allocated:int32`
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated)))` THEN
  GHOST_INTRO_TAC `bg:byte`
    `read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable)))` THEN
  GHOST_INTRO_TAC `fl:byte`
    `read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__alloced)))` THEN
  GHOST_INTRO_TAC `irc:int32`
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__read_cursor)))` THEN
  MATCH_MP_TAC (ISPEC `\s:armstate. \blk:int64#num.
                         read (memory :> bytes blk) s`
                       S2N_IMT_ENSURES_GHOST) THEN
  X_GEN_TAC `cont:int64#num->num` THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BETA_CONV));;

let imt_ghost_names =
  ["cfgp";"tk";"cpar";"cs";"ra";"lim";"l";"data";"size";"allocated";"bg";
   "fl";"irc"];;
let imt_ghost_eqs (asl:(string*thm)list) =
  filter (fun th ->
    try (let c = concl th in
         is_eq c && is_var(rand c) &&
         mem (fst(dest_var(rand c))) imt_ghost_names)
    with Failure _ -> false) (map snd asl);;
let imt_ghost_eqs2 asl =
  let l = imt_ghost_eqs asl in l @ map (REWRITE_RULE[WORD_ADD_0]) l;;
let imt_gh_close (p:thm->bool) : tactic =
  FIRST_ASSUM(fun th -> if p th then MP_TAC th else NO_TAC) THEN
  W(fun (asl,_) -> REWRITE_TAC (WORD_ADD_0 :: imt_ghost_eqs2 asl) THEN
    NO_TAC);;
let imt_is_cont k th =
  try (let c = concl th in
       ikh_head_is "contained" c &&
       snd(dest_pair(rand(rator c))) = mk_small_numeral k)
  with Failure _ -> false;;

let imt_ps_nov_asm =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN FIRST_ASSUM ACCEPT_TAC)];;
let imt_ps_stk_sub =
  MATCH_MP_TAC S2N_IMT_SUB_NOV THEN
  EXISTS_TAC `(word_sub (stackpointer:int64) (word(sk + n)),sk + n)` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; imt_ps_nov_asm];;
let imt_ps_zero_sub =
  MATCH_MP_TAC S2N_IMT_SUB_NOV THEN
  EXISTS_TAC `(word 0:int64,4096)` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; imt_ps_nov_asm];;
let imt_ps_cfg_sub =
  MATCH_MP_TAC S2N_IMT_SUB_NOV THEN
  EXISTS_TAC `(cfgp:int64,552)` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST [imt_ps_nov_asm;
           (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN imt_ps_stk_sub)]];;
let imt_ps_stk_zero =
  MATCH_MP_TAC S2N_IMT_SUB_NOV THEN
  EXISTS_TAC `(word_sub (stackpointer:int64) (word(sk + n)),sk + n)` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_IMT_NOV_SYM THEN imt_ps_zero_sub];;
let imt_ps_atom =
  FIRST [imt_ps_nov_asm;
         imt_ps_stk_sub; (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN imt_ps_stk_sub);
         imt_ps_zero_sub; (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN imt_ps_zero_sub);
         imt_ps_stk_zero; (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN imt_ps_stk_zero);
         imt_ps_cfg_sub; (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN imt_ps_cfg_sub)];;
let imt_ps_regions_atom =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (MATCH_MP_TAC ALLOC_IB_ALL_SUBRANGE THEN
          MAP_EVERY EXISTS_TAC [`word 0:int64`; `4096`] THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]);
         (MATCH_MP_TAC ALLOC_IB_ALL_SUBRANGE THEN
          MAP_EVERY EXISTS_TAC [`word_sub (stackpointer:int64)
                                   (word(sk + n))`; `sk + n`] THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC])];;
let imt_ps_cont_tac =
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `blk:int64#num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `cont:int64#num->num`)) THEN
  BETA_TAC THEN REFL_TAC;;
let imt_ps_close : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (FIRST_ASSUM(fun th -> if concl th = `irc:int32 = word 0`
                        then SUBST1_TAC th else NO_TAC) THEN
          FIRST_ASSUM ACCEPT_TAC);
         (REWRITE_TAC[ALLPAIRS; ALL] THEN REPEAT CONJ_TAC THEN
          imt_ps_regions_atom THEN NO_TAC);
         (REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN imt_ps_atom THEN NO_TAC);
         imt_ps_atom; imt_ps_cont_tac];;

(* the facts of the entry state that the callee needs: the invariant      *)
(* unfolded (the done parts, the GOT slots, the parts of the kept part), the *)
(* end of the handshake, the configuration, the suite, the sequence number,  *)
(* the cursors and the blob of handshake.io                                  *)
let imt_ps_facts_tac =
  (FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_imt_done" th
    then STRIP_ASSUME_TAC(REWRITE_RULE[S2N_IMT_DONE_SPLIT] th)
    else NO_TAC) THEN
  S2N_IMT_GOT_TAC THEN
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_imt_kc" th && rand(concl th) = `s:armstate`
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[s2n_imt_kc; s2n_drv_mem] th))
    else NO_TAC)) THEN
  (ASSUME_TAC(MATCH_MP TLS_IN_DONE_NFIN (ASSUME
   `tls_in_done (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg g`)))
     THEN
  (ASSUME_TAC(MATCH_MP S2N_IMT_IN_DONE_SENT_SH (ASSUME
   `tls_in_done (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg g`)))
     THEN
  (SUBGOAL_THEN `~(cpar:int64 = word 0)` ASSUME_TAC THENL
  [FIRST_ASSUM(fun th ->
     if hsl_is_app "s2n_rel_keys" th
     then MP_TAC(CONJUNCT1(REWRITE_RULE[s2n_rel_keys; LET_DEF; LET_END_DEF]
       th))
     else NO_TAC) THEN
   CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[];
   ALL_TAC]) THEN
  (FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_heap" th
    then MAP_EVERY ASSUME_TAC
      (CONJUNCTS(REWRITE_RULE[s2n_srv_heap; LET_DEF; LET_END_DEF] th))
    else NO_TAC)) THEN
  (SUBGOAL_THEN `MEM (cpar:int64,s2n_crypto_parameters_size)
                  ((live:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
  [FIRST_X_ASSUM(fun th ->
     if is_imp(concl th) && lhand(concl th) =
        `~(read (memory :> bytes64 (word_add conn (word 176))) (s:armstate) =
           word 0)`
     then MP_TAC th else NO_TAC) THEN
   ASM_REWRITE_TAC[];
   ALL_TAC]) THEN
  (FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_cfg_ok" th
    then MAP_EVERY ASSUME_TAC
      (CONJUNCTS(REWRITE_RULE[s2n_cfg_ok; LET_DEF; LET_END_DEF] th))
    else NO_TAC)) THEN
  (SUBGOAL_THEN `~bit 0 (tk:byte)` ASSUME_TAC THENL
  [imt_gh_close (fun th -> aconv (concl th) `~bit 0 (read (memory :> bytes8
          (word_add (read (memory :> bytes64 (word_add conn (word 8)))
                      (s:armstate)) (word 0))) s)`);
   ALL_TAC]) THEN
  (FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_int_suite" th
    then MAP_EVERY ASSUME_TAC
      (CONJUNCTS(REWRITE_RULE[s2n_int_suite; LET_DEF; LET_END_DEF] th))
    else NO_TAC)) THEN
  (SUBGOAL_THEN `contained (cs:int64,104)
                          (word(pc + 1016080),205832)` ASSUME_TAC THENL
  [imt_gh_close (imt_is_cont 104); ALL_TAC]) THEN
  (SUBGOAL_THEN `contained (ra:int64,24)
                          (word(pc + 1016080),205832)` ASSUME_TAC THENL
  [imt_gh_close (imt_is_cont 24); ALL_TAC]) THEN
  (SUBGOAL_THEN `~(lim:int64 = word 0)` ASSUME_TAC THENL
  [imt_gh_close (fun th ->
     let c = concl th in
     is_neg c && is_eq(rand c) &&
     rand(rand c) = `word 0:int64` &&
     can (find_term (fun t -> t = `48`)) c &&
     can (find_term (fun t -> t = `16`)) c);
   ALL_TAC]) THEN
  (FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_fields_in" th
    then MAP_EVERY ASSUME_TAC
      (CONJUNCTS(REWRITE_RULE[s2n_srv_fields_in; LET_DEF; LET_END_DEF] th))
    else NO_TAC)) THEN
  (SUBGOAL_THEN `read (memory :> bytes8
                 (word_add conn (word 163))) (s:armstate) = word 34`
  ASSUME_TAC THENL
  [FIRST_X_ASSUM(fun th ->
     if is_imp(concl th) &&
        lhand(concl th) = `tls_sent_sh (tls_ev_msgs (tls_g_tr g))`
     then MP_TAC th else NO_TAC) THEN
   ASM_REWRITE_TAC[];
   ALL_TAC]) THEN
  (SUBGOAL_THEN `tls_num (l:byte list) < val (lim:int64)`
  ASSUME_TAC THENL
  [SUBGOAL_THEN `l:byte list = tls_zeros 8` SUBST1_TAC THENL
    [FIRST_X_ASSUM(fun th ->
       if is_eq(concl th) && rand(concl th) = `l:byte list`
       then SUBST1_TAC(SYM th) else NO_TAC) THEN
     MATCH_MP_TAC S2N_IMT_ZERO_BYTES THEN
     MATCH_MP_TAC S2N_IMT_ZERO64 THEN
     FIRST_ASSUM(fun th ->
       if hsl_is_app "s2n_rel_keys" th
       then MP_TAC(REWRITE_RULE[s2n_rel_keys; LET_DEF; LET_END_DEF] th)
       else NO_TAC) THEN
     CONV_TAC(DEPTH_CONV BETA_CONV) THEN
     ASM_REWRITE_TAC[] THEN
     REPEAT STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC] THEN
   REWRITE_TAC[S2N_IMT_TLS_NUM_ZEROS] THEN
   UNDISCH_TAC `~(lim:int64 = word 0)` THEN
   REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC;
   ALL_TAC]) THEN
  (FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_io_state" th
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE
      [ASSUME `tls_g_fl g = []`; ASSUME `tls_g_hb g = []`;
       s2n_srv_io_state; s2n_srv_hs_in; LET_DEF; LET_END_DEF]
      th))
    else NO_TAC)) THEN
  (SUBGOAL_THEN `val (read (memory :> bytes32
        (word_add conn (word 1900))) (s:armstate)) -
     val (read (memory :> bytes32 (word_add conn (word 1896))) s) = 0`
  ASSUME_TAC THENL
  [FIRST_ASSUM(fun th ->
     if is_eq(concl th) && rand(concl th) = `[]:byte list` &&
        can (find_term (fun t -> t = `bytelist`)) (concl th) ||
        (is_eq(concl th) && rand(concl th) = `[]:byte list` &&
         has_const_named "bytelist" (concl th))
     then MP_TAC(AP_TERM `LENGTH:byte list->num` th) else NO_TAC) THEN
   REWRITE_TAC[S2N_IMT_BYTELIST_LEN; LENGTH];
   ALL_TAC]) THEN
  (SUBGOAL_THEN `irc:int32 = word 0` ASSUME_TAC THENL
  [FIRST_ASSUM(fun th -> if concl th =
     `val (read (memory :> bytes32 (word_add conn (word 1896))) (s:armstate)) =
       0`
     then MP_TAC th else NO_TAC) THEN
   ASM_REWRITE_TAC[VAL_EQ_0];
   ALL_TAC]) THEN
  (SUBGOAL_THEN `read (memory :> bytes32
        (word_add conn (word 1900))) (s:armstate) = word 0` ASSUME_TAC THENL
  [REWRITE_TAC[GSYM VAL_EQ_0] THEN
   MAP_EVERY (fun t -> FIRST_ASSUM(fun th -> if concl th = t then MP_TAC th
     else NO_TAC))
    [`val (read (memory :> bytes32 (word_add conn (word 1900))) (s:armstate)) -
      val (read (memory :> bytes32 (word_add conn (word 1896))) s) = 0`;
     `val (read (memory :> bytes32 (word_add conn (word 1896))) (s:armstate)) =
       0`] THEN
   ARITH_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN `read (memory :> bytes32
        (word_add conn (word 1904))) (s:armstate) = word 0` ASSUME_TAC THENL
  [REWRITE_TAC[GSYM VAL_EQ_0] THEN
   FIRST_ASSUM(fun th -> if concl th =
     `val (read (memory :> bytes32 (word_add conn (word 1900))) (s:armstate)) =
      val (read (memory :> bytes32 (word_add conn (word 1904))) s)`
     then MP_TAC th else NO_TAC) THEN
   FIRST_ASSUM(fun th -> if concl th =
     `read (memory :> bytes32 (word_add conn (word 1900))) (s:armstate) =
      word 0` then MP_TAC th else NO_TAC) THEN
   DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VAL_WORD_0] THEN
   DISCH_THEN(ACCEPT_TAC o SYM);
   ALL_TAC]) THEN
  (SUBGOAL_THEN `bit 1 (fl:byte)
      ==> (data:int64 = word 0 ==> size:int32 = word 0 /\
                                   allocated:int32 = word 0) /\
          (~(data = word 0)
           ==> ~(data = conn) /\ bit 0 (bg:byte) /\
               MEM (data,val allocated) ((live:H->(int64#num)list) (h:H)) /\
               ~(allocated = word 0) /\ val size <= val allocated)`
  ASSUME_TAC THENL
  [DISCH_TAC THEN
   FIRST_ASSUM(fun th ->
     if hsl_is_app "s2n_int_hio" th
     then MP_TAC(REWRITE_RULE[s2n_int_hio; LET_DEF; LET_END_DEF] th)
     else NO_TAC) THEN
   W(fun (asl,_) -> REWRITE_TAC (imt_ghost_eqs2 asl)) THEN
   CONV_TAC(DEPTH_CONV BETA_CONV) THEN
   STRIP_TAC THENL
    [ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[GSYM VAL_EQ_0] THEN
     MAP_EVERY (fun t -> FIRST_ASSUM(fun th ->
        if concl th = t then MP_TAC th else NO_TAC))
      [`17413 <= val (size:int32)`; `val (size:int32) <= val
        (allocated:int32)`]
     THEN ARITH_TAC;
     REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[VAL_WORD_0]];
   ALL_TAC]) THEN
  (FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_int_heap" th
    then MAP_EVERY ASSUME_TAC
      (CONJUNCTS(REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF] th))
    else NO_TAC)) THEN
  (SUBGOAL_THEN `MEM (cfgp:int64,552)
                 ((live:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
  [imt_gh_close (fun th -> concl th =
     `MEM (read (memory :> bytes64 (word_add conn (word 8))) (s:armstate),552)
          ((live:H->(int64#num)list) (h:H))`);
   ALL_TAC]) THEN
  (SUBGOAL_THEN `EX (contained (cfgp:int64,552)) regions`
  ASSUME_TAC THENL
  [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`;
                 `h:H`; `s:armstate`; `cfgp:int64`; `552`]
                S2N_IMW_LIVE_REGION) THEN ASM_REWRITE_TAC[];
   ALL_TAC]) THEN
  (SUBGOAL_THEN `nonoverlapping (conn:int64,4280) (cfgp:int64,552)`
  ASSUME_TAC THENL
  [FIRST_ASSUM(fun th ->
     if concl th = `ALL (\r. SND r = 0 \/ nonoverlapping r
         (read (memory :> bytes64 (word_add conn (word 8))) (s:armstate),552))
         (s2n_owned conn s)`
     then MP_TAC(REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL] th)
     else NO_TAC) THEN
   CONV_TAC(DEPTH_CONV BETA_CONV) THEN
   ASM_REWRITE_TAC[SND] THEN CONV_TAC NUM_REDUCE_CONV THEN
   REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
   ALL_TAC]) THEN
  (SUBGOAL_THEN `contained (word_sub (stackpointer:int64)
                   (word((sk + 208) + 32)),(sk + 208) + 32)
                  (word_sub stackpointer (word(sk + n)),sk + n)` ASSUME_TAC
                    THENL
  [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
    [UNDISCH_TAC `240 <= n` THEN ARITH_TAC;
     MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
     REWRITE_TAC[DIMINDEX_64] THEN
     UNDISCH_TAC `sk + n <= val(stackpointer:int64)` THEN
     CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
   ALL_TAC]) THEN
  (SUBGOAL_THEN `contained (word 0:int64,1) (word 0:int64,4096)`
  ASSUME_TAC THENL
  [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
   ALL_TAC]) THEN
  (SUBGOAL_THEN `contained (cfgp:int64,4) (cfgp,552)` ASSUME_TAC THENL
  [MP_TAC(SPECL [`cfgp:int64`; `0`; `4`; `552`] S2N_HSL_CONTAINED_OFF) THEN
   REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
   CONV_TAC NUM_REDUCE_CONV;
   ALL_TAC]) THEN
  (SUBGOAL_THEN `ALL (nonoverlapping (cfgp:int64,552))
     [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832; ea,el;
      tlsb,36; word_sub stackpointer (word(sk + n)),sk + n]` MP_TAC THENL
  [MATCH_MP_TAC ALLOC_IB_INSIDE_APART THEN
   MAP_EVERY EXISTS_TAC [`cfgp:int64`; `552`; `regions:(int64#num)list`] THEN
   ASM_REWRITE_TAC[CONTAINED_REFL; ALLPAIRS; ALL];
   REWRITE_TAC[ALL] THEN STRIP_TAC]);;

(* ----------------------------------------------------------------------- *)
(* The blindness of the invariant to the call, when the blob is released   *)
(* (its size is not 0): the parts of the invariant at the new heap and     *)
(* state.                                                                  *)
(* ----------------------------------------------------------------------- *)

let imt_done_txt = `s2n_imt_done pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
    cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g`;;

let S2N_IMT_PS_BLIND_F_STMT =
  let (vs,hs) = imt_vs_hyps in
  let hs3 = [el 0 hs; el 1 hs; el 2 hs] in
  let fit = s2n_imr_fit (vs @ [`h1:H`]) in
  let dn = fit (mk_comb(imt_done_txt,`s:armstate`)) in
  let dn1 = subst [`h1:H`,`h:H`] (fit (mk_comb(imt_done_txt,`s':armstate`))) in
  let pre = map fit
   [`~(read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__io__blob__size))) s = word 0)`;
    `tls_in_done P cfg g`; `tls_g_fl g = []`; `tls_g_hb g = []`] in
  let post = map fit
   [`live h1 = FILTER (\(q:int64,n:num). ~(q = read (memory :> bytes64
        (word_add conn (word s2n_connection__handshake__io__blob__data)))
        s)) (live h)`;
    `MEM (conn,s2n_connection_size) (live h1)`;
    `read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s' = word 0`;
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s' = word 0`;
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s' = word 0`;
    `read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s' = word 0`;
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__read_cursor))) s' = word 0`;
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__write_cursor))) s' = word 0`;
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__high_water_mark))) s' = word 0`;
    `read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__alloced))) s' =
     word_and (read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__alloced))) s) (word 251)`;
    `!a:int64. ALL (nonoverlapping (a,1))
          [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
           tlsb:int64,libs2n_tls_size;
           word_add conn (word s2n_connection__handshake__io),40] /\
        (ALL (nonoverlapping (a,1)) regions \/
         EX (contained (a,1)) ((live:H->(int64#num)list) h1))
        ==> read (memory :> bytes8 a) (s':armstate) =
            read (memory :> bytes8 a) (s:armstate)`] in
  list_mk_forall(vs @ [`h1:H`],
    mk_imp(list_mk_conj (hs3 @ [dn] @ pre), mk_forall(`s':armstate`,
      mk_imp(list_mk_conj post, dn1))));;
let () = if frees S2N_IMT_PS_BLIND_F_STMT <> []
         then failwith "S2N_IMT_PS_BLIND_F_STMT: frees";;

let imt_psb_unfold_tac : tactic =
  negw_fl_unfold "s2n_imt_done" [S2N_IMT_DONE_SPLIT] THEN
  negw_fl_unfold "s2n_imt_kc" [s2n_imt_kc] THEN
  negw_fl_unfold "s2n_drv_mem" [s2n_drv_mem];;

let imt_psb_env_tac : tactic =
  blind_mem_tac THEN
  MP_TAC(SPEC_ALL S2N_NEGW_ZONE_APART2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  MP_TAC(SPEC_ALL S2N_IKH_ENV_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC];;

(* the environment facts used below, as theorems *)
let imt_psb_env_conj (pat:thm->bool) : tactic =
  FIRST_ASSUM(fun envth ->
    if negw_has_head "s2n_srv_env_hyp" envth then
      let cs = CONJUNCTS(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
                 s2n_srv_apart_fixed; s2n_srv_apart_stack; ALLPAIRS;
                 ALL_APPEND] envth) in
      ASSUME_TAC(find pat cs)
    else NO_TAC);;

let imt_psb_s2 : tactic =
  X_GEN_TAC `s':armstate` THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `tls_ev_msgs (tls_g_tr g)`; `s:armstate`] S2N_IMT_HIO_FREED)
                  THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  imt_psb_env_conj (fun th -> ikh_head_is "allocator_model" (concl th)) THEN
  imt_psb_env_conj (fun th -> concl th =
    `ALL (nonoverlapping (word 0,4096)) (regions:(int64#num)list)`) THEN
  SUBGOAL_THEN `ALL (nonoverlapping (word 0:int64,1))
    (regions:(int64#num)list)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_ALL_SUBRANGE THEN
    MAP_EVERY EXISTS_TAC [`word 0:int64`; `4096`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                `s:armstate`;
                `read (memory :> bytes64 (word_add conn
                   (word s2n_connection__handshake__io__blob__data)))
                     (s:armstate)`;
                `val(read (memory :> bytes32 (word_add conn
                   (word s2n_connection__handshake__io__blob__size)))
                     (s:armstate))`]
               ALLOC_IB_LIVE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC];;

let imt_psb_s3 : tactic =
  ABBREV_TAC `hd:int64 = read (memory :> bytes64 (word_add conn (word 1872)))
    (s:armstate)` THEN
  ABBREV_TAC `hs:num = val(read (memory :> bytes32 (word_add conn (word 1880)))
    (s:armstate))`;;

let imt_psb_ms_all = `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`;;

(* the entry facts with the blob of handshake.io by name *)
let imt_psb_s25 : tactic =
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_heap" th then
    ASSUME_TAC(REWRITE_RULE[S2N_IMT_HEAP_P; S2N_IMT_OWNED_READ;
                            S2N_IMT_SHAPE_READ] th) else NO_TAC);;

(* the instance of a lemma whose hypotheses are assumptions *)
let imt_psb_use (th:thm) : tactic =
  MP_TAC th THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

let imt_psb_s4 : tactic =
  SUBGOAL_THEN `~(hs = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `17413 <= hs` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!b:int64#num. MEM b (live (h1:H)) <=>
                              MEM b (live (h:H)) /\ ~(FST b = hd)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMT_MEM_SHRINK_ALL THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_ikh_apart conn [(hd,hs)] [1632;1672;1712;1752;1816]
                  (s:armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
                  `live:H->(int64#num)list`; `h:H`;
                  `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`;
                  `s:armstate`; `hd:int64`; `hs:num`] S2N_IMT_APART) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_bufs" th then
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[S2N_HSL_INT_BUFS_SPLIT] th))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_imt_heap_p" th then
    MAP_EVERY ASSUME_TAC
      (filter (fun c -> ikh_head_is "s2n_int_blobs" (concl c))
         (CONJUNCTS(REWRITE_RULE[s2n_imt_heap_p] th)))
    else NO_TAC);;

let imt_psb_sel = `[1632;1672;1712;1752;1816]:num list`;;

let imt_psb_s5 : tactic =
  (* the heap blocks of the connection *)
  imt_psb_use (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
    `h1:H`; `s:armstate`; `hd:int64`; `hs:num`; imt_psb_sel]
    S2N_IMT_SRV_HEAP_SHRINK) THEN
  (* the stuffers *)
  imt_psb_use (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
    `h1:H`; `s:armstate`; `hd:int64`; `hs:num`] S2N_IMT_NOHIO_SHRINK) THEN
  (* the stored ClientHello *)
  imt_psb_use (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
    `h1:H`; `s:armstate`; imt_psb_ms_all; `hd:int64`; `hs:num`]
    S2N_IMT_CH_SHRINK) THEN
  (* the blobs *)
  imt_psb_use (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
    `h1:H`; `s:armstate`; `hd:int64`] S2N_IMT_BLOBS_SHRINK) THEN
  (* the buffer out *)
  SUBGOAL_THEN `bit 0 (read (memory :> bytes8 (word_add conn (word 1788)))
                         (s:armstate))
                ==> ~(read (memory :> bytes64 (word_add conn (word 1752))) s
                      = hd)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if ikh_head_is "ALL" (concl th) &&
        can (find_term (fun t -> t = `1816`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "bit"
                                 with Failure _ -> false)) (concl th)
      then MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                    (REWRITE_RULE[ALL] th)) THEN
           STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC
      else NO_TAC);
    ALL_TAC] THEN
  imt_psb_use (SPECL [`pc:num`; `conn:int64`; `live:H->(int64#num)list`;
    `h:H`; `h1:H`; `g:tls_ghost`; `s:armstate`; `hd:int64`]
    S2N_IMT_OUT_SHRINK);;

let imt_psb_s6 : tactic =
  SUBGOAL_THEN `~(hs = s2n_config_size) /\ ~(hs = s2n_cert_chain_and_key_size)
    /\
                ~(hs = 48)` (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
  THENL
   [UNDISCH_TAC `17413 <= hs` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_imt_heap_p" th then
    MAP_EVERY ASSUME_TAC
      (filter (fun c -> let c = concl c in
                 is_comb c && ikh_has_const "MEM" c &&
                 (match fst(strip_comb c) with Const("LET",_) -> true
                                             | _ -> false))
         (CONJUNCTS(REWRITE_RULE[s2n_imt_heap_p] th)))
    else NO_TAC);;

let imt_psb_s7 : tactic =
  imt_psb_use (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
    `h1:H`; `s:armstate`; `hd:int64`; `hs:num`] S2N_IMT_CFG_SHRINK) THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_imt_heap_p" th &&
       ikh_has_const "s2n_imt_owned" (concl th) then
      let conjs = CONJUNCTS(MATCH_MP
        (fst(EQ_IMP_RULE(SPEC_ALL S2N_IMT_HEAP_P_SPLIT))) th) in
      ASSUME_TAC(REWRITE_RULE[S2N_IMT_OWNED_SPLIT; s2n_fp_blk;
        ASSUME `~(hd:int64 = word 0)`] (el 1 conjs))
    else NO_TAC) THEN
  imt_psb_use (SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
    `live:H->(int64#num)list`; `h:H`; `h1:H`;
    `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `s:armstate`;
    `s2n_imt_owa conn (s:armstate)`; `s2n_imt_owb conn (s:armstate)`;
    `hd:int64`; `hs:num`; `(conn:int64,s2n_connection_size)`]
    S2N_IMT_HEAP_SHRINK);;

let imt_ps_w = `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
                 tlsb:int64,libs2n_tls_size;
                 word_add conn (word s2n_connection__handshake__io),40]`;;
let imt_ps_w2 = `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
                  tlsb:int64,libs2n_tls_size]`;;
let imt_ps_z = vsubst [imt_ps_cp,`CP:(num#num)list`;
                       imt_ps_k,`K:(int64#num)list`];;
let imt_ps_cpb =
  imt_ps_z `ALL (\p. FST p + SND p <= s2n_connection_size) CP`;;
let imt_ps_L = `FILTER (\b. ~(MEM b ([]:(int64#num)list)))
                  ((live:H->(int64#num)list) (h1:H))`;;
let imt_ps_L0 = `FILTER (\b. ~(MEM b [(hd:int64,hs:num)]))
                   ((live:H->(int64#num)list) (h:H))`;;

let imt_psb_env_unfold : tactic =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_env_hyp" th
    then MP_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
           s2n_srv_apart_fixed; ALLPAIRS; ALL_APPEND; ALL] th) THEN
         REWRITE_TAC[ALL] THEN STRIP_TAC
    else NO_TAC);;

let imt_psb_s8 : tactic =
  MP_TAC(SPECL [`live (h:H):(int64#num)list`; `live (h1:H):(int64#num)list`;
                `hd:int64`; `hs:num`] S2N_IMT_FILTER_EQ) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN imt_ps_cpb ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  (* the zone is made of regions apart from the regions of the allocator or *)
  (* in live blocks of the new heap                                         *)
  SUBGOAL_THEN
   (imt_ps_z `ALL (\z:int64#num. ALL (nonoverlapping z) regions \/
        EX (contained z) ((live:H->(int64#num)list) (h1:H)))
      (s2n_ikh_zone (conn:int64) CP K (FILTER (\b. ~(MEM b
         ([]:(int64#num)list))) ((live:H->(int64#num)list) (h1:H))))`)
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; imt_ps_cp; imt_ps_k; imt_ps_L;
       `regions:(int64#num)list`; `(live:H->(int64#num)list) (h1:H)`]
       S2N_IKH_ZONE_RIO) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if aconv (concl th) imt_ps_cpb
                              then ACCEPT_TAC th else NO_TAC);
        FIRST_ASSUM(fun th -> if aconv (concl th)
           `MEM (conn:int64,s2n_connection_size)
              ((live:H->(int64#num)list) (h1:H))` then ACCEPT_TAC th
           else NO_TAC);
        imt_psb_env_unfold THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let imt_psb_s9 : tactic =
  (* the window is apart from the zone: the stack and the thread-local block *)
  (* by the environment, the 40 bytes of the stuffer because they are a hole *)
  (* of the pieces of the connection (the zone with the blob as a hole is    *)
  (* that of the old heap without the blob, the list of the new heap)        *)
  SUBGOAL_THEN
   (imt_ps_z `s2n_ikh_zf (conn:int64) CP K (FILTER (\b. ~(MEM b
       [(hd:int64,hs:num)])) ((live:H->(int64#num)list) (h:H)))
       [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
        tlsb:int64,(libs2n_tls_size:num)]`) ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
       `conn:int64`; imt_ps_cp; imt_ps_k; `live:H->(int64#num)list`;
       `h:H`; `[(hd:int64,hs:num)]`;
       `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
         tlsb:int64,(libs2n_tls_size:num)]`] S2N_IKH_ZF_OLD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if negw_has_head "s2n_zf" th
          then MP_TAC(REWRITE_RULE[s2n_zf; ALL] th) THEN
               REWRITE_TAC[s2n_zf; ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC);
        FIRST_ASSUM(fun th ->
          if is_comb(concl th) && ikh_head_is "ALL" (concl th) &&
             can (find_term (fun t -> t = `blocked:int64`)) (concl th) &&
             ikh_has_const "nonoverlapping" (concl th)
          then MP_TAC(REWRITE_RULE[ALL] th) THEN
               REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC);
        FIRST_ASSUM(fun th -> if aconv (concl th) imt_ps_cpb
                              then ACCEPT_TAC th else NO_TAC);
        REWRITE_TAC[ALL; MEM; s2n_negw_known] THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (imt_ps_z `ALL (nonoverlapping (word_add (conn:int64)
        (word s2n_connection__handshake__io),40))
      (s2n_ikh_zone conn CP K (FILTER (\b. ~(MEM b [(hd:int64,hs:num)]))
         ((live:H->(int64#num)list) (h:H))))`) ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; imt_ps_cp; imt_ps_k;
       `live:H->(int64#num)list`; `h:H`; `[(hd:int64,hs:num)]`; `1872`;
       `40`] S2N_IKH_ZF_FIELD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
        CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(fun th ->
          if aconv (concl th)
            `ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
               (s2n_negw_known pc ka kl io iol)`
          then MP_TAC(REWRITE_RULE[ALL; s2n_negw_known] th) THEN
               REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC)];
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let imt_psb_zfA = imt_ps_z
  `s2n_ikh_zf (conn:int64) CP K (FILTER (\b. ~(MEM b [(hd:int64,hs:num)]))
     ((live:H->(int64#num)list) (h:H)))
     [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
      tlsb:int64,(libs2n_tls_size:num)]`;;
let imt_psb_zfF = imt_ps_z
  `ALL (nonoverlapping (word_add (conn:int64)
        (word s2n_connection__handshake__io),40))
      (s2n_ikh_zone conn CP K (FILTER (\b. ~(MEM b [(hd:int64,hs:num)]))
         ((live:H->(int64#num)list) (h:H))))`;;
let imt_psb_leq =
 `FILTER (\b. ~(MEM b [(hd:int64,hs:num)])) ((live:H->(int64#num)list) (h:H)) =
  FILTER (\b. ~(MEM b ([]:(int64#num)list))) ((live:H->(int64#num)list)
                                                (h1:H))`;;

let imt_psb_s10 : tactic =
  SUBGOAL_THEN
   (imt_ps_z `s2n_ikh_zf (conn:int64) CP K (FILTER (\b. ~(MEM b
       ([]:(int64#num)list))) ((live:H->(int64#num)list) (h1:H)))
       [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
        tlsb:int64,(libs2n_tls_size:num);
        word_add conn (word s2n_connection__handshake__io),40]`) ASSUME_TAC
  THENL
   [MP_TAC(ASSUME imt_psb_zfA) THEN MP_TAC(ASSUME imt_psb_zfF) THEN
    REWRITE_TAC[ASSUME imt_psb_leq; s2n_ikh_zf; ALL] THEN
    STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (imt_ps_z `s2n_ikh_pkg (conn:int64) CP K (FILTER (\b. ~(MEM b
      ([]:(int64#num)list))) ((live:H->(int64#num)list) (h1:H)))
      [1632;1672;1712;1752;1816] (pc:num) (ka:int64) (kl:num) (cfg:tls_cfg)
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (s:armstate)`)
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `cfg:tls_cfg`;
        `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `conn:int64`;
        imt_ps_cp; imt_ps_k; `live:H->(int64#num)list`; `h:H`;
        `[(hd:int64,hs:num)]`; imt_ps_sel; `s:armstate`] S2N_IKH_PKG_OF) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun hp -> if negw_has_head "s2n_int_heap" hp
                    then ACCEPT_TAC hp else NO_TAC);
        REWRITE_TAC[MEM]; REWRITE_TAC[MEM]; REWRITE_TAC[MEM];
        REWRITE_TAC[ALL; S2N_IMT_OWNED_READ] THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC S2N_IMT_OWNED_MEM THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(fun th -> ACCEPT_TAC(REWRITE_RULE[ASSUME imt_psb_leq] th))];
    ALL_TAC];;

let imt_ps_tie_th = match imt_ps_tie with Some th -> th
                    | None -> failwith "imt_ps_tie";;

(* the shape and the blocks at the state s with the blob released *)
let imt_psb_s11 : tactic =
  SUBGOAL_THEN `s2n_imt_owned conn (s:armstate) (word 0) 0 =
                APPEND (s2n_imt_owa conn s)
                       (CONS (word 0:int64,0) (s2n_imt_owb conn s))`
    ASSUME_TAC THENL
   [REWRITE_TAC[S2N_IMT_OWNED_SPLIT; s2n_fp_blk]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_imt_heap_p" th &&
       ikh_has_const "s2n_imt_owned" (concl th)
    then ASSUME_TAC(MATCH_MP S2N_IMT_SHAPE_ZERO
           (CONJUNCT1(MATCH_MP (fst(EQ_IMP_RULE(SPEC_ALL
              S2N_IMT_HEAP_P_SPLIT))) th)))
    else NO_TAC) THEN
  SUBGOAL_THEN `ALL (\hb:int64#num. ~(FST hb = word 0)) ([]:(int64#num)list)`
    ASSUME_TAC THENL [REWRITE_TAC[ALL]; ALL_TAC] THEN
  ASSUME_TAC(SPEC `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`
               S2N_IMT_MS_CH_SID_LEN);;

let imt_psb_vac_tac : tactic =
  REWRITE_TAC[s2n_srv_io_state; s2n_srv_io_ro; s2n_srv_hs_in;
              s2n_srv_io_sending; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[S2N_IMT_NIL_NE_CONS; VAL_WORD_0; SUB_0;
                  S2N_IMT_BYTELIST_NIL] THEN NO_TAC;;

let imt_psb_hio_tac : tactic =
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  FIRST_ASSUM(fun th -> if aconv (concl th) `tls_in_done P cfg g`
    then ASSUME_TAC(MATCH_MP TLS_IN_DONE_NFIN th) else NO_TAC) THEN
  ASM_REWRITE_TAC[VAL_WORD_0; S2N_IMT_FLAGS_BITS] THEN NO_TAC;;

let imt_psb_bufs_tac : tactic =
  REWRITE_TAC[S2N_HSL_INT_BUFS_SPLIT] THEN CONJ_TAC THENL
   [S2N_XFER_TAC (assoc "s2n_hsl_int_bufs_nohio" imt_ps_tbl);
    REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[S2N_WORD_ADD_NEST] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ASM_REWRITE_TAC[VAL_WORD_0; S2N_IMT_FLAGS_BITS; LE_REFL] THEN NO_TAC];;

let imt_psb_heap_tac : tactic =
  REWRITE_TAC[S2N_IMT_HEAP_P; S2N_IMT_OWNED_READ; S2N_IMT_SHAPE_READ] THEN
  REWRITE_TAC[ASSUME `read (memory :> bytes64 (word_add conn (word 1872)))
                       (s':armstate) = word 0`;
              ASSUME `read (memory :> bytes32 (word_add conn (word 1880)))
                       (s':armstate) = word 0`; VAL_WORD_0] THEN
  ONCE_REWRITE_TAC[S2N_IMT_HEAP_P_SPLIT] THEN CONJ_TAC THENL
   [S2N_XFER_TAC imt_ps_shape_xf;
    SUBGOAL_THEN `s2n_imt_owned conn (s':armstate) (word 0) 0 =
                  APPEND (s2n_imt_owa conn (s:armstate))
                         (CONS (word 0:int64,0) (s2n_imt_owb conn s))`
      (fun th -> REWRITE_TAC[th]) THENL
     [S2N_XFER_TAC imt_ps_owned_xf; ALL_TAC] THEN
    S2N_XFER_TAC imt_ps_heap_xf];;

let imt_psb_final : tactic = fun (asl,w) ->
  (if ikh_head_is "s2n_rel_keys" w then S2N_XFER_TAC imt_ps_keys_xf
   else if ikh_head_is "tls_inv_abs" w || ikh_head_is "tls_head_ok" w
   then FIRST_ASSUM ACCEPT_TAC
   else if ikh_head_is "s2n_int_heap" w then imt_psb_heap_tac
   else if ikh_head_is "s2n_int_hio" w then imt_psb_hio_tac
   else if ikh_head_is "s2n_int_bufs" w then imt_psb_bufs_tac
   else if ikh_head_is "s2n_srv_io_state" w || ikh_head_is "s2n_srv_io_ro" w
        || is_imp w then imt_psb_vac_tac
   else if is_eq w && has_const_named "s2n_srv_pending_in" (lhand w)
   then S2N_XFER_TAC (assoc "pending_in_eq" imt_ps_extra)
   else if is_eq w then S2N_XFER_TAC imt_ps_tie_th
   else S2N_IKH_XFER_TAC imt_ps_tbl) (asl,w);;

let S2N_IMT_PS_BLIND_F = prove(S2N_IMT_PS_BLIND_F_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN imt_psb_unfold_tac THEN
  imt_psb_env_tac THEN
  imt_psb_s2 THEN imt_psb_s25 THEN imt_psb_s3 THEN imt_psb_s4 THEN
  imt_psb_s5 THEN imt_psb_s6 THEN imt_psb_s7 THEN imt_psb_s8 THEN
  imt_psb_s9 THEN imt_psb_s10 THEN imt_psb_s11 THEN
  REWRITE_TAC[S2N_IMT_DONE_SPLIT; s2n_imt_kc; s2n_drv_mem] THEN
  REPEAT CONJ_TAC THEN imt_psb_final);;

(* ----------------------------------------------------------------------- *)
(* The same when the blob is empty already (nothing is released, the heap  *)
(* is the same).                                                           *)
(* ----------------------------------------------------------------------- *)

let S2N_IMT_PS_BLIND_N_STMT =
  let (vs,hs) = imt_vs_hyps in
  let hs3 = [el 0 hs; el 1 hs; el 2 hs] in
  let fit = s2n_imr_fit vs in
  let dn = fit (mk_comb(imt_done_txt,`s:armstate`)) in
  let dn1 = fit (mk_comb(imt_done_txt,`s':armstate`)) in
  let pre = map fit
   [`read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__io__blob__size))) s = word 0`;
    `tls_in_done P cfg g`; `tls_g_fl g = []`; `tls_g_hb g = []`] in
  let post = map fit
   [`read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s' =
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s`;
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s' = word 0`;
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s`;
    `read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s`;
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__read_cursor))) s' = word 0`;
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__write_cursor))) s' = word 0`;
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__high_water_mark))) s' = word 0`;
    `read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__alloced))) s' =
     word_and (read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__alloced))) s) (word 251)`;
    `!a:int64. ALL (nonoverlapping (a,1))
          [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
           tlsb:int64,libs2n_tls_size;
           word_add conn (word s2n_connection__handshake__io),40] /\
        (ALL (nonoverlapping (a,1)) regions \/
         EX (contained (a,1)) ((live:H->(int64#num)list) h))
        ==> read (memory :> bytes8 a) (s':armstate) =
            read (memory :> bytes8 a) (s:armstate)`] in
  list_mk_forall(vs,
    mk_imp(list_mk_conj (hs3 @ [dn] @ pre), mk_forall(`s':armstate`,
      mk_imp(list_mk_conj post, dn1))));;
let () = if frees S2N_IMT_PS_BLIND_N_STMT <> []
         then failwith "S2N_IMT_PS_BLIND_N_STMT: frees";;

(* the not-freed case: the blob of handshake.io is empty already *)
let imt_psn_s2 : tactic =
  X_GEN_TAC `s':armstate` THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `tls_ev_msgs (tls_g_tr g)`; `s:armstate`]
               S2N_IMT_HIO_NOTFREED) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add conn (word 1872)))
                  (s':armstate) = word 0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC];;

(* the heap part at the state s with the empty blob *)
let imt_psn_s3 : tactic =
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_heap" th then
    ASSUME_TAC(REWRITE_RULE[S2N_IMT_HEAP_P; S2N_IMT_OWNED_READ;
      S2N_IMT_SHAPE_READ;
      ASSUME `read (memory :> bytes64 (word_add conn (word 1872)))
               (s:armstate) = word 0`;
      ASSUME `read (memory :> bytes32 (word_add conn (word 1880)))
               (s:armstate) = word 0`; VAL_WORD_0] th)
    else NO_TAC) THEN
  SUBGOAL_THEN `s2n_imt_owned conn (s:armstate) (word 0) 0 =
                APPEND (s2n_imt_owa conn s)
                       (CONS (word 0:int64,0) (s2n_imt_owb conn s))`
    ASSUME_TAC THENL
   [REWRITE_TAC[S2N_IMT_OWNED_SPLIT; s2n_fp_blk]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_imt_heap_p" th &&
       ikh_has_const "s2n_imt_owned" (concl th) then
      let conjs = CONJUNCTS(MATCH_MP
        (fst(EQ_IMP_RULE(SPEC_ALL S2N_IMT_HEAP_P_SPLIT))) th) in
      ASSUME_TAC(el 0 conjs) THEN
      ASSUME_TAC(REWRITE_RULE[S2N_IMT_OWNED_SPLIT; s2n_fp_blk] (el 1 conjs))
    else NO_TAC) THEN
  SUBGOAL_THEN `ALL (\hb:int64#num. ~(FST hb = word 0)) ([]:(int64#num)list)`
    ASSUME_TAC THENL [REWRITE_TAC[ALL]; ALL_TAC] THEN
  ASSUME_TAC(SPEC `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`
               S2N_IMT_MS_CH_SID_LEN) THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_bufs" th then
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[S2N_HSL_INT_BUFS_SPLIT] th))
    else NO_TAC);;

let imt_psn_L = `FILTER (\b. ~(MEM b ([]:(int64#num)list)))
                   ((live:H->(int64#num)list) (h:H))`;;

let imt_psn_s4 : tactic =
  SUBGOAL_THEN imt_ps_cpb ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   (imt_ps_z `ALL (\z:int64#num. ALL (nonoverlapping z) regions \/
        EX (contained z) ((live:H->(int64#num)list) (h:H)))
      (s2n_ikh_zone (conn:int64) CP K (FILTER (\b. ~(MEM b
         ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H))))`)
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; imt_ps_cp; imt_ps_k; imt_psn_L;
       `regions:(int64#num)list`; `(live:H->(int64#num)list) (h:H)`]
       S2N_IKH_ZONE_RIO) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if aconv (concl th) imt_ps_cpb
                              then ACCEPT_TAC th else NO_TAC);
        FIRST_ASSUM(fun th -> if aconv (concl th)
           `MEM (conn:int64,s2n_connection_size)
              ((live:H->(int64#num)list) (h:H))` then ACCEPT_TAC th
           else NO_TAC);
        imt_psb_env_unfold THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let imt_psn_s5 : tactic =
  SUBGOAL_THEN
   (imt_ps_z `s2n_ikh_zf (conn:int64) CP K (FILTER (\b. ~(MEM b
       ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H)))
       [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
        tlsb:int64,(libs2n_tls_size:num)]`) ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
       `conn:int64`; imt_ps_cp; imt_ps_k; `live:H->(int64#num)list`;
       `h:H`; `[]:(int64#num)list`;
       `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
         tlsb:int64,(libs2n_tls_size:num)]`] S2N_IKH_ZF_OLD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if negw_has_head "s2n_zf" th
          then MP_TAC(REWRITE_RULE[s2n_zf; ALL] th) THEN
               REWRITE_TAC[s2n_zf; ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC);
        FIRST_ASSUM(fun th ->
          if is_comb(concl th) && ikh_head_is "ALL" (concl th) &&
             can (find_term (fun t -> t = `blocked:int64`)) (concl th) &&
             ikh_has_const "nonoverlapping" (concl th)
          then MP_TAC(REWRITE_RULE[ALL] th) THEN
               REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC);
        FIRST_ASSUM(fun th -> if aconv (concl th) imt_ps_cpb
                              then ACCEPT_TAC th else NO_TAC);
        REWRITE_TAC[ALL; MEM; s2n_negw_known] THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (imt_ps_z `ALL (nonoverlapping (word_add (conn:int64)
        (word s2n_connection__handshake__io),40))
      (s2n_ikh_zone conn CP K (FILTER (\b. ~(MEM b ([]:(int64#num)list)))
         ((live:H->(int64#num)list) (h:H))))`) ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; imt_ps_cp; imt_ps_k;
       `live:H->(int64#num)list`; `h:H`; `[]:(int64#num)list`; `1872`;
       `40`] S2N_IKH_ZF_FIELD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
        CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(fun th ->
          if aconv (concl th)
            `ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
               (s2n_negw_known pc ka kl io iol)`
          then MP_TAC(REWRITE_RULE[ALL; s2n_negw_known] th) THEN
               REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC)];
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (imt_ps_z `s2n_ikh_zf (conn:int64) CP K (FILTER (\b. ~(MEM b
       ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H)))
       [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
        tlsb:int64,(libs2n_tls_size:num);
        word_add conn (word s2n_connection__handshake__io),40]`) ASSUME_TAC
  THENL
   [REWRITE_TAC[s2n_ikh_zf; ALL] THEN
    FIRST_ASSUM(fun th -> if ikh_head_is "s2n_ikh_zf" (concl th)
      then MP_TAC(REWRITE_RULE[s2n_ikh_zf; ALL] th) else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (imt_ps_z `s2n_ikh_pkg (conn:int64) CP K (FILTER (\b. ~(MEM b
      ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H)))
      [1632;1672;1712;1752;1816] (pc:num) (ka:int64) (kl:num) (cfg:tls_cfg)
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (s:armstate)`)
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `cfg:tls_cfg`;
        `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `conn:int64`;
        imt_ps_cp; imt_ps_k; `live:H->(int64#num)list`; `h:H`;
        `[]:(int64#num)list`; imt_ps_sel; `s:armstate`] S2N_IKH_PKG_OF) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun hp -> if negw_has_head "s2n_int_heap" hp
                    then ACCEPT_TAC hp else NO_TAC);
        REWRITE_TAC[MEM]; REWRITE_TAC[MEM]; REWRITE_TAC[MEM];
        REWRITE_TAC[ALL];
        REWRITE_TAC[s2n_ikh_apart; ALL]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_IMT_PS_BLIND_N = prove(S2N_IMT_PS_BLIND_N_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN imt_psb_unfold_tac THEN
  imt_psb_env_tac THEN
  imt_psn_s2 THEN imt_psn_s3 THEN imt_psn_s4 THEN imt_psn_s5 THEN
  REWRITE_TAC[S2N_IMT_DONE_SPLIT; s2n_imt_kc; s2n_drv_mem] THEN
  REPEAT CONJ_TAC THEN imt_psb_final);;

(* ----------------------------------------------------------------------- *)
(* The lift: the facts of the callee, the bytes that it leaves, the frame. *)
(* ----------------------------------------------------------------------- *)

let imt_ps_freed_tm = `s2n_psend_freed (fl:byte) (size:int32)`;;

(* the facts of handshake.io at s (size not 0), in the ghost form *)
let imt_ps_hio_F : tactic =
  W(fun (asl,_) ->
    let ge = imt_ghost_eqs2 asl in
    SUBGOAL_THEN `~(read (memory :> bytes32 (word_add conn (word 1880)))
                      (s:armstate) = word 0)` ASSUME_TAC THENL
     [REWRITE_TAC ge THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                  `tls_ev_msgs (tls_g_tr g)`; `s:armstate`]
                 S2N_IMT_HIO_FREED) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
                 (CONJUNCTS (REWRITE_RULE ge th))));;

(* the callee's postcondition in the case of the release of the blob *)
let imt_ps_post_F : tactic =
  SUBGOAL_THEN `s2n_psend_freed (fl:byte) (size:int32)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_psend_freed] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th ->
    if concl th = imt_ps_freed_tm then th
    else REWRITE_RULE[ASSUME imt_ps_freed_tm] th);;

let imt_ps_cont_th : tactic =
  SUBGOAL_THEN `!blk:int64#num. read (memory :> bytes blk) (s:armstate) =
                                (cont:int64#num->num) blk` ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
                              rand(concl th) = `cont:int64#num->num`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN BETA_TAC THEN REFL_TAC;
    ALL_TAC];;

(* the blocks of the connection are in the regions of the allocator *)
let imt_ps_regions : tactic =
  SUBGOAL_THEN `EX (contained (conn:int64,4280)) regions` ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s:armstate`; `conn:int64`; `4280`]
                 S2N_IMW_LIVE_REGION) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (word_add (conn:int64) (word 1872),40)) regions`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_EX_CONTAINED_SUB THEN
    EXISTS_TAC `(conn:int64,4280)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (word_add (conn:int64) (word 4208),4)) regions`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_EX_CONTAINED_SUB THEN
    EXISTS_TAC `(conn:int64,4280)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

let imt_ps_rio_tm_F = `!a:int64. ALL (nonoverlapping (a,1))
          [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
           tlsb:int64,libs2n_tls_size;
           word_add conn (word s2n_connection__handshake__io),40] /\
        (ALL (nonoverlapping (a,1)) regions \/
         EX (contained (a,1)) ((live:H->(int64#num)list)
                                ((free:H->int64->H) (h:H) (data:int64))))
        ==> read (memory :> bytes8 a) (s':armstate) =
            read (memory :> bytes8 a) (s:armstate)`;;

let imt_ps_rio_F : tactic =
  SUBGOAL_THEN imt_ps_rio_tm_F ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN REWRITE_TAC[ALL] THEN STRIP_TAC THENL
     [MP_TAC(SPECL [`CONS (word_sub (stackpointer:int64)
                            (word((sk + 208) + 32)),(sk + 208) + 32)
                       (CONS (tlsb:int64,36)
                         (CONS (word_add conn (word 1872),40)
                           (CONS (word_add conn (word 4208),4)
                             (regions:(int64#num)list))))`;
                    `a:int64`; `s:armstate`; `s':armstate`]
                   (CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP))) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC S2N_IMT_NOV_SYM THEN MATCH_MP_TAC S2N_IMT_SUB_NOV THEN
            EXISTS_TAC `(word_sub (stackpointer:int64) (word(sk + n)),sk + n)`
              THEN
            CONJ_TAC THENL
             [FIRST_ASSUM ACCEPT_TAC;
              MATCH_MP_TAC S2N_IMT_NOV_SYM THEN FIRST_ASSUM ACCEPT_TAC];
            FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC S2N_IMT_EX_NOV THEN
            EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
            FIRST_ASSUM ACCEPT_TAC];
          FIRST_ASSUM(fun th -> if hsl_is_w'_frame th
            then MP_TAC(REWRITE_RULE[S2N_IMT_FRAME_LIST4; GSYM SEQ_ASSOC] th)
            else NO_TAC) THEN
          DISCH_THEN ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      (* the byte is in a live block of the new heap *)
      FIRST_X_ASSUM(fun th -> match concl th with
        Comb(Comb(Const("EX",_),_),_) when
          can (find_term (fun t -> t = `a:int64`)) (concl th) ->
          MP_TAC(REWRITE_RULE[ASSUME `(live:H->(int64#num)list)
             ((free:H->int64->H) (h:H) (data:int64)) =
             FILTER (\(q:int64,n:num). ~(q = data)) (live h)`] th)
        | _ -> NO_TAC) THEN
      REWRITE_TAC[GSYM EX_MEM] THEN
      DISCH_THEN(X_CHOOSE_THEN `blk:int64#num` STRIP_ASSUME_TAC) THEN
      FIRST_ASSUM(fun th -> match concl th with
        Comb(Comb(Const("ALL",_),_),_) when
          can (find_term (fun t -> t = `s':armstate`)) (concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "alloc_ib_splice"
                                   with Failure _ -> false)) (concl th)
        -> MP_TAC(REWRITE_RULE[GSYM ALL_MEM] th)
        | _ -> NO_TAC) THEN
      DISCH_THEN(MP_TAC o SPEC `blk:int64#num`) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `blk = (conn:int64,4280)` THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(fun th -> if concl th = `blk = (conn:int64,4280)`
                      then SUBST_ALL_TAC th else NO_TAC) THEN
        DISCH_TAC THEN
        MP_TAC(SPECL [`a:int64`; `conn:int64`; `s:armstate`; `s':armstate`]
                     S2N_IMT_SPLICE_BYTE) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [FIRST_ASSUM(fun th -> if concl th = `read (memory :> bytes
             (conn:int64,4280)) (s':armstate) =
              alloc_ib_splice ((cont:int64#num->num) (conn,4280)) 1872 40
                (read (memory :> bytes (word_add conn (word 1872),40)) s')`
              then MP_TAC th else NO_TAC) THEN
             ASM_REWRITE_TAC[];
            FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN ACCEPT_TAC];
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MATCH_MP_TAC S2N_IMT_BYTE_IN_BLOCK THEN
        EXISTS_TAC `blk:int64#num` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC];;

let imt_ps_blind_F : tactic =
  W(fun (asl,_) ->
    let ge = imt_ghost_eqs2 asl in
    let inst = REWRITE_RULE ge (s2n_imw_spec S2N_IMT_PS_BLIND_F
      ["P",imwP; "s",`s:armstate`;
       "h1",`(free:H->int64->H) (h:H) (data:int64)`]) in
    MP_TAC inst THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(MP_TAC o SPEC `s':armstate`) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]]);;

(* the bytes of the ghost memory (ea,el) are not changed by the callee *)
let imt_ps_ea_tac : tactic =
  MP_TAC(SPECL [`CONS (word_sub (stackpointer:int64)
                         (word((sk + 208) + 32)),(sk + 208) + 32)
                    (CONS (tlsb:int64,36)
                      (CONS (word_add conn (word 1872),40)
                        (CONS (word_add conn (word 4208),4)
                          (regions:(int64#num)list))))`;
                `ea:int64`; `el:num`; `s:armstate`; `s':armstate`]
               S2N_HSL_FRAME_BYTES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC S2N_IMT_NOV_SYM THEN MATCH_MP_TAC S2N_IMT_SUB_NOV THEN
        EXISTS_TAC `(word_sub (stackpointer:int64) (word(sk + n)),sk + n)` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        MATCH_MP_TAC S2N_IMT_NOV_SYM THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_IMT_EX_NOV THEN
        EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC S2N_IMT_EX_NOV THEN
        EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM(fun th -> if hsl_is_w'_frame th
        then MP_TAC(REWRITE_RULE[S2N_IMT_FRAME_LIST4; GSYM SEQ_ASSOC] th)
        else NO_TAC) THEN
      DISCH_THEN ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let imt_ps_post_fin : tactic =
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    imt_ps_ea_tac;
    ASM_REWRITE_TAC[];
    EXISTS_TAC `(free:H->int64->H) (h:H) (data:int64)` THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           ASM_REWRITE_TAC[S2N_IMT_FLAGS_BITS]]];;

let imt_ps_frame_fin_tac =
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> hsl_is_w'_frame th) asl) in
    let c' = rator(rator(concl cth)) in
    let cwin = subst [`(word_sub (stackpointer:int64) (word (sk + n)),sk + n)`,
                      `(word_sub (stackpointer:int64)
                          (word ((sk + 208) + 32)),(sk + 208) + 32)`] c' in
    let sub = mk_comb(mk_comb(hsl_subsumed_tm, c'), cwin) in
    let stack_elem_tac =
      MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
      MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
      REWRITE_TAC[GSYM contained] THEN FIRST_ASSUM ACCEPT_TAC in
    let rec frame_tac g =
      (MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
       (MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
         [frame_tac; frame_tac]) ORELSE
       stack_elem_tac) g in
    SUBGOAL_THEN sub ASSUME_TAC THENL
     [REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN frame_tac; ALL_TAC]) THEN
  W(fun (asl,w) ->
    let fc = rator(rator w) in
    let cth = snd(find (fun (_,th) -> hsl_is_w'_frame th) asl) in
    let sub1 = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(concl th)))) = "subsumed"
      with Failure _ -> false) asl) in
    let cwin = rand(concl sub1) in
    let sub2 = mk_comb(mk_comb(hsl_subsumed_tm, cwin), fc) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    SUBGOAL_THEN sub2 (fun sth ->
      ACCEPT_TAC (MATCH_MP S2N_HSL_SUBSUME_APPLY
        (CONJ (MATCH_MP S2N_HSL_SUBSUME_APPLY (CONJ cth sub1)) sth))) THEN
    ALLOC_SUBSUMED_TAC idem);;

let imt_ps_hio_N : tactic =
  W(fun (asl,_) ->
    let ge = imt_ghost_eqs2 asl in
    SUBGOAL_THEN `read (memory :> bytes32 (word_add conn (word 1880)))
                    (s:armstate) = word 0` ASSUME_TAC THENL
     [REWRITE_TAC ge THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                  `tls_ev_msgs (tls_g_tr g)`; `s:armstate`]
                 S2N_IMT_HIO_NOTFREED) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
                 (CONJUNCTS (REWRITE_RULE ge th)))) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `data:int64 = word 0`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `size:int32 = word 0`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `allocated:int32 = word 0`
                          then SUBST_ALL_TAC th else NO_TAC);;

let imt_ps_post_N : tactic =
  SUBGOAL_THEN `~(s2n_psend_freed (fl:byte) (word 0:int32))` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_psend_freed]; ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th ->
    if concl th = `~(s2n_psend_freed (fl:byte) (word 0:int32))` then th
    else REWRITE_RULE[ASSUME `~(s2n_psend_freed (fl:byte) (word 0:int32))`]
           th) THEN
  SUBGOAL_THEN `ALL (\(p:int64,n:num). ~(p = word 0))
                  ((live:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let imt_ps_rio_tm_N = `!a:int64. ALL (nonoverlapping (a,1))
          [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
           tlsb:int64,libs2n_tls_size;
           word_add conn (word s2n_connection__handshake__io),40] /\
        (ALL (nonoverlapping (a,1)) regions \/
         EX (contained (a,1)) ((live:H->(int64#num)list) (h:H)))
        ==> read (memory :> bytes8 a) (s':armstate) =
            read (memory :> bytes8 a) (s:armstate)`;;

let imt_ps_rio_N : tactic =
  SUBGOAL_THEN imt_ps_rio_tm_N ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN REWRITE_TAC[ALL] THEN STRIP_TAC THENL
     [MP_TAC(SPECL [`CONS (word_sub (stackpointer:int64)
                            (word((sk + 208) + 32)),(sk + 208) + 32)
                       (CONS (tlsb:int64,36)
                         (CONS (word_add conn (word 1872),40)
                           (CONS (word_add conn (word 4208),4)
                             (regions:(int64#num)list))))`;
                    `a:int64`; `s:armstate`; `s':armstate`]
                   (CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP))) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC S2N_IMT_NOV_SYM THEN MATCH_MP_TAC S2N_IMT_SUB_NOV THEN
            EXISTS_TAC `(word_sub (stackpointer:int64) (word(sk + n)),sk + n)`
              THEN
            CONJ_TAC THENL
             [FIRST_ASSUM ACCEPT_TAC;
              MATCH_MP_TAC S2N_IMT_NOV_SYM THEN FIRST_ASSUM ACCEPT_TAC];
            FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC S2N_IMT_EX_NOV THEN
            EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
            FIRST_ASSUM ACCEPT_TAC];
          FIRST_ASSUM(fun th -> if hsl_is_w'_frame th
            then MP_TAC(REWRITE_RULE[S2N_IMT_FRAME_LIST4; GSYM SEQ_ASSOC] th)
            else NO_TAC) THEN
          DISCH_THEN ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      (* the byte is in a live block *)
      FIRST_X_ASSUM(fun th -> match concl th with
        Comb(Comb(Const("EX",_),_),_) when
          can (find_term (fun t -> t = `a:int64`)) (concl th) -> MP_TAC th
        | _ -> NO_TAC) THEN
      REWRITE_TAC[GSYM EX_MEM] THEN
      DISCH_THEN(X_CHOOSE_THEN `blk:int64#num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `MEM (blk:int64#num) (FILTER (\(q:int64,n:num).
                      ~(q = word 0)) ((live:H->(int64#num)list) (h:H)))`
        ASSUME_TAC THENL
       [MATCH_MP_TAC S2N_IMT_FILTER_NULL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> match concl th with
        Comb(Comb(Const("ALL",_),_),_) when
          can (find_term (fun t -> t = `s':armstate`)) (concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "alloc_ib_splice"
                                   with Failure _ -> false)) (concl th)
        -> MP_TAC(REWRITE_RULE[GSYM ALL_MEM] th)
        | _ -> NO_TAC) THEN
      DISCH_THEN(MP_TAC o SPEC `blk:int64#num`) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `blk = (conn:int64,4280)` THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(fun th -> if concl th = `blk = (conn:int64,4280)`
                      then SUBST_ALL_TAC th else NO_TAC) THEN
        DISCH_TAC THEN
        MP_TAC(SPECL [`a:int64`; `conn:int64`; `s:armstate`; `s':armstate`]
                     S2N_IMT_SPLICE_BYTE) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [FIRST_ASSUM(fun th -> if concl th = `read (memory :> bytes
             (conn:int64,4280)) (s':armstate) =
              alloc_ib_splice ((cont:int64#num->num) (conn,4280)) 1872 40
                (read (memory :> bytes (word_add conn (word 1872),40)) s')`
              then MP_TAC th else NO_TAC) THEN
             ASM_REWRITE_TAC[];
            FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN ACCEPT_TAC];
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MATCH_MP_TAC S2N_IMT_BYTE_IN_BLOCK THEN
        EXISTS_TAC `blk:int64#num` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC];;

let imt_ps_blind_N : tactic =
  W(fun (asl,_) ->
    let ge = imt_ghost_eqs2 asl @
      [ASSUME `read (memory :> bytes64 (word_add conn (word 1872)))
                (s:armstate) = word 0`;
       ASSUME `read (memory :> bytes32 (word_add conn (word 1884)))
                (s:armstate) = word 0`] in
    let inst = REWRITE_RULE ge (s2n_imw_spec S2N_IMT_PS_BLIND_N
      ["P",imwP; "s",`s:armstate`]) in
    MP_TAC inst THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o SPEC `s':armstate`) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]]);;

let imt_ps_post_fin_N : tactic =
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    imt_ps_ea_tac;
    ASM_REWRITE_TAC[];
    EXISTS_TAC `h:H` THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           ASM_REWRITE_TAC[S2N_IMT_FLAGS_BITS]]];;

let imt_ps_ant_tac =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN imt_ps_facts_tac THEN REPEAT CONJ_TAC THEN imt_ps_close;;

let imt_ps_after_tac =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  imt_ps_facts_tac THEN imt_ps_cont_th THEN imt_ps_regions THEN
  ASM_CASES_TAC `size:int32 = word 0` THENL
   [imt_ps_hio_N THEN imt_ps_post_N THEN imt_ps_rio_N THEN
    imt_ps_blind_N THEN CONJ_TAC THENL
     [imt_ps_post_fin_N; imt_ps_frame_fin_tac];
    imt_ps_hio_F THEN imt_ps_post_F THEN imt_ps_rio_F THEN
    imt_ps_blind_F THEN CONJ_TAC THENL
     [imt_ps_post_fin; imt_ps_frame_fin_tac]];;

let S2N_IMT_PSEND_TAC =
  S2N_IMT_PSEND_INTRO_TAC THEN HSL_LIFT_TAC s2n_imt_ps_thm THEN
  CONJ_TAC THENL [imt_ps_ant_tac; imt_ps_after_tac];;

let S2N_IMR_PSEND = prove(S2N_IMR_PSEND_STMT, S2N_IMT_PSEND_TAC);;
