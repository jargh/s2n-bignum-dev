(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE COMPLETION OF THE HEADER OF A HANDSHAKE MESSAGE IN THE WRITE          *)
(* ITERATION OF s2n_negotiate_impl: the lift S2N_IMW_FINISH_HEADER of        *)
(* s2n_negotiate_impl_write_spec.ml (the call of                             *)
(* s2n_handshake_finish_header on the stuffer handshake.io of the            *)
(* connection).                                                              *)
(*                                                                           *)
(* The callee completes the message that a send handler has written in the   *)
(* stuffer: the type byte, three length bytes that the header writer         *)
(* (s2n_handshake_write_header) left as zeros, and the body. With the read   *)
(* cursor at 0 and the write cursor at the end of the body it writes the     *)
(* length of the body (the write cursor minus 4) in the three bytes after    *)
(* the type, rewinds the read cursor to 0 (it is 0 already), sets the write  *)
(* cursor to the length of the whole message and the high water mark to the  *)
(* larger of itself and that length, and returns 0; if the body does not     *)
(* fit the 24-bit length field or the data pointer of the blob is NULL, it   *)
(* reports an error and returns -1. The lift states the success on the       *)
(* driver invariant:                                                         *)
(*                                                                           *)
(*  - at the entry the invariant inside a call (the send handler has run:    *)
(*    the message in flight is tls_handshake (mt,body), whose header and     *)
(*    body are in handshake.io as [mt; 0; 0; 0] ++ body, s2n_srv_io_hmsg)    *)
(*    gives the facts of the callee: the cursors, the blob (live, not NULL,  *)
(*    at least 17413 bytes while the handshake is not complete), the body    *)
(*    below the 24-bit bound (the legality of the message in flight,         *)
(*    S2N_IMX_FLIGHT_LEN of s2n_imx_ck.ml), so that the callee is in its     *)
(*    success case;                                                          *)
(*                                                                           *)
(*  - after the call the rest of the invariant (s2n_hsl_rest) holds again by *)
(*    the blindness lemma S2N_IFH_BLIND (an assumed statement of             *)
(*    s2n_imw_fh_lift_spec.ml: the footprint is the three length bytes, the  *)
(*    cursors and the high water mark, the stack window and the thread-local *)
(*    block), the allocator by its frame property, the stuffer is recomputed *)
(*    (the cursors 0 and the length of the message, the high water mark),    *)
(*    the message in flight is the contents of handshake.io               *)
(*    (s2n_srv_io_sending), the position fact of the flight (s2n_srv_fl_pos) *)
(*    is the one of the precondition, and the fields that the contract of a  *)
(*    send handler keeps (the sixteen words of s2n_hsl_keepo, the position,  *)
(*    the input side) are those of the entry; the bridge S2N_IMX_SINV_DRV    *)
(*    gives the invariant between calls;                                     *)
(*                                                                           *)
(*  - the frame is the stack window of the callee inside the window of the   *)
(*    statement, the three bytes of the blob, the three cursors and the      *)
(*    thread-local block, among the regions of the invariant.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_fh_lift_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_finish_header_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ccs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_keep.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imx_ck.ml";;


(* ---- pure lemmas
   --------------------------------------------------------- *)

let S2N_IFH_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_IFH_LEN1 = prove
 (`!(mt:byte). LENGTH [mt] = 1`, REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let S2N_IFH_LEN3 = prove
 (`LENGTH [word 0:byte; word 0; word 0] = 3`,
  REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

(* the length of the message of the handler (header and body) *)
let S2N_IFH_LEN4 = prove
 (`!(mt:byte) (body:byte list).
     LENGTH(APPEND [mt; word 0; word 0; word 0] body) = 4 + LENGTH body`,
  REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC);;

let S2N_IFH_LEN_HS = prove
 (`!(mt:byte) (body:byte list).
     LENGTH(tls_handshake(mt,body)) = 4 + LENGTH body`,
  REWRITE_TAC[tls_handshake; LENGTH; LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_IFH_BYTE1 = prove
 (`!(a:int64) (mt:byte) (s:armstate).
     read (memory :> bytelist(a,1)) s = [mt]
     ==> read (memory :> bytes8 a) s = mt`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; num_of_bytelist;
              S2N_HSL_READ_BYTES8] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[WORD_VAL]);;

(* the type byte and the body of the message at the start of the blob *)
let S2N_IFH_HMSG_BYTES = prove
 (`!(a:int64) (mt:byte) (body:byte list) (s:armstate).
     read (memory :> bytelist(a,4 + LENGTH body)) s =
       APPEND [mt; word 0; word 0; word 0] body
     ==> read (memory :> bytes8 a) s = mt /\
         read (memory :> bytelist(word_add a (word 4),LENGTH body)) s = body`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `4 + LENGTH(body:byte list) =
                LENGTH [mt:byte] +
                LENGTH(APPEND [word 0:byte; word 0; word 0] body)`
   SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; S2N_IFH_LEN1; S2N_IFH_LEN3] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `APPEND [mt:byte; word 0; word 0; word 0] body =
                APPEND [mt] (APPEND [word 0; word 0; word 0] body)`
   SUBST1_TAC THENL [REWRITE_TAC[APPEND]; ALL_TAC] THEN
  REWRITE_TAC[S2N_IFH_BYTELIST_APPEND] THEN
  SUBGOAL_THEN
   `LENGTH(APPEND [word 0:byte; word 0; word 0] body) =
    LENGTH [word 0:byte; word 0; word 0] + LENGTH body` SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND]; ALL_TAC] THEN
  REWRITE_TAC[S2N_IFH_BYTELIST_APPEND] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IFH_BYTE1 THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try lhand(concl th) =
        `read (memory :> bytelist(a:int64,LENGTH [mt:byte])) (s:armstate)`
      with _ -> false)) THEN
    REWRITE_TAC[S2N_IFH_LEN1];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try rand(rator(lhand(concl th))) =
          `memory :> bytelist
          (word_add (word_add (a:int64) (word (LENGTH [mt:byte])))
                    (word (LENGTH [word 0:byte; word 0; word 0])),
           LENGTH (body:byte list))`
      with _ -> false)) THEN
    REWRITE_TAC[S2N_IFH_LEN1; S2N_IFH_LEN3; GSYM WORD_ADD_ASSOC;
                GSYM WORD_ADD] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN DISCH_THEN ACCEPT_TAC]);;

(* the blob of handshake.io before the handshake is complete: not NULL,    *)
(* room, no wrap-around, the flags                                          *)
let S2N_IFH_HIO_FACTS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s:armstate).
     s2n_int_hio conn live h ms s /\ ~(tls_nfin ms = 2)
     ==> ~(read (memory :> bytes64 (word_add conn (word 1872))) s = word 0) /\
         17413 <= val(read (memory :> bytes32 (word_add conn (word 1880))) s)
         /\ val(read (memory :> bytes64 (word_add conn (word 1872))) s) +
            val(read (memory :> bytes32 (word_add conn (word 1880))) s) <
            2 EXP 64 /\
         bit 1 (read (memory :> bytes8 (word_add conn (word 1908))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN FIRST [ASM_REWRITE_TAC[] THEN NO_TAC; ASM_MESON_TAC[]]);;


(* ---- the callee on the stuffer handshake.io, at the entry
   ---------------- *)

(* the theorem of the callee at the stuffer of the connection, at the
   entry state of the lift *)
let s2n_ifh_thm0 =
  SPECL [`word_add conn (word 1872):int64`; `bdata:int64`; `bsize:int32`;
         `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `mt:byte`;
         `body:byte list`; `pc:num`; `returnaddress:int64`;
         `stackpointer:int64`; `imp "__tls_get_addr":int64`; `tlsb:int64`;
         `ea:int64`; `el:num`; `ev:num`]
        S2N_HANDSHAKE_FINISH_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let s2n_ifh_thm =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] s2n_ifh_thm0);;

let S2N_IFH_INTRO_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN
  GHOST_INTRO_TAC `bdata:int64`
   `read (memory :> bytes64 (word_add conn
      (word s2n_connection__handshake__io__blob__data)))` THEN
  GHOST_INTRO_TAC `bsize:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__blob__size)))` THEN
  GHOST_INTRO_TAC `rc:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__read_cursor)))` THEN
  GHOST_INTRO_TAC `wc:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__write_cursor)))` THEN
  GHOST_INTRO_TAC `hwm:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__high_water_mark)))` THEN
  GHOST_INTRO_TAC `fl:byte`
   `read (memory :> bytes8 (word_add conn
      (word s2n_connection__handshake__io__growable)))`;;


(* ---- the facts of the entry state
   ---------------------------------------- *)

(* the invariant in pieces, the message of handshake.io in the form of the  *)
(* ghosts, the blob (a live block of the allocator apart from the other     *)
(* regions), the environment                                                *)
let S2N_IFH_PRE_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_inv_send_in" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[S2N_HSL_INV_SPLIT] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hsl_rest" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in;
                                   s2n_srv_heap] th) else NO_TAC) THEN
  hsl_with_asm (hsl_is_app "s2n_srv_io_hmsg") (fun th ->
    let th' = REWRITE_RULE[s2n_srv_io_hmsg; s2n_srv_io_msg; S2N_IFH_LEN4] th in
    W(fun (asl,_) ->
      let ghs = map snd (filter (fun (_,t) -> hsl_is_read_eq_s t) asl) in
      STRIP_ASSUME_TAC(REWRITE_RULE ghs th'))) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_int_stuffer" th then
    W(fun (asl,_) ->
      let ghs = map snd (filter (fun (_,t) -> hsl_is_read_eq_s t) asl) in
      STRIP_ASSUME_TAC(REWRITE_RULE ghs (hsl_norm_stuffer_rule th)))
    else NO_TAC) THEN
  hsl_with_asm (hsl_is_app "s2n_hsl_hio_ok") (fun th ->
    let th' = REWRITE_RULE[s2n_hsl_hio_ok; LET_DEF; LET_END_DEF] th in
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
     (fun g1 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
     (fun g2 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes8 (word_add conn (word 1908))) s = fl`)
     (fun g3 -> STRIP_ASSUME_TAC (REWRITE_RULE[g1;g2;g3] th'))))) THEN
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_ENV_GOT th)) THEN
  hsl_with_asm (hsl_is_app "allocator_model") (fun th ->
    hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      STRIP_ASSUME_TAC(MP (SPECL [`h:H`; `s:armstate`]
        (CONJUNCT1(REWRITE_RULE[allocator_model] th))) hr))) THEN
  hsl_with_asm hsl_is_all_live_blocks (fun allth ->
   hsl_with_asm (hsl_is_mem_of hsl_conn_v) (fun memc ->
   hsl_with_asm (hsl_is_mem_of hsl_bdata_v) (fun memb ->
     let cf = hsl_blockfacts allth memc (lhand(concl memc)) in
     let bf = hsl_blockfacts allth memb (lhand(concl memb)) in
     MAP_EVERY STRIP_ASSUME_TAC [cf; bf]))) THEN
  SUBGOAL_THEN `~((conn:int64,4280) = (bdata:int64,val(bsize:int32)))`
   ASSUME_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN
    FIRST_ASSUM(fun th -> if concl th = `~(bdata:int64 = conn)` then
                  MP_TAC th else NO_TAC) THEN MESON_TAC[];
    ALL_TAC] THEN
  hsl_with_asm hsl_is_pairwise_nov (fun pw ->
   hsl_with_asm (hsl_is_mem_of hsl_conn_v) (fun memc ->
   hsl_with_asm (hsl_is_mem_of hsl_bdata_v) (fun memb ->
   hsl_with_asm (fun th -> is_neg (concl th) && is_eq(rand(concl th)) &&
                            is_pair(lhand(rand(concl th)))) (fun neq ->
     ASSUME_TAC (MATCH_MP S2N_HSL_PAIRWISE_NONOV
       (CONJ pw (CONJ memc (CONJ memb neq)))))))) THEN
  W(fun (asl,_) ->
    let alls = filter hsl_is_all_nov_regions (map snd asl) in
    let exc = snd(find (fun (_,th) -> hsl_is_ex_contained hsl_conn_v th) asl)
    and exb = snd(find (fun (_,th) -> hsl_is_ex_contained hsl_bdata_v th)
                       asl) in
    MAP_EVERY (fun a -> MAP_EVERY (fun ex ->
      ASSUME_TAC (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ ex a)))
      [exc; exb]) alls);;

(* the numbers of the entry: the cursors, the length of the body below the   *)
(* 24-bit bound (the legality of the message in flight), the blob not NULL,  *)
(* the type byte and the body in the blob, and the case of the callee        *)
let S2N_IFH_NUM_TAC =
  W(fun (asl,_) ->
    let find_c tm = snd(find (fun (_,th) -> concl th = tm) asl) in
    let ab = snd(find (fun (_,th) -> hsl_is_app "tls_inv_abs" th) asl) in
    let fl = find_c `tls_g_fl g = [EvMsg F (tls_handshake (mt,body))]` in
    ASSUME_TAC(MATCH_MP S2N_IMX_FLIGHT_LEN (CONJ ab fl))) THEN
  W(fun (asl,_) ->
    let find_c tm = snd(find (fun (_,th) -> concl th = tm) asl) in
    let ih = snd(find (fun (_,th) ->
      has_const_named "s2n_int_hio" (concl th) &&
      rand(concl th) = `s:armstate`) asl) in
    let nfin = find_c `~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)` in
    let th = MATCH_MP S2N_IFH_HIO_FACTS (CONJ ih nfin) in
    let g1 = find_c
      `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`
    and g2 = find_c
      `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`
    and g3 = find_c
      `read (memory :> bytes8 (word_add conn (word 1908))) s = fl` in
    MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE [g1; g2; g3] th))) THEN
  SUBGOAL_THEN `val(wc:int32) = 4 + LENGTH(body:byte list)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th =
      `(wc:int32) = word(4 + LENGTH(body:byte list))` then
      REWRITE_TAC[th; VAL_WORD; DIMINDEX_32] else NO_TAC) THEN
    MATCH_MP_TAC MOD_LT THEN
    S2N_IMW_ARITH_FROM [`LENGTH(body:byte list) < 2 EXP 24`];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(rc:int32) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `(rc:int32) = word 0` then
      REWRITE_TAC[th; VAL_WORD_0] else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32) + 4)` ASSUME_TAC THENL
   [S2N_IMW_ARITH_FROM [`val(wc:int32) = 4 + LENGTH(body:byte list)`;
                        `val(rc:int32) = 0`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(2 EXP 24 <= val(wc:int32) - val(rc:int32) - 4)`
   ASSUME_TAC THENL
   [S2N_IMW_ARITH_FROM [`val(wc:int32) = 4 + LENGTH(body:byte list)`;
                        `val(rc:int32) = 0`;
                        `LENGTH(body:byte list) < 2 EXP 24`];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) - val(rc:int32) - 4 = LENGTH(body:byte list)`
   ASSUME_TAC THENL
   [S2N_IMW_ARITH_FROM [`val(wc:int32) = 4 + LENGTH(body:byte list)`;
                        `val(rc:int32) = 0`];
    ALL_TAC] THEN
  W(fun (asl,_) ->
    let bl = snd(find (fun (_,th) -> concl th =
      `read (memory :> bytelist(bdata:int64,4 + LENGTH(body:byte list)))
            (s:armstate) = APPEND [mt; word 0; word 0; word 0] body`) asl) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP S2N_IFH_HMSG_BYTES bl)));;


(* ---- the antecedent of the callee and its precondition at the entry
   --------- *)

let S2N_IFH_ANT_TAC =
  SUBGOAL_THEN `val (conn:int64) + 4280 <= 2 EXP 64` ASSUME_TAC THENL
   [HSL_NOWRAP_TAC hsl_conn_v; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      HSL_NOVLIST_TAC; HSL_NOVLIST_TAC;
      MATCH_MP_TAC S2N_IMW_NONNULL_OFF THEN CONJ_TAC THENL
       [S2N_IMW_ARITH_FROM [`val(conn:int64) + 4280 <= 2 EXP 64`]; ARITH_TAC];
      S2N_IMW_ARITH_FROM [`val(rc:int32) = 0`];
      S2N_IMW_ARITH_FROM [`val(wc:int32) <= val(hwm:int32)`;
                          `val(hwm:int32) <= val(bsize:int32)`];
      S2N_IMW_ARITH_FROM [`val(bdata:int64) + val(bsize:int32) < 2 EXP 64`];
      HSL_NOVLIST_TAC; HSL_NOVLIST_TAC];
    REWRITE_TAC[ASSUME `val(wc:int32) - val(rc:int32) - 4 =
                        LENGTH(body:byte list)`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let S2N_IFH_ANT_GOAL_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN S2N_IFH_PRE_TAC THEN S2N_IFH_NUM_TAC THEN S2N_IFH_ANT_TAC;;


(* ---- the state after the callee
   ------------------------------------------ *)

(* the blindness of the rest of the invariant to the footprint, at s (from  *)
(* the facts of the invariant inside a call)                                 *)
let S2N_IFH_BLIND_TAC =
  W(fun (asl,w) ->
    let find_c tm = snd(find (fun (_,th) -> concl th = tm) asl) in
    ignore(snd(find (fun (_,th) ->
      has_const_named "s2n_srv_inv_send_in" (concl th) &&
      rand(concl th) = `s:armstate`) asl));
    MP_TAC(s2n_imw_spec S2N_IFH_BLIND ["P",imwP; "s",`s:armstate`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(fun th ->
        ASSUME_TAC(REWRITE_RULE[find_c `read (memory :> bytes64 (word_add conn
          (word 1872))) s = bdata`] th))]);;

(* the length of the message as a number: the cursors are the words of the  *)
(* numbers 0 and 4 + LENGTH body                                            *)
let S2N_IFH_SUBST_TAC =
  SUBGOAL_THEN `val(word(4 + LENGTH(body:byte list)):int32) =
                4 + LENGTH body` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    S2N_IMW_ARITH_FROM [`LENGTH(body:byte list) < 2 EXP 24`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (hsl_asm_is `rc:int32 = word 0`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (hsl_asm_is
    `wc:int32 = word(4 + LENGTH(body:byte list))`));;

let S2N_IFH_AFTER1_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  S2N_IFH_BLIND_TAC THEN
  S2N_IFH_PRE_TAC THEN S2N_IFH_NUM_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if has_const_named "COND" (concl th) then
      REWRITE_RULE[ASSUME `~(val(wc:int32) < val(rc:int32) + 4)`;
                   ASSUME `~(2 EXP 24 <= val(wc:int32) - val(rc:int32) - 4)`;
                   ASSUME `~(bdata:int64 = word 0)`] th
    else th);;

(* the footprint of the callee at s' (the stack frame of the callee, the     *)
(* three length bytes of the blob, the three cursors, the thread-local       *)
(* block)                                                                    *)
let s2n_ifh_w' =
  `[word_sub (stackpointer:int64) (word 208),208;
    word_add (bdata:int64) (word 1),3; word_add (conn:int64) (word 1896),12;
    tlsb:int64,36]`;;

let S2N_IFH_KEEP_PROOF kth a =
  MP_TAC(SPECL [s2n_ifh_w'; a; `s:armstate`; `s':armstate`] kth) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [HSL_NOVLIST_TAC;
      FIRST_ASSUM(fun th -> if hsl_is_w'_frame th then ACCEPT_TAC th
                            else NO_TAC)];
    DISCH_THEN ACCEPT_TAC];;

let S2N_IFH_AFTER2_TAC =
  (* the frame of the callee as the regions W' *)
  SUBGOAL_THEN
   `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r)
       [word_sub (stackpointer:int64) (word 208),208;
        word_add (bdata:int64) (word 1),3;
        word_add (conn:int64) (word 1896),12; tlsb:int64,36])) s s'`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if hsl_is_c_frame th then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_sub (stackpointer:int64) (word 208),208)
              (word_sub stackpointer (word (sk + n)),sk + n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN
      S2N_IMW_ARITH_FROM [`sk + n <= val(stackpointer:int64)`]];
    ALL_TAC];;

let S2N_IFH_AFTER3_TAC =
  SUBGOAL_THEN
   `!a:int64. ALL (nonoverlapping (a,1))
      [word_sub stackpointer (word (sk + n)),sk + n; tlsb:int64,36;
       word_add (bdata:int64) (word 1),3; word_add (conn:int64) (word 1896),12]
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`
   ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    MP_TAC(SPECL [s2n_ifh_w'; `a:int64`; `s:armstate`; `s':armstate`]
                 hsl_k8) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
         [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
          MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
          EXISTS_TAC `(word_sub (stackpointer:int64) (word (sk + n)),sk + n)`
          THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        FIRST_ASSUM(fun th -> if hsl_is_w'_frame th then ACCEPT_TAC th
                              else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* the rest of the invariant holds at s' (the blindness lemma) *)
  hsl_with_asm (hsl_is_app "s2n_hsl_blind") (fun bth ->
    hsl_with_asm hsl_is_agree (fun ag ->
      ASSUME_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
        (MP (SPEC `s':armstate` (REWRITE_RULE[s2n_hsl_blind] bth)) ag))));;

let S2N_IFH_AFTER4_TAC =
  (* the bytes and the cursors are in the blocks, which are live *)
  SUBGOAL_THEN `contained (word_add (bdata:int64) (word 1),3)
                          (bdata,val(bsize:int32))` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    S2N_IMW_ARITH_FROM [`17413 <= val(bsize:int32)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 1896),12) (conn,4280)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (word_add (bdata:int64) (word 1),3))
                   ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN
    EXISTS_TAC `(bdata:int64,val(bsize:int32))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (word_add (conn:int64) (word 1896),12))
                   ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(conn:int64,4280)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (\w. ALL (nonoverlapping w) (regions:(int64#num)list) \/
             EX (contained w) ((live:H->(int64#num)list) h))
        [word_sub (stackpointer:int64) (word (sk + n)),sk + n; tlsb:int64,36;
         word_add (bdata:int64) (word 1),3;
         word_add (conn:int64) (word 1896),12]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* the allocator keeps its state *)
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) s'` ASSUME_TAC THENL
   [hsl_with_asm (hsl_is_app "allocator_model") (fun am ->
     hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      hsl_with_asm hsl_is_agree (fun ag ->
       hsl_with_asm (fun th -> hsl_is_app "ALL" th &&
                               has_const_named "EX" (concl th) &&
                               has_const_named "contained" (concl th))
        (fun win ->
          ACCEPT_TAC(MATCH_MP S2N_HSL_HEAP_KEEP
            (CONJ am (CONJ hr (CONJ win ag))))))));
    ALL_TAC];;

(* the fields of the stuffer that the callee does not write, the words of   *)
(* the position, the list keepo                                              *)
let S2N_IFH_AFTER5_TAC =
  FIRST_X_ASSUM(fun th -> if is_conj(concl th) && hsl_is_app "X0" th &&
                              has_const_named "MAX" (concl th)
                          then STRIP_ASSUME_TAC th else NO_TAC) THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s' =
    read (memory :> bytes64 (word_add conn (word 1872))) s` ASSUME_TAC THENL
   [S2N_IFH_KEEP_PROOF hsl_k64 `word_add (conn:int64) (word 1872)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s' =
    read (memory :> bytes32 (word_add conn (word 1880))) s` ASSUME_TAC THENL
   [S2N_IFH_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1880)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1884))) s' =
    read (memory :> bytes32 (word_add conn (word 1884))) s` ASSUME_TAC THENL
   [S2N_IFH_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1884)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1888))) s' =
    read (memory :> bytes8 (word_add conn (word 1888))) s` ASSUME_TAC THENL
   [S2N_IFH_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1888)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s' =
    read (memory :> bytes8 (word_add conn (word 1908))) s` ASSUME_TAC THENL
   [S2N_IFH_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1908)`;
    ALL_TAC] THEN
  HSL_KEEPO_TAC S2N_IFH_KEEP_PROOF;;

(* the words of the position at s' (the handshake type, the message number, *)
(* the state machine): those of the entry                                    *)
let S2N_IFH_POS_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 2028))) s' = ht`
   ASSUME_TAC THENL
   [SUBGOAL_THEN
     `read (memory :> bytes32 (word_add (conn:int64) (word 2028))) s' =
      read (memory :> bytes32 (word_add conn (word 2028))) s` MP_TAC THENL
     [S2N_IFH_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 2028)`;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if concl th =
      `read (memory :> bytes32 (word_add (conn:int64) (word 2028))) s = ht`
      then DISCH_THEN(fun k -> ACCEPT_TAC(TRANS k th)) else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 2032))) s' = mn`
   ASSUME_TAC THENL
   [SUBGOAL_THEN
     `read (memory :> bytes32 (word_add (conn:int64) (word 2032))) s' =
      read (memory :> bytes32 (word_add conn (word 2032))) s` MP_TAC THENL
     [S2N_IFH_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 2032)`;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if concl th =
      `read (memory :> bytes32 (word_add (conn:int64) (word 2032))) s = mn`
      then DISCH_THEN(fun k -> ACCEPT_TAC(TRANS k th)) else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 2060))) s' = sm`
   ASSUME_TAC THENL
   [SUBGOAL_THEN
     `read (memory :> bytes32 (word_add (conn:int64) (word 2060))) s' =
      read (memory :> bytes32 (word_add conn (word 2060))) s` MP_TAC THENL
     [S2N_IFH_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 2060)`;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if concl th =
      `read (memory :> bytes32 (word_add (conn:int64) (word 2060))) s = sm`
      then DISCH_THEN(fun k -> ACCEPT_TAC(TRANS k th)) else NO_TAC);
    ALL_TAC];;

(* nonoverlapping (ea,el) X from a fact contained X Y of the assumptions and *)
(* the disjointness of Y                                                     *)
let S2N_IFH_NOV_CONT_TAC =
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  W(fun (asl,w) ->
    let x = rand(rator w) in
    let cth = snd(find (fun (_,th) ->
      let c = concl th in
      try fst(dest_const(rator(rator c))) = "contained" && rand(rator c) = x
      with _ -> false) asl) in
    let y = rand(concl cth) in
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC y THEN
    CONJ_TAC THENL [ACCEPT_TAC cth; HSL_NOV_ATOM_TAC]);;

(* (ea,el) is kept: apart from the footprint *)
let S2N_IFH_EV_TAC =
  SUBGOAL_THEN
   `ALL (nonoverlapping (ea:int64,el))
      [word_sub (stackpointer:int64) (word 208),208;
       word_add (bdata:int64) (word 1),3; word_add (conn:int64) (word 1896),12;
       tlsb:int64,36]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
     [S2N_IFH_NOV_CONT_TAC; S2N_IFH_NOV_CONT_TAC; S2N_IFH_NOV_CONT_TAC;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(ea:int64,el)) s' = ev` ASSUME_TAC THENL
   [MP_TAC(SPECL [s2n_ifh_w'; `ea:int64`; `el:num`; `s:armstate`;
                  `s':armstate`] S2N_HSL_FRAME_BYTES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(fun th -> if hsl_is_w'_frame th then ACCEPT_TAC th
                              else NO_TAC)];
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;


(* the facts of the rest of the invariant at s' (the memory part and the    *)
(* pending input), and of the entry drvonly                                  *)
let S2N_IFH_FACTS_S'_TAC =
  W(fun (asl,w) ->
    let rest' = snd(find (fun (_,th) ->
      has_const_named "s2n_hsl_rest" (concl th) &&
      rand(concl th) = `s':armstate`) asl) in
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in] rest')) THEN
  W(fun (asl,w) ->
    let dv = snd(find (fun (_,th) ->
      has_const_named "s2n_imw_drvonly" (concl th) &&
      rand(concl th) = `s:armstate`) asl) in
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_imw_drvonly] dv));;

(* the callee's cursors and bytes at s' in terms of the numbers              *)
let s2n_ifh_w4 = `word(4 + LENGTH(body:byte list)):int32`;;
let s2n_ifh_v4 =
  `val(word(4 + LENGTH(body:byte list)):int32) = 4 + LENGTH body`;;

let S2N_IFH_NORM_TAC =
  W(fun (asl,_) ->
    let v4 = snd(find (fun (_,th) -> concl th = s2n_ifh_v4) asl) in
    RULE_ASSUM_TAC(fun th ->
      if concl th <> concl v4 &&
         can (find_term (fun t -> t = s2n_ifh_w4)) (concl th)
      then REWRITE_RULE[v4; VAL_WORD_0; SUB_0; WORD_SUB_0] th else th)) THEN
  SUBGOAL_THEN
   `val(word(MAX (val(hwm:int32)) (4 + LENGTH(body:byte list))):int32) =
    MAX (val hwm) (4 + LENGTH body)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `hwm:int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32; MAX] THEN COND_CASES_TAC THEN
    S2N_IMW_ARITH_FROM [`LENGTH(body:byte list) < 2 EXP 24`];
    ALL_TAC];;

(* ---- the postcondition and the frame
   ------------------------------------- *)

(* the stuffer handshake.io at s': the cursors 0 and the length of the       *)
(* message, the high water mark the larger of the old one and that length    *)
let S2N_IFH_STUFFER_REST_TAC =
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[VAL_WORD_0] THEN
  REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
  REPEAT CONJ_TAC THEN
  TRY(S2N_IMW_ARITH_FROM [`val(hwm:int32) <= val(bsize:int32)`;
                          `4 + LENGTH(body:byte list) <= val(hwm:int32)`]);;


let S2N_IFH_HIO_KEEP_TAC =
  MATCH_MP_TAC S2N_HSL_INT_HIO_KEEP THEN EXISTS_TAC `s:armstate` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if hsl_is_app "s2n_int_hio" th
                        then ACCEPT_TAC th else NO_TAC);;

(* s2n_srv_inv_send_in at s' *)
let S2N_IFH_SENDIN_TAC =
  REWRITE_TAC[S2N_HSL_INV_SPLIT] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    S2N_IFH_STUFFER_REST_TAC;
    S2N_IFH_HIO_KEEP_TAC];;

(* s2n_imw_drvonly at s': the parts that the call keeps (the status of the  *)
(* record is a field of the list keepo; the clause of the wire is vacuous    *)
(* as the message is in flight; the tie of the records written to the        *)
(* message sent has the read cursor 0 at both states)                        *)
let S2N_IFH_DRVONLY_POST_TAC =
  REWRITE_TAC[s2n_imw_drvonly] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`conn:int64`; `tls_g_ri g`; `tls_g_rest g`; `s:armstate`;
                  `s':armstate`] S2N_HSL_KEEPO_PENDING_IN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
                 S2N_HSL_KEEPO_IN_REL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
                 S2N_HSL_KEEPO_POS_OK) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
                 S2N_HSL_KEEPO_IN_STATUS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun th -> if concl th =
      `tls_g_fl g = [EvMsg F (tls_handshake (mt,body))]` then
      REWRITE_TAC[th; NOT_CONS_NIL] else NO_TAC);
    (* the tie of the records written to the part of the message sent: the  *)
    (* read cursor is 0 at both states                                      *)
    FIRST_ASSUM(fun th -> if hsl_is_app "s2n_srv_io_ro" th &&
                               rand(concl th) = `s:armstate`
                          then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[s2n_srv_io_ro; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[VAL_WORD_0]];;

(* the message in flight is what handshake.io holds at s' *)
let S2N_IFH_SENDING_TAC =
  REWRITE_TAC[s2n_srv_io_sending; LET_DEF; LET_END_DEF; S2N_IFH_LEN_HS] THEN
  ASM_REWRITE_TAC[VAL_WORD_0; LE_0; LE_REFL] THEN
  ASM_REWRITE_TAC[];;

let S2N_IFH_IOSTATE_TAC =
  REWRITE_TAC[s2n_srv_io_state] THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th =
      `tls_g_fl g = [EvMsg F (tls_handshake (mt,body))]` then
      REWRITE_TAC[th; NOT_CONS_NIL] else NO_TAC);
    X_GEN_TAC `m:byte list` THEN
    FIRST_ASSUM(fun th -> if concl th =
      `tls_g_fl g = [EvMsg F (tls_handshake (mt,body))]` then
      REWRITE_TAC[th; CONS_11; injectivity "tls_ev"] else NO_TAC) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN S2N_IFH_SENDING_TAC];;

let S2N_IFH_NOCCS_TAC =
  FIRST_ASSUM(fun th -> if concl th =
    `tls_g_fl g = [EvMsg F (tls_handshake (mt,body))]` then
    REWRITE_TAC[th; CONS_11; distinctness "tls_ev"] else NO_TAC);;

let S2N_IFH_FLPOS_TAC =
  REWRITE_TAC[s2n_srv_fl_pos; LET_DEF; LET_END_DEF] THEN
  FIRST_ASSUM(fun th -> if concl th =
   `read (memory :> bytes32 (word_add (conn:int64) (word 2060))) s' = sm`
   then REWRITE_TAC[th] else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if concl th =
   `read (memory :> bytes32 (word_add (conn:int64) (word 2028))) s' = ht`
   then REWRITE_TAC[th] else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if concl th =
   `read (memory :> bytes32 (word_add (conn:int64) (word 2032))) s' = mn`
   then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_THEN(K ALL_TAC) THEN
  CONJ_TAC THENL
   [hsl_with_asm (hsl_is_app "s2n_rel_progress") (fun th -> ACCEPT_TAC th);
    (* D1b-xv: the second clause of s2n_srv_fl_pos, the HelloRetryRequest   *)
    (* without cookie of the message in flight (the antecedent of the lemma) *)
    FIRST_ASSUM(fun fl ->
      if concl fl = `tls_g_fl g = [EvMsg F (tls_handshake (mt,body))]` then
        hsl_with_asm (hsl_is_app "tls_hrr_nocookie") (fun nc ->
          REWRITE_TAC[fl; s2n_srv_fl_nc] THEN ACCEPT_TAC(REWRITE_RULE[fl] nc))
      else NO_TAC)];;

let S2N_IFH_DRV_TAC =
  MATCH_MP_TAC S2N_IMX_SINV_DRV THEN REPEAT CONJ_TAC THENL
   [S2N_IFH_SENDIN_TAC; S2N_IFH_DRVONLY_POST_TAC; S2N_IFH_IOSTATE_TAC;
    S2N_IFH_NOCCS_TAC; S2N_IFH_FLPOS_TAC];;


let S2N_IFH_FRAME_TAC =
  SUBGOAL_THEN `EX (contained (word_add (bdata:int64) (word 1),3))
                   (regions:(int64#num)list)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(word_add (bdata:int64) (word 1),3)`;
                   `(bdata:int64,val(bsize:int32))`;
                   `regions:(int64#num)list`] S2N_HSL_EX_CONTAINED_SUB) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (word_add (conn:int64) (word 1896),12))
                   (regions:(int64#num)list)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(word_add (conn:int64) (word 1896),12)`;
                   `(conn:int64,4280)`; `regions:(int64#num)list`]
                  S2N_HSL_EX_CONTAINED_SUB) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> hsl_is_c_frame th) asl) in
    let c' = rator(rator(concl cth)) in
    let cwin = subst [`(word_sub (stackpointer:int64) (word (sk + n)),sk + n)`,
                      `(word_sub (stackpointer:int64) (word 208),208)`] c' in
    let sub = mk_comb(mk_comb(hsl_subsumed_tm, c'), cwin) in
    let stack_sub_tac =
      REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
      MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
      MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
      REWRITE_TAC[GSYM contained] THEN FIRST_ASSUM ACCEPT_TAC in
    SUBGOAL_THEN sub ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [stack_sub_tac; MATCH_ACCEPT_TAC SUBSUMED_REFL];
      ALL_TAC]) THEN
  W(fun (asl,w) ->
    let fc = rator(rator w) in
    let cth = snd(find (fun (_,th) -> hsl_is_c_frame th) asl) in
    let sub1 = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(concl th)))) = "subsumed"
      with _ -> false) asl) in
    let cwin = rand(concl sub1) in
    let sub2 = mk_comb(mk_comb(hsl_subsumed_tm, cwin), fc) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    SUBGOAL_THEN sub2 (fun sth ->
      ACCEPT_TAC (MATCH_MP S2N_HSL_SUBSUME_APPLY
        (CONJ (MATCH_MP S2N_HSL_SUBSUME_APPLY (CONJ cth sub1)) sth))) THEN
    ALLOC_SUBSUMED_TAC idem);;


(* ---- the lift
   ------------------------------------------------------------ *)

(* the postcondition at the state after the callee *)
let S2N_IFH_AFTER_GOAL_TAC =
  S2N_IFH_AFTER1_TAC THEN S2N_IFH_SUBST_TAC THEN S2N_IFH_AFTER2_TAC THEN
  S2N_IFH_AFTER3_TAC THEN S2N_IFH_AFTER4_TAC THEN S2N_IFH_AFTER5_TAC THEN
  S2N_IFH_POS_TAC THEN S2N_IFH_EV_TAC THEN S2N_IFH_FACTS_S'_TAC THEN
  S2N_IFH_NORM_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    S2N_IFH_DRV_TAC; HSL_KEEPO_CLOSE_TAC; S2N_IFH_FRAME_TAC];;

let S2N_IFH_TAC =
  S2N_IFH_INTRO_TAC THEN HSL_LIFT_TAC s2n_ifh_thm THEN
  CONJ_TAC THENL [S2N_IFH_ANT_GOAL_TAC; S2N_IFH_AFTER_GOAL_TAC];;

let S2N_IMW_FINISH_HEADER = prove(S2N_IMW_FINISH_HEADER_STMT, S2N_IFH_TAC);;
