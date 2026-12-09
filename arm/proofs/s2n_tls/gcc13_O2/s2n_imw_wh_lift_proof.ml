(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE HEADER OF A HANDSHAKE MESSAGE IN THE WRITE ITERATION OF               *)
(* s2n_negotiate_impl: the lift S2N_IMW_WRITE_HEADER of                      *)
(* s2n_negotiate_impl_write_spec.ml (the call of s2n_handshake_write_header  *)
(* on the stuffer handshake.io of the connection).                           *)
(*                                                                           *)
(* The callee starts a handshake message in the stuffer: if the stuffer has  *)
(* no unread bytes and four bytes fit, it writes the type of the message and *)
(* a 3-byte length 0 (the length is set by s2n_handshake_finish_header once  *)
(* the body is there), moves the write cursor to 4 and the high water mark   *)
(* to the larger of itself and 4, and returns 0. It uses its stack frame,    *)
(* the four bytes at the start of the blob, the cursors and the thread-local *)
(* block. The lift states this on the driver invariant:                      *)
(*                                                                           *)
(*  - at the entry the invariant of the drivers (s2n_drv_inv) at a state     *)
(*    with nothing in flight, no handshake bytes pending and a handshake     *)
(*    that is not complete gives the facts of the callee (the lemma          *)
(*    S2N_IMW_CCS_PRE of the change_cipher_spec handler: the empty           *)
(*    handshake.io, the pointer not NULL, at least 17413 bytes of room while *)
(*    the handshake is not complete, the growable flag); the cursors are 0;  *)
(*                                                                           *)
(*  - after the call the rest of the invariant (s2n_hsl_rest) holds again by *)
(*    the blindness lemma S2N_IWH_BLIND (an assumed statement of             *)
(*    s2n_imw_wh_lift_spec.ml: it is the lemma KBLIND_CCS of the spec with   *)
(*    the footprint of the four bytes), the allocator by its frame property, *)
(*    the invariant of the stuffer is recomputed, and the fields that the    *)
(*    contract of a send handler keeps (the nineteen words of s2n_hsl_keepo, *)
(*    the position, the input side) are those of the entry;                  *)
(*                                                                           *)
(*  - the parts of the invariant of the drivers that the invariant inside a  *)
(*    call does not have (s2n_imw_drvonly) follow from the entry and the     *)
(*    equality of the keepo lists (the lemmas S2N_HSL_KEEPO_...); the        *)
(*    records written against the read cursor of handshake.io                *)
(*    (s2n_srv_io_ro) say nothing with nothing in flight;                    *)
(*                                                                           *)
(*  - the frame is the stack window of the callee inside the window of the   *)
(*    statement, the four bytes of the blob, the cursors and the thread-     *)
(*    local block, among the regions of the invariant (the blob lies in a    *)
(*    live block of the heap model, the cursors in the connection).          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_wh_lift_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_write_header_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ccs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_keep.ml";;


(* ---- pure lemmas
   --------------------------------------------------------- *)

(* the room and the no-wrap of the blob of handshake.io from s2n_int_hio *)
let S2N_IWH_HIO_ROOM = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s:armstate).
     s2n_int_hio conn live h ms s /\ ~(tls_nfin ms = 2)
     ==> 17413 <= val(read (memory :> bytes32 (word_add conn (word 1880))) s)
         /\ val(read (memory :> bytes64 (word_add conn (word 1872))) s) +
            val(read (memory :> bytes32 (word_add conn (word 1880))) s) <
            2 EXP 64 /\
         bit 1 (read (memory :> bytes8 (word_add conn (word 1908))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN FIRST [ASM_REWRITE_TAC[] THEN NO_TAC; ASM_MESON_TAC[]]);;

let S2N_IWH_UINT3 = prove
 (`tls_uint 3 0 = [word 0:byte; word 0; word 0]`,
  REWRITE_TAC[tls_uint; ARITH_RULE `3 = SUC 2`; bytelist_of_num] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[REVERSE; APPEND; ARITH_RULE `2 = SUC 1`; ARITH_RULE `1 = SUC 0`;
    bytelist_of_num;
              DIV_0; MOD_0] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[REVERSE; APPEND]);;

(* the parts of the invariant of the drivers that the invariant inside a     *)
(* call does not have, at the entry state                                    *)
let S2N_IWH_DRVONLY_OF_INV = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> s2n_imw_drvonly P cfg conn g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_inv; s2n_drv_core; s2n_drv_mem; s2n_imw_drvonly] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ---- the callee on the stuffer handshake.io, at the entry
   ---------------- *)

(* the theorem of the callee at the stuffer of the connection, at the
   entry state of the lift *)
let s2n_iwh_thm0 =
  SPECL [`word_add conn (word 1872):int64`; `mt:byte`; `bdata:int64`;
         `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
         `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
         `imp "__tls_get_addr":int64`; `imp "memmove":int64`;
         `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
        S2N_HANDSHAKE_WRITE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let s2n_iwh_thm =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] s2n_iwh_thm0);;

let S2N_IWH_INTRO_TAC =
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


let S2N_IWH_CCSPRE_TAC =
  W(fun (asl,w) ->
    let find_c tm = snd(find (fun (_,th) -> concl th = tm) asl) in
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) &&
      rand(concl th) = `s:armstate`) asl) in
    let flnil = find_c `tls_g_fl g = []`
    and hbnil = find_c `tls_g_hb g = []`
    and nfin = find_c `~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)` in
    let th = MATCH_MP S2N_IMW_CCS_PRE
               (end_itlist CONJ [inv; flnil; hbnil; nfin]) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th));;


let S2N_IWH_ROOM_TAC =
  W(fun (asl,w) ->
    let find_c tm = snd(find (fun (_,th) -> concl th = tm) asl) in
    let ih = snd(find (fun (_,th) ->
      has_const_named "s2n_int_hio" (concl th) &&
      rand(concl th) = `s:armstate`) asl) in
    let nfin = find_c `~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)` in
    let th = MATCH_MP S2N_IWH_HIO_ROOM (CONJ ih nfin) in
    let g1 = find_c `read (memory :> bytes64 (word_add conn (word 1872))) s =
      bdata`
    and g2 = find_c `read (memory :> bytes32 (word_add conn (word 1880))) s =
      bsize`
    and g3 = find_c `read (memory :> bytes8 (word_add conn (word 1908))) s =
      fl` in
    MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE [g1; g2; g3] th)));;

let S2N_IWH_RC_TAC =
  W(fun (asl,w) ->
    let find_c tm = snd(find (fun (_,th) -> concl th = tm) asl) in
    let g = find_c `read (memory :> bytes32 (word_add conn (word 1896))) s =
      rc`
    and z = find_c `read (memory :> bytes32 (word_add conn (word 1896))) s =
      word 0` in
    ASSUME_TAC(TRANS (SYM g) z));;


let S2N_IWH_ANT_TAC =
  SUBGOAL_THEN `val (conn:int64) + 4280 <= 2 EXP 64` ASSUME_TAC THENL
   [HSL_NOWRAP_TAC hsl_conn_v; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      HSL_NOVLIST_TAC; HSL_NOVLIST_TAC;
      MATCH_MP_TAC S2N_IMW_NONNULL_OFF THEN CONJ_TAC THENL
       [ASM_ARITH_TAC; ARITH_TAC];
      ASM_REWRITE_TAC[VAL_WORD_0; LE_0];
      ASM_REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      HSL_NOVLIST_TAC; HSL_NOVLIST_TAC];
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;


(* ---- the state after the callee
   ------------------------------------------ *)

(* the blindness of the rest of the invariant to the footprint, at s (from  *)
(* the facts of the invariant inside a call, obtained from the driver form)  *)
let S2N_IWH_BLIND_TAC =
  W(fun (asl,w) ->
    let find_c tm = snd(find (fun (_,th) -> concl th = tm) asl) in
    let have_app name = snd(find (fun (_,th) ->
      has_const_named name (concl th) && rand(concl th) = `s:armstate`) asl) in
    ignore(have_app "s2n_srv_inv_send_in");
    MP_TAC(s2n_imw_spec S2N_IWH_BLIND ["P",imwP; "s",`s:armstate`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(fun th ->
        ASSUME_TAC(REWRITE_RULE[find_c `read (memory :> bytes64 (word_add conn
          (word 1872))) s = bdata`] th))]);;

let S2N_IWH_AFTER1_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  S2N_IWH_CCSPRE_TAC THEN
  S2N_IWH_BLIND_TAC THEN
  HSL_CCS_SEND_PRE_FACTS_TAC THEN
  S2N_IWH_ROOM_TAC THEN S2N_IWH_RC_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (hsl_asm_is `wc:int32 = word 0`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (hsl_asm_is `rc:int32 = word 0`)) THEN
  SUBGOAL_THEN `~(val(bsize:int32) < 1) /\ ~(val(bsize:int32) < 4)`
   (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THENL
   [S2N_IMW_ARITH_FROM [`17413 <= val(bsize:int32)`]; ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th ->
    if has_const_named "COND" (concl th) then
      REWRITE_RULE[VAL_WORD_0; ADD_CLAUSES; WORD_ADD_0;
        ASSUME `~(val(bsize:int32) < 1)`; ASSUME `~(val(bsize:int32) < 4)`;
        ASSUME `~(bdata:int64 = word 0)`] th
    else th);;

(* the footprint of the callee at s' (the stack frame of the callee, the     *)
(* four bytes at the start of the blob, the cursor and the high water mark,  *)
(* the thread-local block)                                                   *)
let s2n_iwh_w' =
  `[word_sub (stackpointer:int64) (word 208),208; bdata:int64,4;
    word_add conn (word 1900),8; tlsb:int64,36]`;;

let S2N_IWH_KEEP_PROOF kth a =
  MP_TAC(SPECL [s2n_iwh_w'; a; `s:armstate`; `s':armstate`] kth) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [HSL_NOVLIST_TAC;
      FIRST_ASSUM(fun th -> if hsl_is_w'_frame th then ACCEPT_TAC th
                            else NO_TAC)];
    DISCH_THEN ACCEPT_TAC];;

let S2N_IWH_AFTER2_TAC =
  (* the frame of the callee as the regions W' *)
  SUBGOAL_THEN
   `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r)
       [word_sub (stackpointer:int64) (word 208),208; bdata:int64,4;
        word_add conn (word 1900),8; tlsb:int64,36])) s s'`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if hsl_is_c_frame th then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_sub (stackpointer:int64) (word 208),208)
              (word_sub stackpointer (word (sk + n)),sk + n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC];
    ALL_TAC];;


let S2N_IWH_AFTER3_TAC =
  SUBGOAL_THEN
   `!a:int64. ALL (nonoverlapping (a,1))
      [word_sub stackpointer (word (sk + n)),sk + n; tlsb:int64,36;
       bdata:int64,4; word_add conn (word 1900),8]
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`
   ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    MP_TAC(SPECL [s2n_iwh_w'; `a:int64`; `s:armstate`; `s':armstate`]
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


let S2N_IWH_AFTER4_TAC =
  (* the bytes and the cursors are in the blocks, which are live *)
  SUBGOAL_THEN `contained (bdata:int64,4) (bdata,val(bsize:int32))`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`bdata:int64`; `0`; `4`; `val(bsize:int32)`]
                 S2N_HSL_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    S2N_IMW_ARITH_FROM [`17413 <= val(bsize:int32)`] THEN NO_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 1900),8) (conn,4280)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (bdata:int64,4))
                   ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN
    EXISTS_TAC `(bdata:int64,val(bsize:int32))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (word_add (conn:int64) (word 1900),8))
                   ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(conn:int64,4280)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (\w. ALL (nonoverlapping w) (regions:(int64#num)list) \/
             EX (contained w) ((live:H->(int64#num)list) h))
        [word_sub (stackpointer:int64) (word (sk + n)),sk + n; tlsb:int64,36;
         bdata:int64,4; word_add conn (word 1900),8]` ASSUME_TAC THENL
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


let S2N_IWH_AFTER5_TAC =
  (* the entry facts of the stuffer in the form of the ghosts *)
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_int_stuffer" th then
    W(fun (asl,_) ->
      let ghs = map snd (filter (fun (_,t) -> hsl_is_read_eq_s t) asl) in
      STRIP_ASSUME_TAC(REWRITE_RULE ghs (hsl_norm_stuffer_rule th)))
    else NO_TAC) THEN
  (* the fields of the stuffer that the callee does not write *)
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s' =
    read (memory :> bytes64 (word_add conn (word 1872))) s` ASSUME_TAC THENL
   [S2N_IWH_KEEP_PROOF hsl_k64 `word_add (conn:int64) (word 1872)`;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_conj(concl th) && hsl_is_app "X0" th &&
                              has_const_named "MAX" (concl th)
                          then STRIP_ASSUME_TAC th else NO_TAC) THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s' =
    read (memory :> bytes32 (word_add conn (word 1880))) s` ASSUME_TAC THENL
   [S2N_IWH_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1880)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1884))) s' =
    read (memory :> bytes32 (word_add conn (word 1884))) s` ASSUME_TAC THENL
   [S2N_IWH_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1884)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1888))) s' =
    read (memory :> bytes8 (word_add conn (word 1888))) s` ASSUME_TAC THENL
   [S2N_IWH_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1888)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1896))) s' =
    read (memory :> bytes32 (word_add conn (word 1896))) s` ASSUME_TAC THENL
   [S2N_IWH_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1896)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s' =
    read (memory :> bytes8 (word_add conn (word 1908))) s` ASSUME_TAC THENL
   [S2N_IWH_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1908)`;
    ALL_TAC] THEN
  HSL_KEEPO_TAC S2N_IWH_KEEP_PROOF;;


(* the kept words of the position at s' *)
let S2N_IWH_POS_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 2028))) s' =
    read (memory :> bytes32 (word_add conn (word 2028))) s` ASSUME_TAC THENL
   [S2N_IWH_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 2028)`; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 2032))) s' =
    read (memory :> bytes32 (word_add conn (word 2032))) s` ASSUME_TAC THENL
   [S2N_IWH_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 2032)`; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 2060))) s' =
    read (memory :> bytes32 (word_add conn (word 2060))) s` ASSUME_TAC THENL
   [S2N_IWH_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 2060)`; ALL_TAC];;

(* nonoverlapping (ea,el) X from a fact contained X Y of the assumptions and *)
(* the disjointness of Y                                                     *)
let S2N_IWH_NOV_CONT_TAC =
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
let S2N_IWH_EV_TAC =
  SUBGOAL_THEN
   `contained (word_add (conn:int64) (word 1900),8) (conn,4280)`
   (K ALL_TAC) THENL [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC;
     ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (ea:int64,el))
      [word_sub (stackpointer:int64) (word 208),208; bdata:int64,4;
       word_add conn (word 1900),8; tlsb:int64,36]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
     [S2N_IWH_NOV_CONT_TAC; S2N_IWH_NOV_CONT_TAC; S2N_IWH_NOV_CONT_TAC;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(ea:int64,el)) s' = ev` ASSUME_TAC THENL
   [MP_TAC(SPECL [s2n_iwh_w'; `ea:int64`; `el:num`; `s:armstate`;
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
let S2N_IWH_FACTS_S'_TAC =
  W(fun (asl,w) ->
    let rest' = snd(find (fun (_,th) ->
      has_const_named "s2n_hsl_rest" (concl th) &&
      rand(concl th) = `s':armstate`) asl) in
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in] rest')) THEN
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) &&
      rand(concl th) = `s:armstate`) asl) in
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_imw_drvonly]
      (MATCH_MP S2N_IWH_DRVONLY_OF_INV inv)));;


(* ---- the postcondition and the frame
   ------------------------------------- *)

let S2N_IWH_STUFFER_REST_TAC =
  SUBGOAL_THEN `val(word 4:int32) = 4` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_WORD_0] THEN
  SUBGOAL_THEN
   `val(word(MAX (val(hwm:int32)) 4):int32) = MAX (val hwm) 4` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `hwm:int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32; MAX] THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN S2N_IMW_ARITH_FROM [`val(hwm:int32) < 2 EXP
      32`];
    ALL_TAC] THEN
  REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[LE_REFL; LE_0] THEN ASM_ARITH_TAC;;


let S2N_IWH_HIO_KEEP_TAC =
  MATCH_MP_TAC S2N_HSL_INT_HIO_KEEP THEN EXISTS_TAC `s:armstate` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if hsl_is_app "s2n_int_hio" th
                        then ACCEPT_TAC th else NO_TAC);;


let S2N_IWH_DRVONLY_POST_TAC =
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
    FIRST_ASSUM ACCEPT_TAC;
    (* nothing is in flight (the ghost has fl = []): both implications of
       s2n_srv_io_ro have a false antecedent *)
    REWRITE_TAC[s2n_srv_io_ro; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL; EQ_SYM_EQ]];;


let S2N_IWH_IOMSG_TAC =
  REWRITE_TAC[s2n_srv_io_msg; LENGTH; ARITH_RULE `SUC 0 = 1`;
              ARITH_RULE `SUC 1 = 2`; ARITH_RULE `SUC 2 = 3`;
              ARITH_RULE `SUC 3 = 4`] THEN
  ASM_REWRITE_TAC[S2N_IWH_UINT3];;


let S2N_IWH_FRAME_TAC =
  SUBGOAL_THEN `EX (contained (bdata:int64,4)) (regions:(int64#num)list)`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(bdata:int64,4)`; `(bdata:int64,val(bsize:int32))`;
                   `regions:(int64#num)list`] S2N_HSL_EX_CONTAINED_SUB) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (word_add (conn:int64) (word 1900),8))
                   (regions:(int64#num)list)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(word_add (conn:int64) (word 1900),8)`;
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

(* the invariant of the stuffer of handshake.io and the keepo words of the
   output stuffer at the state after the callee, with the kept parts *)
let S2N_IWH_SENDIN_TAC =
  REWRITE_TAC[S2N_HSL_INV_SPLIT] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF;
                GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN S2N_IWH_STUFFER_REST_TAC;
    S2N_IWH_HIO_KEEP_TAC];;

let S2N_IWH_HIOOK_TAC =
  REWRITE_TAC[s2n_hsl_hio_ok; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[];;

(* the antecedent of the callee at the entry state *)
let S2N_IWH_ANT_GOAL_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN S2N_IWH_CCSPRE_TAC THEN HSL_CCS_SEND_PRE_FACTS_TAC THEN
  S2N_IWH_ROOM_TAC THEN S2N_IWH_RC_TAC THEN S2N_IWH_ANT_TAC;;

(* the postcondition at the state after the callee *)
let S2N_IWH_AFTER_GOAL_TAC =
  S2N_IWH_AFTER1_TAC THEN S2N_IWH_AFTER2_TAC THEN S2N_IWH_AFTER3_TAC THEN
  S2N_IWH_AFTER4_TAC THEN S2N_IWH_AFTER5_TAC THEN S2N_IWH_POS_TAC THEN
  S2N_IWH_EV_TAC THEN S2N_IWH_FACTS_S'_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    S2N_IWH_SENDIN_TAC; S2N_IWH_DRVONLY_POST_TAC; S2N_IWH_IOMSG_TAC;
    S2N_IWH_HIOOK_TAC; HSL_KEEPO_CLOSE_TAC; S2N_IWH_FRAME_TAC];;

let S2N_IWH_TAC =
  S2N_IWH_INTRO_TAC THEN HSL_LIFT_TAC s2n_iwh_thm THEN
  CONJ_TAC THENL [S2N_IWH_ANT_GOAL_TAC; S2N_IWH_AFTER_GOAL_TAC];;

let S2N_IMW_WRITE_HEADER = prove(S2N_IMW_WRITE_HEADER_STMT, S2N_IWH_TAC);;
