(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PIECE T21 OF s2n_handshake_read_io (S2N_RIO_T21_STMT of               *)
(* s2n_rio_stmts_spec.ml): an alert record (type 21) is in `in`; at the      *)
(* offset 488 the code calls s2n_process_alert_fragment(conn); if that       *)
(* fails (a negative result) it returns -1; otherwise it calls               *)
(* s2n_record_wipe(conn) (offset 604) and returns -1 if that fails and 0     *)
(* if it succeeds.                                                           *)
(*                                                                           *)
(* The simulation calls s2n_process_alert_fragment with the arguments that  *)
(* the fields of the connection give (the premises S2N_RT21_PRE of the spec  *)
(* file; the fields are named by ghosts, the buffers of the wipe by an atom  *)
(* that the simulation keeps, s2n_rt21_snap) and splits its seven outcomes: *)
(*                                                                           *)
(*  - four errors (the length of the alert is not 2, the alert buffer holds *)
(*    2 bytes already, its pointer is NULL, `in` is NULL), and a fatal       *)
(*    alert (the error S2N_ERR_ALERT): the result is -1, the error is not of *)
(*    the type blocked, the heap and the ties of the callbacks' region are   *)
(*    those of the state before (they are kept by a frame of the stack      *)
(*    window, the thread-local block and the connection) and the failed      *)
(*    step is that of rdok: the failed outcome of the read                  *)
(*    (S2N_RT21_FAIL_FIN_TAC);                                              *)
(*  - close_notify (description 0): the callee returns 0 and sets the read   *)
(*    side closed, a state that no statement describes: the bytes read are  *)
(*    an exit class (S2N_RT21_CLOSE of the spec file), the postcondition is *)
(*    the escape disjunct (S2N_RT21_CLOSE_FIN_TAC);                         *)
(*  - an ignored alert (user_canceled after the ServerHello, the version     *)
(*    is 1.3 and the alert behavior is 0): s2n_record_wipe is called; its   *)
(*    result is 0 and the head invariant at the ghost state of the record    *)
(*    follows from S2N_RIO_ALERT_HEAD (S2N_RT21_OK_FIN_TAC).                *)
(*                                                                           *)
(* The frames of the final states are those of the callees, subsumed by the *)
(* frame of the statement (the regions of the connection are inside the      *)
(* block of the connection, a block of the allocator): S2N_RT21_FRAME_TAC.  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_rt_lib.ml";;

let s2n_rt21_contains s k =
  let ls = String.length s and lk = String.length k in
  let rec f i = i + lk <= ls && (String.sub s i lk = k || f (i+1)) in f 0;;

(* ------------------------------------------------------------------------- *)
(* The abstract side: the ghost state after an alert record.               *)
(* ------------------------------------------------------------------------- *)

let S2N_RT21_ADV = prove
 (`!(g:tls_ghost) ty d p k.
     tls_g_fl g = [] /\ k <= LENGTH (tls_g_inp g)
     ==> tls_adv g (s2n_rio_g1 g ty d p k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_adv; s2n_rio_g1; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri;
              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
  ASM_REWRITE_TAC[APPEND_NIL; TLS_IS_PREFIX_REFL] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[TlsRec ty d p]` THEN
    REFL_TAC]);;

let S2N_RT21_G1_FIELDS = prove
 (`!(g:tls_ghost) ty d p k.
     tls_g_ss (s2n_rio_g1 g ty d p k) = tls_g_ss g /\
     tls_g_tr (s2n_rio_g1 g ty d p k) = tls_g_tr g /\
     tls_g_fl (s2n_rio_g1 g ty d p k) = [] /\
     tls_g_ri (s2n_rio_g1 g ty d p k) =
       APPEND (tls_g_ri g) [TlsRec ty d p] /\
     tls_g_ro (s2n_rio_g1 g ty d p k) = tls_g_ro g /\
     tls_g_R (s2n_rio_g1 g ty d p k) =
       APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g)) /\
     tls_g_rest (s2n_rio_g1 g ty d p k) = [] /\
     tls_g_S (s2n_rio_g1 g ty d p k) = tls_g_S g /\
     tls_g_inp (s2n_rio_g1 g ty d p k) =
       SUB_LIST(k,LENGTH (tls_g_inp g) - k) (tls_g_inp g)`,
  REWRITE_TAC[s2n_rio_g1; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
              tls_g_R; tls_g_rest; tls_g_S; tls_g_inp]);;

let S2N_RT21_CCS_OFF = prove
 (`!(ri:tls_rec list) n t d p.
     ~(t = word 20)
     ==> tls_in_ccs_off n (APPEND ri [TlsRec t d p]) = tls_in_ccs_off n ri`,
  LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[APPEND; tls_in_ccs_off] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_CONS_NIL] THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `n:num` THEN X_GEN_TAC `t:byte` THEN X_GEN_TAC `d:byte list` THEN
    X_GEN_TAC `p:bool` THEN DISCH_TAC THEN
    STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
    REWRITE_TAC[APPEND; tls_in_ccs_off] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let S2N_RT21_HB = prove
 (`!g:tls_ghost. tls_hb (tls_g_tr g) (tls_g_ri g) = tls_g_hb g`,
  REWRITE_TAC[tls_g_hb; tls_hb]);;

(* the abstract invariant after a record that carries no handshake data and *)
(* no change_cipher_spec (an alert) that the wire accepts                    *)
let S2N_RT21_INV_ABS = prove
 (`!P cfg (g:tls_ghost) (ty:byte) d p k.
     tls_inv_abs P cfg g /\ tls_g_fl g = [] /\
     ~(ty = word 20) /\ ~(ty = word 22) /\
     s2n_rio_wire P (s2n_rio_g1 g ty d p k)
     ==> tls_inv_abs P cfg (s2n_rio_g1 g ty d p k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_inv_abs P cfg g` THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state`
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `R0:byte list`
      (X_CHOOSE_THEN `hb0:byte list` STRIP_ASSUME_TAC)) ASSUME_TAC)) THEN
  UNDISCH_TAC `s2n_rio_wire P (s2n_rio_g1 g ty d p k)` THEN
  REWRITE_TAC[s2n_rio_wire; S2N_RT21_G1_FIELDS] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun fl_th ->
    if concl fl_th = `tls_g_fl g = []` then
      RULE_ASSUM_TAC(fun th ->
        if concl th = concl fl_th then th
        else REWRITE_RULE[fl_th; APPEND_NIL] th)
    else NO_TAC) THEN
  SUBGOAL_THEN `tls_in_ccs_off 0 (APPEND (tls_g_ri g) [TlsRec ty d p]) =
                tls_in_ccs_off 0 (tls_g_ri g)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RT21_CCS_OFF THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `tls_in_hs (APPEND (tls_g_ri g) [TlsRec ty d p]) =
                tls_in_hs (tls_g_ri g)` ASSUME_TAC THENL
   [REWRITE_TAC[TLS_IN_HS_APPEND] THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[APPEND_NIL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `tls_g_R g` then ALL_TAC
    else NO_TAC) THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view; S2N_RT21_G1_FIELDS] THEN
  EXISTS_TAC `st:tls_server_state` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g))` THEN
    EXISTS_TAC `hb0:byte list` THEN
    ASM_REWRITE_TAC[APPEND_NIL; APPEND];
    REWRITE_TAC[tls_rec_incomplete; LENGTH; ARITH]]);;

let S2N_RT21_PURE = prove
 (`!P cfg (g:tls_ghost) (ty:byte) d p k.
     tls_inv_abs P cfg g /\ tls_srv_reads P cfg g /\ ty = word 21 /\
     0 < k /\ k <= LENGTH (tls_g_inp g) /\
     s2n_rio_wire P (s2n_rio_g1 g ty d p k)
     ==> tls_inv_abs P cfg (s2n_rio_g1 g ty d p k) /\
         tls_head_ok P cfg (s2n_rio_g1 g ty d p k) /\
         tls_cont P cfg g (s2n_rio_g1 g ty d p k) /\
         tls_rd_shape g (s2n_rio_g1 g ty d p k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_VAR_TAC THEN
  SUBGOAL_THEN `tls_g_fl g = []` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_srv_reads P cfg g` THEN REWRITE_TAC[tls_srv_reads] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_inv_abs P cfg (s2n_rio_g1 g (word 21) d p k)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RT21_INV_ABS THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC TLS_RD_SHAPE_HEAD_OK_NOEV THEN
    MAP_EVERY EXISTS_TAC [`g:tls_ghost`; `word 21:byte`; `d:byte list`;
                          `p:bool`] THEN
    ASM_REWRITE_TAC[S2N_RT21_G1_FIELDS] THEN CONV_TAC WORD_REDUCE_CONV;
    REWRITE_TAC[tls_cont] THEN ASM_REWRITE_TAC[S2N_RT21_G1_FIELDS] THEN
    MATCH_MP_TAC S2N_RT21_ADV THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[tls_rd_shape; S2N_RT21_G1_FIELDS] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LENGTH_SUB_LIST] THEN
      REWRITE_TAC[ARITH_RULE `MIN a a = a`] THEN ASM_ARITH_TAC;
      EXISTS_TAC `TlsRec (word 21:byte) d p` THEN
      REWRITE_TAC[tls_rec_evs; APPEND_NIL] THEN
      CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
      REWRITE_TAC[APPEND_NIL]]]);;

(* ------------------------------------------------------------------------- *)
(* The state at the label: a snapshot of the fields that the wipe needs.   *)
(* ------------------------------------------------------------------------- *)

(* a snapshot of fields of the state at the label, that the simulation keeps *)
(* (it does not update an atom of this form)                                 *)
let s2n_rt21_snap = new_definition
 `s2n_rt21_snap (conn:int64) (s:armstate) (hdata:int64) (hhwm:int32)
    (hfl:byte) (idata:int64) (ihwm:int32) (afl:byte) (bfl:byte)
    (brc:int32) (bwc:int32) <=>
    read (memory :> bytes64 (word_add conn (word s2n_connection__header_in)))
      s = hdata /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__header_in__high_water_mark))) s = hhwm /\
    read (memory :> bytes8 (word_add conn
      (word s2n_connection__header_in__alloced))) s = hfl /\
    read (memory :> bytes64 (word_add conn (word s2n_connection__in))) s =
      idata /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__high_water_mark))) s = ihwm /\
    read (memory :> bytes8 (word_add conn
      (word s2n_connection__alert_in__alloced))) s = afl /\
    read (memory :> bytes8 (word_add conn
      (word s2n_connection__buffer_in__alloced))) s = bfl /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__buffer_in__read_cursor))) s = brc /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__buffer_in__write_cursor))) s = bwc`;;

let s2n_rt21_snap_t = parse_term
  (Printf.sprintf "s2n_rt21_snap conn s %s %s %s %s %s %s %s %s %s"
    (s2n_rt21_rd "bytes64" "conn" "s2n_connection__header_in")
    (s2n_rt21_rd "bytes32" "conn" "s2n_connection__header_in__high_water_mark")
    (s2n_rt21_rd "bytes8" "conn" "s2n_connection__header_in__alloced")
    s2n_rt21_ibd
    (s2n_rt21_rd "bytes32" "conn" "s2n_connection__in__high_water_mark")
    (s2n_rt21_rd "bytes8" "conn" "s2n_connection__alert_in__alloced")
    (s2n_rt21_rd "bytes8" "conn" "s2n_connection__buffer_in__alloced")
    (s2n_rt21_rd "bytes32" "conn" "s2n_connection__buffer_in__read_cursor")
    (s2n_rt21_rd "bytes32" "conn" "s2n_connection__buffer_in__write_cursor"));;

let S2N_RT21_SNAP_REFL = prove
 (`!conn s. s2n_rt21_snap conn s
    (read (memory :> bytes64 (word_add conn (word s2n_connection__header_in)))
      s)
    (read (memory :> bytes32 (word_add conn
      (word s2n_connection__header_in__high_water_mark))) s)
    (read (memory :> bytes8 (word_add conn
      (word s2n_connection__header_in__alloced))) s)
    (read (memory :> bytes64 (word_add conn (word s2n_connection__in))) s)
    (read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__high_water_mark))) s)
    (read (memory :> bytes8 (word_add conn
      (word s2n_connection__alert_in__alloced))) s)
    (read (memory :> bytes8 (word_add conn
      (word s2n_connection__buffer_in__alloced))) s)
    (read (memory :> bytes32 (word_add conn
      (word s2n_connection__buffer_in__read_cursor))) s)
    (read (memory :> bytes32 (word_add conn
      (word s2n_connection__buffer_in__write_cursor))) s)`,
  REWRITE_TAC[s2n_rt21_snap]);;

(* ------------------------------------------------------------------------- *)
(* The facts of the spec file added to the precondition, the ghosts.       *)
(* ------------------------------------------------------------------------- *)

let s2n_rt21_inst_by_name vars th =
  let (vs,_) = strip_forall (concl th) in
  SPECL (map (fun v ->
    find (fun w -> fst(dest_var w) = fst(dest_var v) && type_of w = type_of v)
         vars) vs) th;;
let s2n_rt21_lemmas =
  [S2N_RT21_PRE; S2N_RT21_PRE_WIPE; S2N_RT_RDOK_FAIL_FACTS];;
let s2n_rt21_specs =
  map (s2n_rt21_inst_by_name s2n_rt21_vars) s2n_rt21_lemmas;;
let s2n_rt21_xs_all =
  list_mk_conj (map (fun th -> snd(dest_imp(concl th))) s2n_rt21_specs @
                [s2n_rt21_snap_t]);;

let S2N_RT21_ADD_TAC =
  W(fun (asl,w) ->
    let (_,args) = strip_comb w in
    let (sv,prebody) = dest_abs (el 1 args) in
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC (mk_abs(sv, mk_conj(prebody, s2n_rt21_xs_all))) THEN
    CONJ_TAC THENL
     [X_GEN_TAC sv THEN BETA_TAC THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
      FIRST_ASSUM(fun h0 ->
        if concl h0 = s2n_rio_hyps then
          FIRST_ASSUM(fun rd ->
            if has_const_named "s2n_rio_rdok" (concl rd) &&
               not(is_conj (concl rd)) then
              MAP_EVERY (fun th ->
                  STRIP_ASSUME_TAC (try MP th (CONJ h0 rd)
                                    with Failure _ -> MP th rd))
                s2n_rt21_specs
            else NO_TAC)
        else NO_TAC) THEN
      CONJ_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_ACCEPT_TAC S2N_RT21_SNAP_REFL]];
      ALL_TAC]);;

let s2n_rt21_gc n ty w off =
  (n,ty,w ^ " (word_add conn (word " ^ off ^ "))");;
let s2n_rt21_gf n ty w off =
  (n,ty,w ^ " (word_add (cfg0:int64) (word " ^ off ^ "))");;

let s2n_rt21_ghosts = [
  s2n_rt21_gc "cfg0" "int64" "bytes64" "s2n_connection__config";
  s2n_rt21_gc "ibd" "int64" "bytes64" "s2n_connection__in";
  s2n_rt21_gc "irc" "int32" "bytes32" "s2n_connection__in__read_cursor";
  s2n_rt21_gc "iwc" "int32" "bytes32" "s2n_connection__in__write_cursor";
  s2n_rt21_gc "ibsz" "int32" "bytes32" "s2n_connection__in__blob__size";
  ("cfl","byte","bytes8 conn");
  s2n_rt21_gc "mode" "int32" "bytes32" "s2n_connection__mode";
  s2n_rt21_gc "cv" "byte" "bytes8" "s2n_connection__client_protocol_version";
  s2n_rt21_gc "sv" "byte" "bytes8" "s2n_connection__server_protocol_version";
  s2n_rt21_gc "actual" "byte" "bytes8"
    "s2n_connection__actual_protocol_version";
  s2n_rt21_gc "est" "byte" "bytes8"
    "s2n_connection__actual_protocol_version_established";
  s2n_rt21_gc "sidlen" "byte" "bytes8" "s2n_connection__session_id_len";
  s2n_rt21_gc "cov" "byte" "bytes8"
    "s2n_connection__client_cert_auth_type_overridden";
  s2n_rt21_gc "ctype" "int32" "bytes32"
    "s2n_connection__client_cert_auth_type";
  ("lv","byte","bytes8 (word_add (ibd:int64) (word (val (irc:int32))))");
  ("d0","byte",
   "bytes8 (word_add (word_add (ibd:int64) (word (val (irc:int32))))
                     (word 1))");
  s2n_rt21_gc "arc" "int32" "bytes32" "s2n_connection__alert_in__read_cursor";
  s2n_rt21_gc "awc" "int32" "bytes32" "s2n_connection__alert_in__write_cursor";
  s2n_rt21_gc "ahwm" "int32" "bytes32"
    "s2n_connection__alert_in__high_water_mark";
  s2n_rt21_gc "afl" "byte" "bytes8" "s2n_connection__alert_in__alloced";
  ("fflags","byte","bytes8 (cfg0:int64)");
  s2n_rt21_gf "cdel" "int64" "bytes64" "s2n_config__cache_delete";
  s2n_rt21_gf "cdata" "int64" "bytes64" "s2n_config__cache_delete_data";
  s2n_rt21_gf "fov" "byte" "bytes8"
    "s2n_config__client_cert_auth_type_overridden";
  s2n_rt21_gf "ftype" "int32" "bytes32" "s2n_config__client_cert_auth_type";
  s2n_rt21_gf "beh" "int32" "bytes32" "s2n_config__alert_behavior";
  s2n_rt21_gc "hdata" "int64" "bytes64" "s2n_connection__header_in";
  s2n_rt21_gc "hhwm" "int32" "bytes32"
    "s2n_connection__header_in__high_water_mark";
  s2n_rt21_gc "hfl" "byte" "bytes8" "s2n_connection__header_in__alloced";
  s2n_rt21_gc "ihwm" "int32" "bytes32" "s2n_connection__in__high_water_mark";
  s2n_rt21_gc "ifl" "byte" "bytes8" "s2n_connection__in__alloced";
  s2n_rt21_gc "brc" "int32" "bytes32" "s2n_connection__buffer_in__read_cursor";
  s2n_rt21_gc "bwc" "int32" "bytes32"
    "s2n_connection__buffer_in__write_cursor";
  s2n_rt21_gc "bfl" "byte" "bytes8" "s2n_connection__buffer_in__alloced"];;
let S2N_RT21_GHOSTS_TAC =
  EVERY (map (fun (n,ty,rd) ->
    GHOST_INTRO_TAC (parse_term (n ^ ":" ^ ty))
                    (parse_term ("read (memory :> " ^ rd ^ ")")))
   s2n_rt21_ghosts);;

let S2N_RT21_EXPAND_PRE_TAC =
  W(fun (asl,w) ->
    let conn_ne = snd(find (fun (_,th) ->
      concl th = `~(conn = word 0:int64)`) asl) in
    let ths = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_imp c && lhand c = `~(conn = word 0:int64)` then
        [REWRITE_RULE[conn_ne; ALLPAIRS; ALL; PAIRWISE] th;
         REWRITE_RULE[conn_ne; ALLPAIRS; ALL; PAIRWISE;
                      NONOVERLAPPING_CLAUSES] th]
      else failwith "skip") asl in
    MAP_EVERY ASSUME_TAC
      (List.concat (map (List.concat o map CONJUNCTS) ths)));;

let s2n_rt21_empty_th =
  prove(`nonoverlapping (word 0:int64,0) (word pc:int64,846976)`,
        MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ1_TAC THEN REFL_TAC);;

let s2n_rt21_alert_call_args =
  [`conn:int64`; `cfl:byte`; `cfg0:int64`; `mode:int32`; `cv:byte`; `sv:byte`;
   `actual:byte`; `est:byte`; `sidlen:byte`; `cov:byte`; `ctype:int32`;
   `ibd:int64`; `ibsz:int32`; `irc:int32`; `iwc:int32`; `lv:byte`; `d0:byte`;
   `arc:int32`; `awc:int32`; `ahwm:int32`; `afl:byte`; `fflags:byte`;
   `cdel:int64`; `cdata:int64`; `fov:byte`; `ftype:int32`; `beh:int32`;
   `word 0:int64`; `0`; `0`;
   `word_sub (stackpointer:int64) (word (sk + 130832)):int64`; `1`;
   `pc:num`; `read X30 s`; `read SP s`;
   `(imp:string->int64) "__tls_get_addr"`;
   `(imp:string->int64) "memmove"`; `(imp:string->int64) "memset"`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;
let s2n_rt21_wipe_call_args =
  [`conn:int64`; `hdata:int64`; `hhwm:int32`; `hfl:byte`; `ibd:int64`;
   `ihwm:int32`; `ifl:byte`; `brc:int32`; `bwc:int32`; `bfl:byte`; `pc:num`;
   `read X30 s`; `read SP s`; `(imp:string->int64) "__tls_get_addr"`;
   `(imp:string->int64) "memset"`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`];;

(* ------------------------------------------------------------------------- *)
(* Regions: the connection and the buffers are apart from the others.      *)
(* ------------------------------------------------------------------------- *)

(* the connection is apart from every region that the environment keeps      *)
(* apart from the regions of the allocator                                   *)
let S2N_RT21_APART_TAC =
  W(fun (asl,w) ->
    let thms = map snd asl in
    let find_asm p = find (fun th -> p (concl th)) thms in
    let am = find_asm (fun c ->
      try fst(dest_const(fst(strip_comb c))) = "allocator_model"
      with Failure _ -> false) in
    let regions,align,hr,live,alloc,free =
      match snd(strip_comb(concl am)) with
        [a;b;c;d;e;f] -> a,b,c,d,e,f | _ -> failwith "allocator_model" in
    let hr0 = find_asm (fun c ->
      match strip_comb c with
        v,[_;Var("s0",_)] -> v = hr | _ -> false) in
    let h = hd(snd(strip_comb(concl hr0))) in
    let mem_conn = find_asm (fun c ->
      c = mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                          `(conn:int64),4280`),mk_comb(live,h))) in
    let ys = mapfilter (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),y)),r)
          when r = regions -> y
      | _ -> failwith "skip") thms in
    let facts = map (fun y ->
      MP (ISPECL [regions;align;hr;live;alloc;free;h;`s0:armstate`;
                  `conn:int64`;`4280`;y] S2N_RIO_LIVE_APART)
         (CONJ am (CONJ hr0 (CONJ mem_conn
            (find_asm (fun c ->
               c = mk_comb(mk_comb(
                     `ALL:(int64#num->bool)->(int64#num)list->bool`,
                     mk_comb(`nonoverlapping:int64#num->int64#num->bool`,y)),
                   regions))))))) ys in
    MAP_EVERY ASSUME_TAC facts);;

(* ------------------------------------------------------------------------- *)
(* Frames of the final states, the leaves of the outcomes of the alert call.*)
(* ------------------------------------------------------------------------- *)


let S2N_RT21_EX_MEM = prove
 (`!(x:int64#num) (l:(int64#num)list). MEM x l ==> EX (contained x) l`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`;`n:num`] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; EX] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CONTAINED_REFL];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let s2n_rt21_cfail =
  `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29;
               X30; SP] ,,
    MAYCHANGE (MAP (\r. memory :> bytes r) ([]:(int64#num)list)))
   (s:armstate) (s':armstate)`;;

let S2N_RT21_CONT_TRANS = prove
 (`!(a:int64#num) b c. contained a b /\ contained b c ==> contained a c`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[CONTAINED_TRANS]);;

(* a region inside the connection (a block of the connection size) is inside *)
(* every list that has a region that contains the connection                 *)
let S2N_RT21_EX_OFF = prove
 (`!(x:int64) j k n (l:(int64#num)list).
     EX (contained (x,n)) l /\ j + k <= n /\ n < 2 EXP 64
     ==> EX (contained (word_add x (word j),k)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`x:int64`; `j:num`; `k:num`; `n:num`]
               S2N_HSL_CONTAINED_OFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `EX (contained (x:int64,n)) l` THEN
  SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN REPEAT STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC S2N_RT21_CONT_TRANS THEN
    EXISTS_TAC `(x:int64,n:num)` THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_RT21_EX_OFF_C = prove
 (`!j k (l:(int64#num)list).
     EX (contained (conn:int64,4280)) l /\ j + k <= 4280
     ==> EX (contained (word_add conn (word j),k)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC S2N_RT21_EX_OFF THEN
  EXISTS_TAC `4280` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* two regions at numeral offsets from the same base *)
let S2N_RT21_CONTAINED_OFF2 = prove
 (`!(x:int64) j k j' n.
     j' <= j /\ j + k <= j' + n /\ j' + n < 2 EXP 64
     ==> contained (word_add x (word j),k) (word_add x (word j'),n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add (x:int64) (word j) =
                word_add (word_add x (word j')) (word (j - j'))`
    SUBST1_TAC THENL
   [SUBGOAL_THEN `(word j:int64) = word_add (word j') (word (j - j'))`
      SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      CONV_TAC WORD_RULE];
    MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ASM_ARITH_TAC]);;

let S2N_RT21_CONTAINED_OFF2_TAC =
  MATCH_MP_TAC S2N_RT21_CONTAINED_OFF2 THEN
  CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;;

(* a region of a frame is inside a region of a list: a symbolic list (a fact *)
(* of the assumptions, or a region inside the connection) or an explicit one *)
let rec s2n_rt21_disj_tac g =
  (match snd g with
     Comb(Comb(Const("\\/",_),_),_) ->
       (DISJ1_TAC THEN (ALLOC_CONTAINED_TAC ORELSE S2N_RT_CONTAINED_TAC ORELSE
                        S2N_RT21_CONTAINED_OFF2_TAC) THEN
        NO_TAC) ORELSE (DISJ2_TAC THEN s2n_rt21_disj_tac)
   | _ -> ALLOC_CONTAINED_TAC ORELSE S2N_RT_CONTAINED_TAC ORELSE
          S2N_RT21_CONTAINED_OFF2_TAC) g;;

let S2N_RT21_EX_TAC =
  FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
         MATCH_MP_TAC S2N_RT21_EX_OFF_C THEN CONJ_TAC THENL
          [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
         REWRITE_TAC[EX] THEN s2n_rt21_disj_tac];;

let S2N_RT21_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_RT_CONTAINED_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     S2N_RT21_EX_TAC THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_RT21_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_RT21_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_RT21_MONOTONE_TAC idem_th =
  W(fun (asl,w) ->
     let s = rand(rator w) and s' = rand w in
     let tr = snd(find (is_frame_between s s' o snd) asl) in
     MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; S2N_RT21_ALLOC_SUBSUMED_TAC idem_th]);;

let S2N_RT21_SUBSUMED_TAC =
  CONV_TAC(LAND_CONV(REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID])) THEN
  W(fun (asl,w) ->
    S2N_RT21_ALLOC_SUBSUMED_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rand w)));;

(* the frame goal C s s' from the frame assumption between s and s' *)
let S2N_RT21_FRAME_TAC =
  REWRITE_TAC[GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  W(fun (asl,w) ->
    S2N_RT21_MONOTONE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rator(rator w))));;


let S2N_RT21_NONOV_OFF = prove
 (`!j k (y:int64#num).
     nonoverlapping (conn:int64,4280) y /\ j + k <= 4280
     ==> nonoverlapping (word_add conn (word j),k) y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(conn:int64,4280)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN ASM_REWRITE_TAC[]]);;

(* the heap survives a frame with the regions W *)
let S2N_RT21_HEAP_FRAME = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    alloc free (h':H) (W:(int64#num)list) (s:armstate) s'.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\w. ALL (nonoverlapping w) regions \/
              EX (contained w) (live h')) W /\
     heap_repr h' s /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> heap_repr h' s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h':H`; `s:armstate`;
    `s':armstate`; `W:(int64#num)list`] S2N_HSL_HEAP_KEEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int64` THEN DISCH_TAC THEN
    REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC S2N_RT_FRAME_BYTES THEN
    EXISTS_TAC `W:(int64#num)list` THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_RT21_JANT_TAC =
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           DISJ2_TAC THEN MATCH_MP_TAC S2N_RT21_EX_OFF_C THEN CONJ_TAC THENL
            [MATCH_MP_TAC S2N_RT21_EX_MEM THEN FIRST_ASSUM ACCEPT_TAC;
             ARITH_TAC];
           ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
           ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
           MATCH_MP_TAC S2N_RT21_NONOV_OFF THEN CONJ_TAC THENL
            [FIRST [FIRST_ASSUM ACCEPT_TAC;
                    ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
                    FIRST_ASSUM ACCEPT_TAC];
             ARITH_TAC]];;

(* the heap at the state sf from the frame between s0 and sf with regions wt *)
let S2N_RT21_HEAP_TAC wt s0 sf =
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h':H`; wt; s0; sf]
    S2N_RT21_HEAP_FRAME) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21_JANT_TAC;
    DISCH_THEN ACCEPT_TAC];;

let s2n_rt21_walert =
  `[word_sub (stackpointer:int64) (word (sk + 130832)),sk + 130832;
    (tlsb:int64),36; word_add (conn:int64) (word 1736),4;
    word_add conn (word 1808),2; word_add conn (word 1840),13;
    word_add conn (word 1860),8; word_add conn (word 2120),8]`;;
let s2n_rt21_calert sv sv' =
  vsubst [sv,`s:armstate`; sv',`s':armstate`]
   (subst [s2n_rt21_walert,`([]:(int64#num)list)`] s2n_rt21_cfail);;

(* an error exit after the call of s2n_process_alert_fragment: the result is *)
(* -1 and the error is not of the type blocked                               *)
(* the lemma th instantiated with the variables of the proof by name and   *)
(* type, the states s and s' by the given terms                              *)
let s2n_rt21_inst th overrides =
  let (vs,_) = strip_forall (concl th) in
  SPECL (map (fun v ->
    try assoc v overrides with Failure _ ->
    find (fun w -> w = v) (s2n_rt21_vars @ [`s':armstate`])) vs) th;;

(* the failed step of the facts of rdok, with P replaced as in the goal *)
let S2N_RT21_STEP_TAC =
  W(fun (asl,w) ->
    let peq = snd(find (fun (_,th) ->
      let c = concl th in is_eq c && lhs c = `P:tls_prims`) asl) in
    FIRST_ASSUM(fun th ->
      if has_const_named "tls_step" (concl th)
      then ACCEPT_TAC(REWRITE_RULE[peq] th) else NO_TAC));;

let S2N_RT21_FAIL_FIN_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let c_t = last (conjuncts w) in
    let s0 = rand(rator c_t) and sf = rand c_t in
    CONJ_TAC THENL
     [SUBGOAL_THEN (s2n_rt21_calert s0 sf) ASSUME_TAC THENL
       [S2N_RT21_FRAME_TAC; ALL_TAC] THEN
      SUBGOAL_THEN (vsubst [sf,`s:armstate`]
                     `(heap_repr:H->armstate->bool) (h':H) s`) ASSUME_TAC THENL
       [S2N_RT21_HEAP_TAC s2n_rt21_walert s0 sf; ALL_TAC] THEN
      MP_TAC(s2n_rt21_inst S2N_RT21_CFGOK [`s:armstate`,s0; `s':armstate`,sf])
      THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               FIRST_ASSUM(fun th -> MAP_FIRST ACCEPT_TAC (CONJUNCTS th))];
        DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
      DISJ1_TAC THEN CONJ_TAC THENL
       [CONV_TAC WORD_RULE;
        EXISTS_TAC `s2n_rio_gf g k` THEN
        REWRITE_TAC[s2n_drv_rd_post] THEN EXISTS_TAC `h':H` THEN
        ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
        ASM_REWRITE_TAC[s2n_drv_blocked_type; VAL_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV THEN S2N_RT21_STEP_TAC];
      S2N_RT21_FRAME_TAC]);;

(* the record is an alert with the description 0 (close_notify): the bytes   *)
(* are in an exit class of the abstract machine, the claim ends there        *)
let S2N_RT21_CLOSE_FIN_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let c_t = last (conjuncts w) in
    let s0 = rand(rator c_t) and sf = rand c_t in
    let peq = snd(find (fun (_,th) ->
      let c = concl th in is_eq c && lhs c = `P:tls_prims`) asl) in
    let inst = s2n_rt21_inst S2N_RT21_CLOSE
      [`s:armstate`,s0; `s':armstate`,sf] in
    CONJ_TAC THENL
     [DISJ2_TAC THEN DISJ1_TAC THEN REWRITE_TAC[GSYM peq] THEN
      MP_TAC inst THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               FIRST_ASSUM(fun th -> MAP_FIRST ACCEPT_TAC (CONJUNCTS th));
               REWRITE_TAC[s2n_rio_g1; tls_g_inp; tls_g_S] THEN
               FIRST_ASSUM(fun th ->
                 if is_eq(concl th) &&
                    s2n_rt21_contains (string_of_term (concl th))
                      "read (memory :> bytes (io,iol)) "
                 then
                   ACCEPT_TAC(REWRITE_RULE[s2n_rio_gf; tls_g_inp; tls_g_S] th)
                 else NO_TAC);
               W(fun (asl,_) ->
                 let fc c = snd(find (fun (_,th) -> concl th = c) asl) in
                 let dl = MP (fc `val (iwc:int32) - val (irc:int32) = 2 ==>
                                  (d:byte list) = [lv:byte; d0:byte]`)
                             (fc `val (iwc:int32) - val (irc:int32) = 2`) in
                 let d0z = fc `d0 = word 0:byte` in
                 REWRITE_TAC[dl; d0z; LENGTH; EL; HD; TL; ONE] THEN
                 CONV_TAC NUM_REDUCE_CONV THEN NO_TAC)];
        DISCH_THEN ACCEPT_TAC];
      S2N_RT21_FRAME_TAC]);;

(* the implications of the facts whose antecedent is a case fact (the data *)
(* pointer of a buffer is not NULL) become facts                            *)
let S2N_RT21_DISCH_CASES_TAC (cs:term) =
  W(fun (asl,w) ->
    let facts = map snd asl in
    let case_th = find (fun th -> concl th = cs) facts in
    let ths = mapfilter (fun th ->
      let c = concl th in
      if is_imp c && lhand c = cs then MP th case_th else failwith "skip")
      facts in
    MAP_EVERY ASSUME_TAC (List.concat (map CONJUNCTS ths)));;

(* a region inside a live block is apart from what the regions of the      *)
(* allocator are apart from                                                 *)
let S2N_RT21_EX_APART = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    alloc free (h:H) (s:armstate) (w:int64#num) (y:int64#num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ EX (contained w) (live h) /\
     ALL (nonoverlapping y) regions
     ==> nonoverlapping w y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
    `p1:int64`; `p2:num`; `y:int64#num`] S2N_RIO_LIVE_APART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(p1:int64,p2:num)` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN ASM_REWRITE_TAC[]);;

let S2N_RT21_EX_TRANS = prove
 (`!(w:int64#num) (b:int64#num) (l:(int64#num)list).
     contained w b /\ EX (contained b) l ==> EX (contained w) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN
  REPEAT STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC S2N_RT21_CONT_TRANS THEN
    EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* a region inside a live block is inside a region of the allocator *)
let S2N_RT21_EX_REGION = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    alloc free (h:H) (s:armstate) (w:int64#num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ EX (contained w) (live h)
     ==> EX (contained w) regions`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> STRIP_ASSUME_TAC
       (REWRITE_RULE[GSYM EX_MEM; EXISTS_PAIR_THM] th)))) THEN
  MATCH_MP_TAC S2N_RT21_EX_TRANS THEN EXISTS_TAC `(p1:int64,p2:num)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_RIO_LIVE_REGION THEN
  MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `h:H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[]);;

(* the regions of the wipe inside live blocks (the facts EX (contained ..)  *)
(* (live h') of the assumptions) are apart from the regions that the        *)
(* allocator's regions are apart from, and inside a region of the allocator *)
let S2N_RT21_APART2_TAC =
  W(fun (asl,w) ->
    let thms = map snd asl in
    let find_asm p = find (fun th -> p (concl th)) thms in
    let am = find_asm (fun c ->
      try fst(dest_const(fst(strip_comb c))) = "allocator_model"
      with Failure _ -> false) in
    let regions,align,hr,live,alloc,free =
      match snd(strip_comb(concl am)) with
        [a;b;c;d;e;f] -> a,b,c,d,e,f | _ -> failwith "allocator_model" in
    let hr0 = find_asm (fun c ->
      match strip_comb c with
        v,[_;Var("s0",_)] -> v = hr | _ -> false) in
    let h = hd(snd(strip_comb(concl hr0))) in
    let exs = mapfilter (fun th ->
      match concl th with
        Comb(Comb(Const("EX",_),Comb(Const("contained",_),wr)),lv)
          when lv = mk_comb(live,h) -> (wr,th)
      | _ -> failwith "skip") thms in
    let yths = mapfilter (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),y)),r)
          when r = regions -> (y,th)
      | _ -> failwith "skip") thms in
    let apart = List.concat (map (fun (wr,exth) ->
      map (fun (y,yth) ->
        MP (ISPECL [regions;align;hr;live;alloc;free;h;`s0:armstate`;wr;y]
              S2N_RT21_EX_APART)
           (CONJ am (CONJ hr0 (CONJ exth yth)))) yths) exs) in
    let regs = map (fun (wr,exth) ->
      MP (ISPECL [regions;align;hr;live;alloc;free;h;`s0:armstate`;wr]
            S2N_RT21_EX_REGION)
         (CONJ am (CONJ hr0 exth))) exs in
    MAP_EVERY ASSUME_TAC (apart @ regs));;

(* the connection is inside a region of the allocator *)
let S2N_RT21_REGION_TAC =
  SUBGOAL_THEN `EX (contained (conn:int64,4280)) regions` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `h':H`; `s0:armstate`;
      `conn:int64`; `4280`] S2N_RIO_LIVE_REGION) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The leaf of the ignored alert and the outcomes.                         *)
(* ------------------------------------------------------------------------- *)

(* the leaf of the ignored alert (user_canceled after the ServerHello): the  *)
(* wipe of the record and the head invariant                                *)

(* the alert is ignored: its description is 90 and the version is 1.3 *)
let S2N_RT21_IGNORED_TAC =
  SUBGOAL_THEN `~(est = word 0:byte) /\ d0 = word 90:byte`
    STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if has_const_named "s2n_process_alert_fragment_ignored_gcc13_O2"
           (concl th) && not(is_neg(concl th))
      then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[s2n_process_alert_fragment_ignored_gcc13_O2;
                s2n_process_alert_fragment_tls13_gcc13_O2] THEN
    COND_CASES_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[];
      CONV_TAC WORD_REDUCE_CONV];
    ALL_TAC];;

(* the two bytes of the alert record *)
let S2N_RT21_DFACT_TAC =
  SUBGOAL_THEN `val (iwc:int32) - val (irc:int32) = 2 ==>
                (d:byte list) = [lv:byte; d0:byte]` ASSUME_TAC THENL
   [DISCH_TAC THEN
    W(fun (asl,_) ->
      let fc c = snd(find (fun (_,th) -> concl th = c) asl) in
      let th2 = fc `read (memory :> bytelist
          (word_add (ibd:int64) (word (val (irc:int32))),2)) s0 = [lv; d0]` in
      let th3 = fc `read (memory :> bytelist
          (word_add (ibd:int64) (word (val (irc:int32))),
           val (iwc:int32) - val irc)) s0 = (d:byte list)` in
      let cs = fc `val (iwc:int32) - val (irc:int32) = 2` in
      ACCEPT_TAC(TRANS (SYM(REWRITE_RULE[cs] th3)) th2));
    ALL_TAC];;

(* the seven outcomes of the call of s2n_process_alert_fragment *)
let S2N_RT21_POST_SPLIT_TAC =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_cond c && has_const_named "tls_s2n_errno" c = false &&
       s2n_rt21_contains (string_of_term c) "s3" then MP_TAC th
    else NO_TAC) THEN
  REPEAT COND_CASES_TAC;;

(* what the OK leaf needs of rdok: the length of the record read, and the    *)
(* wire accepts the ghost state g1 when the record is accepted               *)
let S2N_RT21_RDOK_PARTS = prove
 (list_mk_forall(s2n_rt21_vars,
    mk_imp(s2n_rt21_rdok,
      parse_term
       "k <= LENGTH (tls_g_inp (g:tls_ghost)) /\\ 0 < k /\\
        (s2n_rio_acc g (ty:byte) (d:byte list)
         ==> s2n_rio_wire P (s2n_rio_g1 g ty d (p:bool) (k:num)))")),
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rio_rdok] THEN STRIP_TAC THEN
  ASM_MESON_TAC[]);;

(* the first part of the OK leaf: the alert is user_canceled and the wire    *)
(* accepts the record, the NULL cases of the buffers are dismissed           *)
let S2N_RT21_OK_PRE_TAC =
  DISCH_THEN STRIP_ASSUME_TAC THEN
  S2N_RT21_IGNORED_TAC THEN
  S2N_RT21_DISCH_CASES_TAC `~(ibd = word 0:int64)` THEN
  S2N_RT21_DISCH_CASES_TAC `~(hdata = word 0:int64)` THEN
  W(fun (asl,_) ->
    let fc c = snd(find (fun (_,th) -> concl th = c) asl) in
    let dfl = MP (fc `val (iwc:int32) - val (irc:int32) = 2 ==>
                      (d:byte list) = [lv:byte; d0:byte]`)
                 (fc `val (iwc:int32) - val (irc:int32) = 2`) in
    let d90 = fc `d0 = word 90:byte` in
    let estne = fc `~(est = word 0:byte)` in
    let sh = MP (fc `~(est = word 0:byte) ==>
                     tls_sent_sh (tls_ev_msgs (tls_g_tr (g:tls_ghost)))`)
                estne in
    SUBGOAL_THEN `s2n_rio_acc g (ty:byte) (d:byte list)` ASSUME_TAC THENL
     [REWRITE_TAC[s2n_rio_acc] THEN DISJ2_TAC THEN DISJ2_TAC THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[dfl; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[dfl; d90; EL; HD; TL; ONE];
        ACCEPT_TAC sh];
      ALL_TAC]);;

(* the call of s2n_record_wipe at the offset 604 *)
let s2n_rt21_wipe_call k =
  ARM_STEPS_TAC S2N_RT_EXEC [k] THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_RT_EXEC,
    S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    s2n_rt21_wipe_call_args (k + 1);;

(* the frame with the regions of the list wt between s0 and sf *)
let s2n_rt21_cframe_w wt s0 sf =
  vsubst [s0,`s:armstate`; sf,`s':armstate`]
   (subst [wt,`([]:(int64#num)list)`] s2n_rt21_cfail);;

(* the final state of the OK leaf: the wipe has returned 0, the head         *)
(* invariant at the ghost state g1 of the record from S2N_RIO_ALERT_HEAD     *)
let S2N_RT21_OK_FIN_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let c_t = last (conjuncts w) in
    let s0 = rand(rator c_t) and sf = rand c_t in
    let fc c = snd(find (fun (_,th) -> concl th = c) asl) in
    let snap = snd(find (fun (_,th) ->
      has_const_named "s2n_rt21_snap" (concl th)) asl) in
    let eqs = CONJUNCTS (REWRITE_RULE[s2n_rt21_snap] snap) in
    let ahw0 = vsubst [s0,`s:armstate`]
      `s2n_rio_ah_w conn stackpointer sk tlsb s` in
    let th1 = REWRITE_CONV[s2n_rio_ah_w] ahw0 in
    let th2 = REWRITE_CONV eqs (rhs(concl th1)) in
    let ahw_th = TRANS th1 th2 in
    let wok = rhs(concl ahw_th) in
    let g1 = `s2n_rio_g1 g (ty:byte) (d:byte list) (p:bool) (k:num)` in
    let peq = snd(find (fun (_,th) ->
      let c = concl th in is_eq c && lhs c = `P:tls_prims`) asl) in
    let regterms = map (fun r -> vsubst [sf,`s:armstate`] r)
      [`read PC s`; `read SP s`; `read X29 s`; `read X30 s`; `read X19 s`;
       `read X20 s`; `read X21 s`; `read X22 s`; `read X23 s`; `read X24 s`;
       `read X25 s`; `read X26 s`; `read X27 s`; `read X28 s`] in
    let regfacts = mapfilter (fun (_,th) ->
      if is_eq(concl th) && mem (lhand(concl th)) regterms then th
      else failwith "skip") asl in
    let rdok = snd(find (fun (_,th) ->
      has_const_named "s2n_rio_rdok" (concl th) &&
      not(is_conj(concl th))) asl) in
    let parts =
      MP (s2n_rt21_inst S2N_RT21_RDOK_PARTS [`s:armstate`,s0]) rdok in
    let acc = fc `s2n_rio_acc g (ty:byte) (d:byte list)` in
    let wire = MP (CONJUNCT2(CONJUNCT2 parts)) acc in
    let pure = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                          `ty:byte`; `d:byte list`; `p:bool`; `k:num`]
                    S2N_RT21_PURE)
      (end_itlist CONJ
        [fc `tls_inv_abs P cfg (g:tls_ghost)`;
         fc `tls_srv_reads P cfg (g:tls_ghost)`;
         fc `ty = word 21:byte`;
         CONJUNCT1(CONJUNCT2 parts);
         CONJUNCT1 parts;
         wire]) in
    CONJ_TAC THENL
     [SUBGOAL_THEN (s2n_rt21_cframe_w wok s0 sf) ASSUME_TAC THENL
       [S2N_RT21_FRAME_TAC; ALL_TAC] THEN
      SUBGOAL_THEN (vsubst [sf,`s:armstate`]
                     `(heap_repr:H->armstate->bool) (h':H) s`) ASSUME_TAC THENL
       [S2N_RT21_HEAP_TAC wok s0 sf; ALL_TAC] THEN
      SUBGOAL_THEN (vsubst [s0,`s:armstate`; sf,`s':armstate`]
                     `s2n_rio_ah_after conn s s'`) ASSUME_TAC THENL
       [REWRITE_TAC[s2n_rio_ah_after] THEN REWRITE_TAC eqs THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MAP_EVERY ASSUME_TAC (CONJUNCTS pure) THEN
      SUBGOAL_THEN (vsubst [sf,`s':armstate`]
        `s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
           (cipv:num->int64->C option) kv P cfg conn recvf sendf rctx sctx io
           iol inpf outpf (live:H->(int64#num)list) (h':H)
           (s2n_rio_g1 g (ty:byte) (d:byte list) (p:bool) (k:num)) s'`)
        ASSUME_TAC THENL
       [MP_TAC(s2n_rt21_inst S2N_RIO_ALERT_HEAD [`s:armstate`,s0;
                                                   `s':armstate`,sf]) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN
          FIRST [FIRST_ASSUM ACCEPT_TAC;
                 FIRST_ASSUM(fun th -> MAP_FIRST ACCEPT_TAC (CONJUNCTS th));
                 REWRITE_TAC[ahw_th] THEN FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN ACCEPT_TAC];
        ALL_TAC] THEN
      DISJ1_TAC THEN REWRITE_TAC[GSYM peq] THEN REWRITE_TAC regfacts THEN
      CONJ_TAC THENL
       [CONV_TAC WORD_RULE;
        EXISTS_TAC g1 THEN REWRITE_TAC[s2n_drv_rd_post] THEN
        EXISTS_TAC `h':H` THEN REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               REWRITE_TAC[s2n_rio_g1; tls_g_inp; tls_g_S] THEN
               FIRST_ASSUM(fun th ->
                 if is_eq(concl th) &&
                    (s2n_rt21_contains (string_of_term (concl th))
                       "inpf (read (memory :> bytes (io,iol)) " ||
                     s2n_rt21_contains (string_of_term (concl th))
                       "outpf (read (memory :> bytes (io,iol)) ") &&
                    rand(rand(lhand(concl th))) = sf
                 then ACCEPT_TAC(REWRITE_RULE[s2n_rio_gf; tls_g_inp;
                                              tls_g_S] th)
                 else NO_TAC);
               DISJ1_TAC THEN REPEAT CONJ_TAC THEN
               FIRST [FIRST_ASSUM ACCEPT_TAC;
                      FIRST_ASSUM(fun th ->
                        MAP_FIRST ACCEPT_TAC (CONJUNCTS th))]]];
      S2N_RT21_FRAME_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_rt21_fleaf =
  DISCH_THEN STRIP_ASSUME_TAC THEN S2N_RUN_TAC (S2N_RT_EXEC,[]) THEN
  S2N_RT21_FAIL_FIN_TAC;;

let s2n_rt21_closeleaf =
  DISCH_THEN STRIP_ASSUME_TAC THEN S2N_RT21_CLOSE_FIN_TAC;;

let s2n_rt21_okleaf =
  S2N_RT21_OK_PRE_TAC THEN
  S2N_RUN_TAC (S2N_RT_EXEC,
    [layout "s2n_handshake_read_io" + 604, s2n_rt21_wipe_call]) THEN
  S2N_RT21_OK_FIN_TAC;;

let S2N_RIO_T21 = prove(S2N_RIO_T21_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MAP_EVERY ASSUME_TAC (CONJUNCTS th))
  THEN S2N_RT_ENV1_TAC THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "tls_get_addr_contract" (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  ASM_CASES_TAC s2n_rt_phi THENL
   [ALL_TAC;
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC `\s:armstate. F` THEN CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
      S2N_RT_RDOK_ASM_TAC S2N_RT_RDOK_FAIL_FACTS THEN
      W(fun (asl,w) ->
        let fc c = snd(find (fun (_,th) -> concl th = c) asl) in
        ACCEPT_TAC (MP (NOT_ELIM (fc (mk_neg s2n_rt_phi)))
                       (CONJ (fc s2n_rt_mem_t) (fc s2n_rt_step_t))));
      MATCH_ACCEPT_TAC S2N_RT_ENSURES_FALSE_PRE]] THEN
  S2N_RT21_ADD_TAC THEN S2N_RT21_GHOSTS_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_RT_STACK_DENORM_TAC THEN
  S2N_RT21_APART_TAC THEN S2N_RT21_APART2_TAC THEN S2N_RT21_REGION_TAC THEN
  S2N_RT21_EXPAND_PRE_TAC THEN ASSUME_TAC s2n_rt21_empty_th THEN
  S2N_RT21_DFACT_TAC THEN
  ARM_STEPS_TAC S2N_RT_EXEC (1--2) THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_RT_EXEC,
    S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    s2n_rt21_alert_call_args 3 THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL];
    S2N_RT21_POST_SPLIT_TAC THENL
     [s2n_rt21_fleaf; s2n_rt21_fleaf; s2n_rt21_fleaf; s2n_rt21_fleaf;
      s2n_rt21_closeleaf; s2n_rt21_okleaf; s2n_rt21_fleaf]]);;
