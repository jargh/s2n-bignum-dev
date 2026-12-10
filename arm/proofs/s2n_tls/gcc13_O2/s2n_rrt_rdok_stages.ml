(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the facts of the proof of    *)
(* the outcome in which the record is complete and the call succeeds         *)
(* (S2N_RRT_RDOK of s2n_rrt_outcomes_spec.ml), derived from the assumptions *)
(* of the goal (the table of facts of s2n_rrt_rdf_common.ml):                *)
(*  - stage M, R: the stream of the callee is that of the ghost state, the   *)
(*    length field of the header, the bytes of the record read (the pending  *)
(*    bytes and the m bytes: tot5 = 5 + val len, the receive is not          *)
(*    buffered), its header fields and fragment;                             *)
(*  - stage C: the mode, the client pointer is one of the two blocks of      *)
(*    crypto parameters, the block of the parse is not NULL, its sequence    *)
(*    number and MAC state are in the regions of W of the blindness lemmas;  *)
(*  - stage P (the cipher is not the null cipher): the parse block is the    *)
(*    secure block, one Finished message is in the trace, the ServerHello is *)
(*    in it, the version is 34, the algorithm, key, IV and sequence number   *)
(*    of the AEAD context are those of the model, and the record that the    *)
(*    callee opened is a protected record of the model (the tie);            *)
(*  - stage K: the heap after the call, the instances of the blindness       *)
(*    lemmas (Kn, Kx, Ka, Kr), the blocks of crypto parameters that the call *)
(*    keeps, the facts of the extra premises S2N_RRT_OK_EXTRA.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdn_common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_ok_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_kb_inst.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_ok_extra_proof.ml";;

(* ===== the facts of the stream and of the length of the record (stage M) *)

let rrt_ok_stage_m () : unit =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  (* the stream of the callee is that of the ghost state *)
  let stream_eq = rrt_rf_stream_eq () in
  rrt_rf_put "stream_eq" stream_eq;
  (* LENGTH of the stream *)
  let len_hb_ub = rrt_pq_prove
    [("a",n "APPEND hb ub = tls_g_rest g");
     ("b",n "LENGTH (tls_g_rest g) = val hwc + ucnt")]
    (rrt_parse "LENGTH hb + LENGTH ub = val hwc + ucnt")
    (REWRITE_TAC[GSYM LENGTH_APPEND] THEN ASM_REWRITE_TAC[]) in
  let inp_eq = rrt_pq_prove
    [("a",eqv "inp"); ("b",eqv "st");
     ("c",n "inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g")]
    (rrt_parse "inp st = tls_g_inp g") (ASM_REWRITE_TAC[]) in
  rrt_rf_put "inp_eq" inp_eq;
  let ge5 = rrt_pq_prove
    [("a",len_hb_ub); ("b",n "m <= LENGTH (inp st)");
     ("c",n "~(val hwc + ucnt + m < 5)")]
    (rrt_parse "5 <= LENGTH (APPEND hb (APPEND ub (inp st)))")
    (REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC) in
  rrt_rf_put "ge5" ge5;
  (* the length field of the header *)
  let len_val = rrt_rf_len_val stream_eq ge5 in
  rrt_rf_put "len_val" len_val;
  ();;

(* the entry state's parts of the invariant K, as a list *)
let rrt_ok_k_entry () : thm list =
  let k = snd(find (fun (_,th) -> rrt_rf_is_app "s2n_mp_K" th) !rrt_rf_asl) in
  rrt_pq_flatc (REWRITE_RULE [S2N_RIO_K_SPLIT; s2n_rio_Kn; s2n_rio_Ka;
                              s2n_rio_Kr; s2n_rio_Kx] k);;

(* the pending bytes are not yet a record (from the abstract invariant) *)

let rrt_ok_incomplete () : thm =
  let n x = rrt_rf_gets x in
  rrt_pq_prove [("a",n "tls_inv_abs P cfg g")]
    (rrt_parse "tls_rec_incomplete (tls_g_rest g)")
    (FIRST_X_ASSUM(X_CHOOSE_THEN `st:tls_server_state` STRIP_ASSUME_TAC o
       REWRITE_RULE[tls_inv_abs; tls_inv_st]) THEN ASM_REWRITE_TAC[]);;

(* the receive is not buffered: the byte recv_buffering of cfg_ok *)

let rrt_ok_nbit21 () : thm =
  let eqv x = rrt_rf_eqv x in
  let ks = rrt_ok_k_entry () in
  let cfgok = rrt_rf_pick "s2n_cfg_ok" ks in
  let cos = rrt_pq_flatc (REWRITE_RULE [s2n_cfg_ok; LET_DEF; LET_END_DEF]
                            cfgok) in
  let nb5 = find (fun th ->
    let c = concl th in
    is_neg c &&
    can (find_term (fun t -> t = `5`)) c &&
    can (find_term (fun t -> t = `word 2:int64`)) c &&
    rrt_pq_has_const "bytes8" c) cos in
  rrt_rf_put "nb5" nb5;
  let cfl_inst = REWRITE_RULE [ARITH_RULE `5 < 8`; ARITH_RULE `16 + 5 = 21`]
    (SPECL [`conn:int64`; `s:armstate`; `5`] S2N_RRT_CFL_BIT) in
  rrt_pq_prove
    [("a",nb5); ("b",eqv "cfl")]
    (rrt_parse "~bit 21 cfl")
    (REWRITE_TAC[eqv "cfl"; cfl_inst] THEN ASM_REWRITE_TAC[]);;

let rrt_ok_stage_m2 () : unit =
  let n x = rrt_rf_gets x in
  let len_val = rrt_rf_th "len_val" in
  let incompl = rrt_ok_incomplete () in
  let rest_lt = MP (SPECL [`tls_g_rest g`; `tls_g_inp g`; `val (len:int16)`]
                       S2N_RRT_REST_LT)
    (CONJ incompl len_val) in
  rrt_rf_put "rest_lt" rest_lt;
  let m_pos = rrt_pq_prove
    [("a",rest_lt); ("b",n "LENGTH (tls_g_rest g) = val hwc + ucnt");
     ("c",n "~(val hwc + ucnt + m < 5 + val len)")]
    (rrt_parse "~(m = 0)") ASM_ARITH_TAC in
  rrt_rf_put "m_pos" m_pos;
  let nbit21 = rrt_ok_nbit21 () in
  rrt_rf_put "nbit21" nbit21;
  let tot5 = rrt_pq_prove
    [("a",n "~bit 21 cfl /\\ ~(m = 0) ==> val hwc + ucnt + m = 5 + val len");
     ("b",nbit21); ("c",m_pos)]
    (rrt_parse "val hwc + ucnt + m = 5 + val len")
    (ASM_MESON_TAC[]) in
  rrt_rf_put "tot5" tot5;
  ();;

(* the bytes of the record: the pending bytes and the m bytes read (stage R) *)

let rrt_ok_r5 = `APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g))`;;

let rrt_ok_stage_r () : unit =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let stream_eq = rrt_rf_th "stream_eq" and inp_eq = rrt_rf_th "inp_eq" in
  let m_le = rrt_pq_prove [("a",n "m <= LENGTH (inp st)"); ("b",inp_eq)]
    (rrt_parse "m <= LENGTH (tls_g_inp g)")
    (REWRITE_TAC[GSYM inp_eq] THEN ASM_REWRITE_TAC[]) in
  rrt_rf_put "m_le" m_le;
  let hyps_rec = rrt_pq_prove
    [("a",m_le); ("b",n "LENGTH (tls_g_rest g) = val hwc + ucnt");
     ("c",rrt_rf_th "tot5"); ("d",rrt_rf_th "len_val")]
    (rrt_parse "m <= LENGTH (tls_g_inp g) /\\ \
                LENGTH (tls_g_rest g) + m = 5 + val len /\\ \
                val len = tls_num [EL 3 (APPEND (tls_g_rest g) \
                                         (tls_g_inp g)); \
                                   EL 4 (APPEND (tls_g_rest g) \
                                         (tls_g_inp g))]")
    (REPEAT CONJ_TAC THEN
     FIRST [ASM_REWRITE_TAC[] THEN NO_TAC; ASM_ARITH_TAC]) in
  let okrec = MP (SPECL [`tls_g_rest g`; `tls_g_inp g`; `m:num`;
                         `val (len:int16)`] S2N_RRT_OK_REC) hyps_rec in
  let fs = rrt_pq_flatc okrec in
  rrt_rf_put "r5_len" (el 0 fs);
  rrt_rf_put "r5_num" (el 1 fs);
  rrt_rf_put "r5_atmost" (el 2 fs);
  rrt_rf_put "r5_rec" (el 3 fs);
  (* the type byte and the stream: the header bytes are those of the record *)
  let r5_el i = rrt_pq_prove
    [("a",stream_eq); ("b",rrt_rf_th "r5_len"); ("c",rrt_rf_th "tot5");
     ("d",n "LENGTH (tls_g_rest g) = val hwc + ucnt"); ("e",m_le)]
    (rrt_parse (Printf.sprintf "EL %d (APPEND (tls_g_rest g) \
        (SUB_LIST (0,m) (tls_g_inp g))) = \
        EL %d (APPEND hb (APPEND ub (inp st)))" i i))
    (REWRITE_TAC[stream_eq] THEN MATCH_MP_TAC S2N_RRS_EL_PREFIX THEN
     ASM_ARITH_TAC) in
  rrt_rf_put "r5_el0" (r5_el 0);
  let t_eq = rrt_pq_prove
    [("a",eqv "t"); ("b",rrt_rf_th "ge5"); ("c",rrt_rf_th "r5_el0")]
    (rrt_parse "t = EL 0 (APPEND (tls_g_rest g) \
                         (SUB_LIST (0,m) (tls_g_inp g)))")
    (ASM_REWRITE_TAC[]) in
  rrt_rf_put "t_eq" t_eq;
  ();;

(* ===== the cases of the cipher: the facts of the open relation (stage C) *)

let rrt_ok_nullc = `c = word (pc + 1017784):int64`;;

let rrt_ok_open_facts (nullc:bool) (case:thm) : thm list =
  let op = snd(find (fun (_,th) ->
    rrt_pq_has_const "s2n_read_full_record_open_gcc13_O2" (concl th) &&
    not (is_disj (concl th))) !rrt_rf_asl) in
  rrt_pq_flatc (REWRITE_RULE [s2n_read_full_record_open_gcc13_O2;
      if nullc then EQT_INTRO case else EQF_INTRO case; COND_CLAUSES] op);;

(* the header fields and the fragment of the stream are those of the record *)

let rrt_ok_stage_r2 () : unit =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let stream_eq = rrt_rf_th "stream_eq" and m_le = rrt_rf_th "m_le" in
  let r5_el i = rrt_pq_prove
    [("a",stream_eq); ("b",rrt_rf_th "r5_len"); ("c",rrt_rf_th "tot5");
     ("d",n "LENGTH (tls_g_rest g) = val hwc + ucnt"); ("e",m_le)]
    (rrt_parse (Printf.sprintf "EL %d (APPEND (tls_g_rest g) \
        (SUB_LIST (0,m) (tls_g_inp g))) = \
        EL %d (APPEND hb (APPEND ub (inp st)))" i i))
    (REWRITE_TAC[stream_eq] THEN MATCH_MP_TAC S2N_RRS_EL_PREFIX THEN
     ASM_ARITH_TAC) in
  rrt_rf_put "r5_el1" (r5_el 1); rrt_rf_put "r5_el2" (r5_el 2);
  let v_eq = rrt_pq_prove
    [("a",eqv "v"); ("b",rrt_rf_th "ge5"); ("c",rrt_rf_th "r5_el1");
     ("d",rrt_rf_th "r5_el2")]
    (rrt_parse "v = word (tls_num [EL 1 (APPEND (tls_g_rest g) \
                         (SUB_LIST (0,m) (tls_g_inp g))); \
                         EL 2 (APPEND (tls_g_rest g) \
                         (SUB_LIST (0,m) (tls_g_inp g)))])")
    (ASM_REWRITE_TAC[]) in
  rrt_rf_put "v_eq" v_eq;
  (* the fragment: the same bytes in the stream and in the record *)
  let r5_pre = rrt_pq_prove
    [("a",stream_eq); ("b",rrt_rf_th "tot5");
     ("c",n "LENGTH (tls_g_rest g) = val hwc + ucnt")]
    (rrt_parse "SUB_LIST (5,val len) (APPEND hb (APPEND ub (inp st))) = \
                SUB_LIST (5,val len) (APPEND (tls_g_rest g) \
                                      (SUB_LIST (0,m) (tls_g_inp g)))")
    (REWRITE_TAC[stream_eq] THEN
     SUBGOAL_THEN
      `APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g)) =
       SUB_LIST (0,LENGTH (tls_g_rest g) + m)
                (APPEND (tls_g_rest g) (tls_g_inp g))` SUBST1_TAC THENL
      [REWRITE_TAC[S2N_RRT_PREFIX_STREAM]; ALL_TAC] THEN
     CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_RRT_SUBLIST_PREFIX THEN
     ASM_ARITH_TAC) in
  rrt_rf_put "ct_eq" r5_pre;
  let ct_len = rrt_pq_prove
    [("a",stream_eq); ("b",rrt_rf_th "tot5"); ("c",m_le);
     ("d",n "LENGTH (tls_g_rest g) = val hwc + ucnt")]
    (rrt_parse "LENGTH (SUB_LIST (5,val len) \
                  (APPEND hb (APPEND ub (inp st)))) = val len")
    (MATCH_MP_TAC S2N_RRT_LEN_SUBLIST THEN REWRITE_TAC[stream_eq] THEN
     REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC) in
  rrt_rf_put "ct_len" ct_len;
  (* the record as bytes: its header and its fragment *)
  let rec_eq = rrt_pq_prove
    [("a",rrt_rf_th "t_eq"); ("b",v_eq); ("c",r5_pre);
     ("d",rrt_rf_th "r5_rec")]
    (rrt_parse "tls_record (t,v,SUB_LIST (5,val len) \
                              (APPEND hb (APPEND ub (inp st)))) = \
                APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g))")
    (ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
     FIRST_ASSUM ACCEPT_TAC) in
  rrt_rf_put "rec_eq" rec_eq;
  ();;

(* ===== the protected record: the facts of the head at the secure block === *)
(* (stage P: the cipher is not the null cipher)                              *)

let rrt_ok_c0 = `tls_ms_suite (tls_ev_msgs (tls_g_tr (g:tls_ghost)))`;;

let rrt_ok_stage_p (case:thm) : unit =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let ks = rrt_ok_k_entry () in
  let opf = rrt_ok_open_facts false case in
  let t23 = el 1 opf in
  (* the mode of the connection *)
  let fields = rrt_pq_flatc (REWRITE_RULE [s2n_srv_fields_in; LET_DEF;
                 LET_END_DEF] (rrt_rf_pick "s2n_srv_fields_in" ks)) in
  let mode0 = rrt_pq_prove [("a",el 0 fields); ("b",eqv "mode")]
    (rrt_parse "mode = word 0") (ASM_REWRITE_TAC[]) in
  rrt_rf_put "mode0" mode0;
  (* the parameters of the parse: the client's block *)
  let p_cp = rrt_pq_prove
    [("a",n "s2n_record_parse_params_gcc13_O2 apv t hc mode ip cp spp = p");
     ("b",t23); ("c",mode0)]
    (rrt_parse "p = cp")
    (FIRST_X_ASSUM(fun th ->
       if rrt_pq_has_const "s2n_record_parse_params_gcc13_O2" (concl th)
       then MP_TAC th else NO_TAC) THEN
     REWRITE_TAC[s2n_record_parse_params_gcc13_O2] THEN
     ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
     DISCH_THEN(ACCEPT_TAC o SYM)) in
  rrt_rf_put "p_cp" p_cp;
  (* the address of the AEAD context and of the implicit IV and sequence *)
  let wn = [S2N_RRT_WORD_NEST] in
  let key_eq = rrt_pq_prove
    [("a",n "s2n_record_parse_peer_gcc13_O2 mode p 8 24 = key");
     ("b",mode0)]
    (rrt_parse "key = word_add p (word 8)")
    (FIRST_X_ASSUM(fun th ->
       if rrt_pq_has_const "s2n_record_parse_peer_gcc13_O2" (concl th)
       then MP_TAC th else NO_TAC) THEN
     REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
     CONV_TAC WORD_REDUCE_CONV THEN DISCH_THEN(ACCEPT_TAC o SYM)) in
  let actx_eq = rrt_pq_prove
    [("a",eqv "actx"); ("b",key_eq)]
    (rrt_parse "actx = read (memory :> bytes64 (word_add p (word 16))) s")
    (ASM_REWRITE_TAC wn THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REWRITE_TAC[]) in
  rrt_rf_put "actx_eq" actx_eq;
  ();;

(* the protected record: the secure block, the state of the key schedule, *)
(* the key, the IV and the sequence number                                *)

let rrt_ok_aead_ini = rrt_parse
  "aeadv (read (memory :> bytes (ka,kl)) s) \
     (read (memory :> bytes64 (word_add (read (memory :> bytes64 \
        (word_add conn (word 168))) s) (word 16))) s) = SOME (0,[])";;

let rrt_ok_stage_p2 (case:thm) : unit =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let ks = rrt_ok_k_entry () in
  let aead_fs = rrt_pq_flatc (REWRITE_RULE [s2n_int_aead; LET_DEF; LET_END_DEF]
                  (rrt_rf_pick "s2n_int_aead" ks)) in
  let aead_ini = find (fun th -> concl th = rrt_ok_aead_ini) aead_fs in
  (* the contract of the AEAD open: the object of the context *)
  let a147 = rrt_pq_flatc (MP (n "~(c = word (pc + 1017784)) ==> \
      s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga opf \
      tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\\ bit 2 flg /\\ \
      ~bit 0 flg /\\ aeadv am actx = SOME (a,k) /\\ ~(a = 0)") case) in
  let aead_at = el 3 a147 and a_nz = el 4 a147 in
  (* the parse parameters are not the initial ones *)
  let a_nz2 = rrt_pq_prove [("a",a_nz)] (rrt_parse "~(0 = a)")
    ASM_ARITH_TAC in
  let p_ne_ini = rrt_pq_prove
    [("a",aead_ini); ("c",a_nz2); ("d",eqv "am");
     ("e",rrt_rf_th "actx_eq"); ("f",eqv "ip")]
    (rrt_parse "~(p = ip)")
    (DISCH_TAC THEN MP_TAC aead_at THEN
     ASM_REWRITE_TAC[eqv "am"; rrt_rf_th "actx_eq"; injectivity "option";
                     PAIR_EQ]) in
  rrt_rf_put "p_ne_ini" p_ne_ini;
  ();;

let rrt_ok_stage_p3 (case:thm) : unit =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let ks = rrt_ok_k_entry () in
  let nfin_t = `tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost)))` in
  let mr = rrt_pq_flatc (REWRITE_RULE [s2n_rio_misc_rest; LET_DEF; LET_END_DEF]
             (rrt_rf_pick "s2n_rio_misc_rest" ks)) in
  let misc3 = find (fun th ->
    can (find_term (fun t -> t = `576`)) (concl th) &&
    can (find_term (fun t -> t = `1 <= tls_nfin (tls_ev_msgs
                                 (tls_g_tr (g:tls_ghost)))`)) (concl th)) mr in
  rrt_rf_put "misc3" misc3;
  let p_sec = rrt_pq_prove
    [("m3",misc3); ("cp",eqv "cp"); ("pcp",rrt_rf_th "p_cp");
     ("pni",rrt_rf_th "p_ne_ini"); ("ip",eqv "ip")]
    (rrt_parse "1 <= tls_nfin (tls_ev_msgs (tls_g_tr g)) /\\ \
                p = read (memory :> bytes64 (word_add conn (word 176))) s")
    (ASM_CASES_TAC (rrt_parse "1 <= tls_nfin (tls_ev_msgs (tls_g_tr g))") THEN
     ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]) in
  rrt_rf_put "p_sec" p_sec;
  ();;

let rrt_ok_stage_p4 (case:thm) : unit =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let ks = rrt_ok_k_entry () in
  let ms_t = `tls_ev_msgs (tls_g_tr (g:tls_ghost))` in
  let nfin_t = `tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost)))` in
  let p_sec = rrt_rf_th "p_sec" in
  (* nfin = 1: at most 2 (the view), not 2 (the server reads) *)
  let le2 = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
                   S2N_RRT_NFIN_G)
              (CONJ (n "tls_inv_abs P cfg g") (n "tls_g_fl g = []")) in
  let ne2 = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
                   TLS_SRV_READS_NFIN) (n "tls_srv_reads P cfg g") in
  let nfin1 = rrt_pq_prove
    [("a",le2); ("b",ne2); ("c",CONJUNCT1 p_sec)]
    (rrt_parse "tls_nfin (tls_ev_msgs (tls_g_tr g)) = 1") ASM_ARITH_TAC in
  rrt_rf_put "nfin1" nfin1;
  (* the ServerHello is in the trace: the extract secret type *)
  let secrets = rrt_pq_prove
    [("a",rrt_rf_pick "s2n_drv_secrets" ks); ("b",nfin1)]
    (rrt_parse "s2n_int_secrets P conn (tls_g_ss g) \
                (tls_ev_msgs (tls_g_tr g)) s")
    (FIRST_X_ASSUM(fun th ->
       if rrt_rf_is_app "s2n_drv_secrets" th
       then MP_TAC(REWRITE_RULE[s2n_drv_secrets; LET_DEF; LET_END_DEF] th)
       else NO_TAC) THEN
     STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
     FIRST_X_ASSUM(fun th ->
       if concl th = `tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = 2`
       then MP_TAC th else NO_TAC) THEN
     ASM_REWRITE_TAC[] THEN ARITH_TAC) in
  let sh = MP (SPECL [`P:tls_prims`; `conn:int64`; `tls_g_ss g`; ms_t;
                      `s:armstate`] S2N_RRT_SENT_SH_OF_NFIN)
             (CONJ secrets nfin1) in
  rrt_rf_put "sent_sh" sh;
  (* the protocol version of the connection *)
  let fields = rrt_pq_flatc (REWRITE_RULE [s2n_srv_fields_in; LET_DEF;
                 LET_END_DEF] (rrt_rf_pick "s2n_srv_fields_in" ks)) in
  let apv_fact = find (fun th ->
    is_imp(concl th) && lhand(concl th) = `tls_sent_sh (tls_ev_msgs
                          (tls_g_tr (g:tls_ghost)))`) fields in
  let apv34 = rrt_pq_prove
    [("a",MP apv_fact sh); ("b",eqv "apv")]
    (rrt_parse "apv = word 34") (ASM_REWRITE_TAC[]) in
  rrt_rf_put "apv34" apv34;
  ();;

(* the addresses of the IV, the sequence number and the MAC state of the    *)
(* record parse in the block p (the mode is 0: the client's side)           *)

let rrt_ok_peer_eq (nm:string) (cl:string) (sv:string) (k:int) : thm =
  let n x = rrt_rf_gets x in
  rrt_pq_prove
    [("a",n (Printf.sprintf "s2n_record_parse_peer_gcc13_O2 mode p %s %s = %s"
                cl sv nm)); ("b",rrt_rf_th "mode0")]
    (rrt_parse (Printf.sprintf "%s = word_add p (word %d)" nm k))
    (FIRST_X_ASSUM(fun th ->
       if rrt_pq_has_const "s2n_record_parse_peer_gcc13_O2" (concl th)
       then MP_TAC th else NO_TAC) THEN
     REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
     CONV_TAC WORD_REDUCE_CONV THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let rrt_ok_stage_peers () : unit =
  rrt_rf_put "ivp_eq" (rrt_ok_peer_eq "ivp" "904" "920" 904);
  rrt_rf_put "seqp_eq" (rrt_ok_peer_eq "seqp" "936" "944" 936);
  rrt_rf_put "mac_eq" (rrt_ok_peer_eq "mac" "40" "472" 40);;

let rrt_ok_stage_p5 (case:thm) : unit =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let ks = rrt_ok_k_entry () in
  let p_sec = rrt_rf_th "p_sec" and nfin1 = rrt_rf_th "nfin1" in
  ignore p_sec; ignore nfin1;
  (* the algorithm and the key of the AEAD context *)
  let aead_fs = rrt_pq_flatc (REWRITE_RULE [s2n_int_aead; LET_DEF; LET_END_DEF]
                  (rrt_rf_pick "s2n_int_aead" ks)) in
  let f13 = find (fun th -> is_imp(concl th) &&
    lhand(concl th) = `tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = 1` &&
    can (find_term (fun t -> t = `tls_c_hs_secret`)) (concl th)) aead_fs in
  let a147 = rrt_pq_flatc (MP (n "~(c = word (pc + 1017784)) ==> \
      s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga opf \
      tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\\ bit 2 flg /\\ \
      ~bit 0 flg /\\ aeadv am actx = SOME (a,k) /\\ ~(a = 0)") case) in
  let aead_at = el 3 a147 in
  let ak = rrt_pq_prove
    [("f13",MP f13 nfin1); ("am",eqv "am"); ("ax",rrt_rf_th "actx_eq");
     ("ps",CONJUNCT2 p_sec)]
    (rrt_parse "a = tls_suite_aead (tls_ms_suite (tls_ev_msgs \
                                       (tls_g_tr g))) /\\ \
       k = tls_traffic_key (tls_p_H P) (tls_ms_suite (tls_ev_msgs \
                                       (tls_g_tr g))) \
           (tls_c_hs_secret (tls_p_H P) (tls_ms_suite (tls_ev_msgs \
                                       (tls_g_tr g))) \
              (tls_g_ss g) (tls_sh_prefix (tls_ev_msgs (tls_g_tr g))))")
    (MP_TAC aead_at THEN
     ASM_REWRITE_TAC[eqv "am"; rrt_rf_th "actx_eq"; injectivity "option";
                     PAIR_EQ] THEN
     MESON_TAC[]) in
  rrt_rf_put "ak" ak;
  ();;

let rrt_ok_stage_p6 (case:thm) : unit =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let ks = rrt_ok_k_entry () in
  let p_sec = rrt_rf_th "p_sec" and nfin1 = rrt_rf_th "nfin1" in
  let rr = rrt_pq_flatc (REWRITE_RULE [s2n_rel_rec; LET_DEF; LET_END_DEF]
             (rrt_rf_pick "s2n_rel_rec" ks)) in
  let rr1 = find (fun th -> is_imp(concl th) &&
    lhand(concl th) = `tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = 1`)
    rr in
  let rr1s = rrt_pq_flatc (MP rr1 nfin1) in
  let civ = find (fun th -> can (find_term (fun t -> t = `904`)) (concl th))
              rr1s in
  let cseq = find (fun th -> can (find_term (fun t -> t = `936`)) (concl th))
               rr1s in
  let ivb_eq = rrt_pq_prove
    [("a",eqv "ivb"); ("b",rrt_rf_th "ivp_eq"); ("c",CONJUNCT2 p_sec);
     ("d",civ)]
    (rrt_parse "ivb = tls_c_hs_iv P (tls_ms_suite (tls_ev_msgs (tls_g_tr g))) \
                (tls_g_ss g) (tls_sh_prefix (tls_ev_msgs (tls_g_tr g)))")
    (ASM_REWRITE_TAC[]) in
  rrt_rf_put "ivb_eq" ivb_eq;
  let seq_eq = rrt_pq_prove
    [("a",eqv "seq"); ("b",rrt_rf_th "seqp_eq"); ("c",CONJUNCT2 p_sec);
     ("d",cseq)]
    (rrt_parse "seq = tls_uint 8 (LENGTH (FILTER tls_rec_prot (tls_g_ri g)))")
    (ASM_REWRITE_TAC[]) in
  rrt_rf_put "seq_eq" seq_eq;
  let x2 = rrt_rf_th "x2" in
  let num_seq = rrt_pq_prove
    [("a",seq_eq); ("x2",x2)]
    (rrt_parse "tls_num seq = s2n_rio_nprot (tls_g_ri g)")
    (ASM_REWRITE_TAC[GSYM S2N_RRT_NPROT_FILTER] THEN
     REWRITE_TAC[S2N_RRT_NPROT_FILTER] THEN
     MATCH_MP_TAC S2N_RRT_NUM_UINT8 THEN ASM_REWRITE_TAC[]) in
  rrt_rf_put "num_seq" num_seq;
  ();;

(* the facts of the unpadding of the plaintext of the protected record (the *)
(* inner type and content), from the result of the callee                   *)

let rrt_ok_unpad_goal = rrt_parse
 "?cn ty np. tls_unpad 0 (REVERSE (pt:byte list)) = SOME (cn,ty,np) /\\ \
    ~(2 EXP 14 < LENGTH cn) /\\ \
    read (memory :> bytes8 rt) s' = ty /\\ \
    read (memory :> bytes32 (word_add conn (word 1736))) s' = word 0 /\\ \
    read (memory :> bytes32 (word_add conn (word 1740))) s' = \
      word (LENGTH cn) /\\ \
    read (memory :> bytelist (word_add bd (word off),LENGTH cn)) s' = cn";;

let rrt_ok_unpad () : thm =
  let a0 = snd(find (fun (_,th) -> rrt_pq_has_const "tls_unpad" (concl th) &&
                                   is_cond(concl th)) !rrt_rf_asl) in
  let a38 = rrt_rf_gets "read X0 s' = word 0" in
  let x0_ne = rrt_pq_prove [("a",a38)]
    (rrt_parse "~(read X0 s' = word 4294967295)")
    (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV) in
  let t23 = el 1 (rrt_ok_open_facts false
    (ASSUME `~(c = word (pc + 1017784):int64)`)) in
  rrt_pq_prove [("apv",rrt_rf_th "apv34"); ("t23",t23); ("x0",x0_ne)]
    rrt_ok_unpad_goal
    (MP_TAC a0 THEN ASM_REWRITE_TAC[] THEN
     COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
     COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `cn:byte list` (X_CHOOSE_THEN `ty:byte`
       (X_CHOOSE_THEN `np:num` STRIP_ASSUME_TAC))) THEN
     MAP_EVERY EXISTS_TAC [`cn:byte list`; `ty:byte`; `np:num`] THEN
     POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
     TRY(STRIP_TAC THEN ASM_REWRITE_TAC[]));;

(* the tie of the protected record: tls_unprotect of the bytes read *)

let rrt_ok_tie_p (case:thm) (unp:thm list) : thm =
  let n x = rrt_rf_gets x in
  let a34 = snd(find (fun (_,th) ->
    rrt_pq_has_const "s2n_read_full_record_open_gcc13_O2" (concl th) &&
    not (is_disj (concl th))) !rrt_rf_asl) in
  let args = snd(strip_comb(concl a34)) in
  let ct = el 5 args and a = el 8 args and k = el 9 args
  and opn = el 17 args and ptv = el 21 args and ivb = el 6 args
  and seq = el 7 args and t = el 2 args and v = el 3 args
  and len = el 4 args in
  let opf = rrt_ok_open_facts false case in
  let unpad_eq = el 0 unp in
  let cn = hd(snd(strip_comb(rand(rand(concl unpad_eq))))) in
  ignore cn;
  let hyps_t =
    mk_conj(`(t:byte) = word 23`,
     mk_conj(`(v:int16) = word 0x303`,
      mk_conj(`val (len:int16) = LENGTH (ct:byte list)`,
       mk_conj(`LENGTH (ct:byte list) <= 0x4100`,
        mk_conj(`T`,`T`)))))
  in ignore hyps_t;
  let ct_len = rrt_rf_th "ct_len" in
  let h1 = el 1 opf and h2 = el 2 opf in
  let h3 = SYM ct_len in
  let h4 = rrt_pq_prove [("a",ct_len); ("b",el 3 opf)]
    (mk_binop `(<=):num->num->bool` (mk_icomb(`LENGTH:byte list->num`,ct))
              `0x4100`) ASM_ARITH_TAC in
  let h5 = el 7 opf in
  let h6 = unpad_eq in
  let hs = end_itlist CONJ [h1; h2; h3; h4; h5; h6] in
  let (cnv,tyv,npv) =
    (match rand(concl unpad_eq) with
       Comb(Const("SOME",_),tup) ->
         (match tup with
            Comb(Comb(Const(",",_),c),Comb(Comb(Const(",",_),t),n)) -> (c,t,n)
          | _ -> failwith "tie_p: tuple")
     | _ -> failwith "tie_p: some") in
  let inst = SPECL [opn; a; k; ivb; seq; t; v; len; ct; ptv; cnv; tyv; npv]
               S2N_RRT_UNPROT_OF in
  MP inst hs;;

let rrt_ok_unprotect_goal (tyv:term) (cnv:term) : term =
  vsubst [tyv,`ty:byte`; cnv,`cn:byte list`]
   (rrt_parse "tls_unprotect (tls_p_OPEN P) \
      (tls_suite_aead (tls_ms_suite (tls_ev_msgs (tls_g_tr g)))) \
      (tls_c_hs_key P (tls_ms_suite (tls_ev_msgs (tls_g_tr g))) (tls_g_ss g) \
         (tls_sh_prefix (tls_ev_msgs (tls_g_tr g)))) \
      (tls_c_hs_iv P (tls_ms_suite (tls_ev_msgs (tls_g_tr g))) (tls_g_ss g) \
         (tls_sh_prefix (tls_ev_msgs (tls_g_tr g)))) \
      (s2n_rio_nprot (tls_g_ri g)) \
      (APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g))) ty cn");;

let rrt_ok_popen () : thm =
  let pdef = find (fun th -> is_eq(concl th) && lhs(concl th) = `P:tls_prims`)
               (rrt_pq_flatc (rrt_rf_th "hy")) in
  rrt_pq_prove [("a",pdef)] (rrt_parse "tls_p_OPEN P = OPEN")
    (ASM_REWRITE_TAC[s2n_prims_of; tls_p_OPEN]);;

let rrt_ok_unprotect (tie:thm) (cnv:term) (tyv:term) : thm =
  let popen = rrt_ok_popen () in
  let ak = rrt_rf_th "ak" in
  let [ak1;ak2] = CONJUNCTS ak in
  let inst' = REWRITE_RULE
    [SYM popen; ak1; ak2; GSYM tls_c_hs_key; rrt_rf_th "ivb_eq";
     rrt_rf_th "num_seq"; rrt_rf_th "rec_eq"] tie in
  let goal = rrt_ok_unprotect_goal tyv cnv in
  rrt_pq_prove [] goal (MP_TAC inst' THEN REWRITE_TAC[tls_c_hs_key]);;

(* ===== the heap after the call, and the instances of the blindness ===== *)
(* lemmas (stage K)                                                        *)

(* the facts of the case bdata = word 0 (the callee allocated the block of *)
(* buffer_in: the heap is h1) or not (the heap is h)                       *)

let rrt_ok_hp (bz:bool) : term =
  let n x = rrt_rf_gets x in
  let hp = if bz then `h1:H` else `h:H` in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let ph0 = rrt_rf_get rrt_ph0 in
  let ph0' = rrt_pq_flatc
    (REWRITE_RULE [if bz then EQT_INTRO case else EQF_INTRO case] ph0) in
  let hrepr2 = el 0 ph0' in
  rrt_rf_carved hp hrepr2;
  let mono =
    if bz then
      rrt_pq_prove [("a",REWRITE_RULE [rrt_rf_eqv "live2"] (el 1 ph0'))]
        `!x. MEM x (s2n_hsee_carves_live (live:H->(int64#num)list)
                     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H))
             ==> MEM x (s2n_hsee_carves_live live
                     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h1:H))`
        (ASM_REWRITE_TAC[MEM] THEN MESON_TAC[])
    else
      rrt_pq_prove []
        `!x. MEM x (s2n_hsee_carves_live (live:H->(int64#num)list)
                     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H))
             ==> MEM x (s2n_hsee_carves_live live
                     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H))`
        (MESON_TAC[]) in
  rrt_rf_put "carved_mono" mono;
  rrt_rf_live_mono hp mono;
  let goal = el 13 rrt_kbf_bfh in
  rrt_rf_put "livekept"
    (let th0 = CONV_RULE (DEPTH_CONV BETA_CONV)
         (REWRITE_RULE [rrt_rf_eqv "cont"; rrt_rf_eqv "live2";
                        rrt_rf_def "bdata"; rrt_rf_eqv "ball"]
            (rrt_rf_get (rrt_parse
               "ALL (\\blk. read (memory :> bytes blk) s' = cont blk) \
                (FILTER (\\b. ~(b = bdata,val ball)) (live2 h))"))) in
     EQ_MP (ALPHA (concl th0) goal) th0);
  hp;;

(* the fields of the ghost state after the record (witnesses ty d p k)     *)

let rrt_ok_g1 (ty:term) (d:term) (p:term) (k:term) : term =
  list_mk_comb(`s2n_rio_g1`,[`g:tls_ghost`; ty; d; p; k]);;

let rrt_ok_g1_facts (g1:term) (ty:term) (d:term) (p:term) (k:term) : unit =
  let fs = rrt_pq_flatc (SPECL [`g:tls_ghost`; ty; d; p; k]
                           S2N_RRT_G1_FIELDS) in
  List.iter (fun th -> rrt_rf_put "g1" th) fs;
  let fl_tie = TRANS (el 2 fs) (SYM (rrt_rf_gets "tls_g_fl g = []")) in
  rrt_rf_put "g1_fl_tie" fl_tie;;

(* the premises of a blindness lemma instance: the table, the assumptions   *)
(* and the facts jfacts of the last conjunct                                *)

let rec rrt_ok_pc (jfn:term -> thm) (p:term) : thm =
  try rrt_rf_fnd p with Failure _ ->
  try jfn p with Failure _ ->
  if is_conj p then CONJ (rrt_ok_pc jfn (lhand p)) (rrt_ok_pc jfn (rand p))
  else if is_eq p && lhs p = rhs p then REFL (lhs p)
  else failwith ("rrt_ok_pc: " ^ string_of_term p);;

(* a blindness lemma instance at the ghost state gk and the heap hp, with   *)
(* the extra variable hb of KBLIND_X; jfn proves the premises that are not  *)
(* in the table (the antecedent of the state s')                            *)

let rrt_ok_kapply (lem:thm) (gk:term) (hp:term) (jfn:term -> thm) : thm =
  let (vs,_) = strip_forall (concl lem) in
  let args = map (fun v ->
    match fst(dest_var v) with
      "g'" -> gk | "h'" -> hp | "hb" -> `tls_g_hb g`
    | "cfgp" | "p" | "seqp" | "mac" -> rrt_t2v (fst(dest_var v))
    | _ -> v) vs in
  let inst = SPECL args lem in
  let (ante,_) = dest_imp (concl inst) in
  MP inst (rrt_ok_pc jfn ante);;

let S2N_RRT_NONNULL = prove
 (`!(p:int64). nonoverlapping (p,952) (word 0,1) ==> ~(p = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`word 0:int64`; `word 0:int64`; `952`]
               S2N_RRS_CONT_NOT_NOV) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`word 0:int64`; `0`; `1`; `952`] S2N_HSL_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_MESON_TAC[NONOVERLAPPING_SYM]);;

(* the facts common to the two ciphers: the mode, the client pointer is one *)
(* of the two blocks, the parameters block is not NULL, its sequence number *)
(* and MAC state are in the regions of crypto parameters of W               *)

let rrt_ok_stage_c () : unit =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let ks = rrt_ok_k_entry () in
  let fields = rrt_pq_flatc (REWRITE_RULE [s2n_srv_fields_in; LET_DEF;
                 LET_END_DEF] (rrt_rf_pick "s2n_srv_fields_in" ks)) in
  let mode0 = rrt_pq_prove [("a",el 0 fields); ("b",eqv "mode")]
    (rrt_parse "mode = word 0") (ASM_REWRITE_TAC[]) in
  rrt_rf_put "mode0" mode0;
  let mr = rrt_pq_flatc (REWRITE_RULE [s2n_rio_misc_rest; LET_DEF; LET_END_DEF]
             (rrt_rf_pick "s2n_rio_misc_rest" ks)) in
  let misc3 = find (fun th ->
    can (find_term (fun t -> t = `576`)) (concl th) &&
    can (find_term (fun t -> t = `1 <= tls_nfin (tls_ev_msgs
                                 (tls_g_tr (g:tls_ghost)))`)) (concl th)) mr in
  rrt_rf_put "misc3" misc3;
  let cp_disj = rrt_pq_prove [("a",eqv "cp"); ("m3",misc3)]
    (rrt_parse "cp = read (memory :> bytes64 (word_add conn \
                  (word 168))) s \\/ \
                cp = read (memory :> bytes64 (word_add conn \
                  (word 176))) s")
    (ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]) in
  rrt_rf_put "cp_disj" cp_disj;
  let p_nn = MP (SPEC (rrt_t2v "p") S2N_RRT_NONNULL)
    (n "nonoverlapping (p,952) (word 0,1)") in
  rrt_rf_put "p_nn" p_nn;
  let wcp_prem = rrt_parse
    "mode = word 0 /\\ \
     ip = read (memory :> bytes64 (word_add conn (word 168))) s /\\ \
     (cp = read (memory :> bytes64 (word_add conn (word 168))) s \\/ \
      cp = read (memory :> bytes64 (word_add conn (word 176))) s) /\\ \
     ~(p = word 0) /\\ \
     p = s2n_record_parse_params_gcc13_O2 apv t hc mode ip cp spp /\\ \
     seqp = s2n_record_parse_peer_gcc13_O2 mode p 936 944 /\\ \
     mac = s2n_record_parse_peer_gcc13_O2 mode p 40 472" in
  let wcp = MP (SPECL [`conn:int64`; `s:armstate`; rrt_t2v "mode";
                       rrt_t2v "apv"; rrt_t2v "t"; rrt_t2v "hc";
                       rrt_t2v "ip"; rrt_t2v "cp"; rrt_t2v "spp";
                       rrt_t2v "p"; rrt_t2v "seqp"; rrt_t2v "mac"]
                      S2N_RRT_WCP_OF)
    (rrt_rf_pc wcp_prem) in
  rrt_rf_put "wcp_seq" (CONJUNCT1 wcp);
  rrt_rf_put "wcp_mac" (CONJUNCT2 wcp);
  rrt_ok_stage_peers ();
  ();;

(* the facts about the owned blocks of buffer_in and in at the state after *)
(* the call (the antecedent of S2N_RIO_KBLIND_X)                          *)

(* F1: the alloced bit of buffer_in is that of before (the callee sets the   *)
(* bit 2 of the flags byte)                                                  *)

let rrt_ok_kx_f1 () : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  rrt_pq_prove
    [("a",n "read (memory :> bytes8 (word_add conn (word 1708))) s' = \
             word_or bfl (word 4)"); ("b",eqv "bfl")]
    (rrt_parse "(bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) \
                  s') <=> \
                 bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) \
                  s))")
    (ASM_REWRITE_TAC[S2N_RRT_BIT0_OR4]);;

(* F2: the block of buffer_in is unchanged, or the callee allocated it (it  *)
(* has the block of 16384 bytes, live in the new heap and apart from the    *)
(* live blocks of the old one)                                              *)

let rrt_ok_kx_f2 (bz:bool) : thm =
  let n x = rrt_rf_gets x in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let ph0' = rrt_pq_flatc
    (REWRITE_RULE [if bz then EQT_INTRO case else EQF_INTRO case]
                  (rrt_rf_get rrt_ph0)) in
  (* the block of buffer_in *)
  let bdef = rrt_rf_def "bdata" in
  (
    if bz then begin
      let c5 = rrt_pq_prove [("a",n "~(bdata = word 0 /\\ pb = word 0)");
                             ("b",case)] `~(pb:int64 = word 0)`
               (ASM_MESON_TAC[]) in
      let hr = rrt_rf_th "hrepr" in
      let envf () = rrt_pq_flatc (rrt_rf_th "envf") in
      let nb = MP (SPECL [`regions:(int64#num)list`; `align:num`;
          `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
          `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
          `h1:H`; `pb:int64`; `conn:int64`; `cfgp:int64`; `p:int64`]
          S2N_RRS_NEWBLOCK)
        (end_itlist CONJ
          [el 3 (envf()); hr;
           n "s2n_hsee_carves_ok [conn,4280; cfgp,552; p,952]";
           MATCH_MP S2N_RRS_ZERO_APART (el 1 (envf()));
           el 4 (envf());
           rrt_rf_th "mem_conn"; rrt_rf_th "mem_cfgp"; rrt_rf_th "mem_p";
           REWRITE_RULE [rrt_rf_eqv "regions2"; rrt_rf_eqv "heap_repr2";
                         rrt_rf_eqv "live2"]
             (n "allocator_model regions2 align heap_repr2 live2 alloc free");
           n "alloc h 16384 = pb,h1"; c5]) in
      let mem_pb = rrt_pq_prove
        [("e",REWRITE_RULE [rrt_rf_eqv "live2"] (el 1 ph0'))]
        `MEM (pb:int64,16384) ((live:H->(int64#num)list) (h1:H))`
        (SUBGOAL_THEN `MEM (pb:int64,16384) (s2n_hsee_carves_live
            (live:H->(int64#num)list) [conn:int64,4280; cfgp:int64,552;
            p:int64,952] (h1:H))` MP_TAC THENL
          [ASM_REWRITE_TAC[MEM]; REWRITE_TAC[S2N_HSEE_CARVES_LIVE] THEN
           MESON_TAC[]]) in
      rrt_rf_put "c5" c5; rrt_rf_put "nb" nb; rrt_rf_put "mem_pb" mem_pb;
      let all_nov = rrt_pq_prove [("nb",CONJUNCT2 nb)]
        `ALL (\q:int64#num. nonoverlapping (pb:int64,16384) q)
             ((live:H->(int64#num)list) (h:H))`
        (UNDISCH_TAC `ALL (\q:int64#num. ~(FST q = pb:int64) /\
                          nonoverlapping (pb,16384) q)
                      ((live:H->(int64#num)list) (h:H))` THEN
         MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
         GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
      let case_r = TRANS (SYM bdef) case in
      let disj2 = rrt_pq_prove
        [("c5",c5); ("mem",mem_pb); ("nov",all_nov); ("case",case_r);
         ("a",el 2 ph0'); ("b",el 3 ph0')]
        (rrt_parse "((read (memory :> bytes64 (word_add conn (word 1672))) s' \
                      = read (memory :> bytes64 (word_add conn (word 1672))) \
                        s /\\ \
                      read (memory :> bytes32 (word_add conn (word 1680))) s' \
                      = read (memory :> bytes32 (word_add conn (word 1680))) \
                        s) \\/ \
                     (read (memory :> bytes64 (word_add conn (word 1672))) s \
                      = word 0 /\\ \
                      ~(read (memory :> bytes64 (word_add conn (word 1672))) \
                        s' = word 0) /\\ \
                      MEM (read (memory :> bytes64 \
                           (word_add conn (word 1672))) s', \
                           val(read (memory :> bytes32 \
                           (word_add conn (word 1680))) s')) (live h1) /\\ \
                      ALL (\\q:int64#num. nonoverlapping \
                          (read (memory :> bytes64 (word_add conn \
                           (word 1672))) s', \
                           val(read (memory :> bytes32 \
                           (word_add conn (word 1680))) s')) q) (live h)))")
        (DISJ2_TAC THEN ASM_REWRITE_TAC[rrs_val16384]) in
      disj2
    end else begin
      let d1 = rrt_pq_prove
        [("c",case); ("a",el 1 ph0'); ("b",el 2 ph0');
         ("d",rrt_rf_def "bdata"); ("e",rrt_rf_def "bsize")]
        (rrt_parse "((read (memory :> bytes64 (word_add conn (word 1672))) s' \
                      = read (memory :> bytes64 (word_add conn (word 1672))) \
                        s /\\ \
                      read (memory :> bytes32 (word_add conn (word 1680))) s' \
                      = read (memory :> bytes32 (word_add conn (word 1680))) \
                        s) \\/ \
                     (read (memory :> bytes64 (word_add conn (word 1672))) s \
                      = word 0 /\\ \
                      ~(read (memory :> bytes64 (word_add conn (word 1672))) \
                        s' = word 0) /\\ \
                      MEM (read (memory :> bytes64 \
                           (word_add conn (word 1672))) s', \
                           val(read (memory :> bytes32 \
                           (word_add conn (word 1680))) s')) (live h) /\\ \
                      ALL (\\q:int64#num. nonoverlapping \
                          (read (memory :> bytes64 (word_add conn \
                           (word 1672))) s', \
                           val(read (memory :> bytes32 \
                           (word_add conn (word 1680))) s')) q) (live h)))")
        (DISJ1_TAC THEN ASM_REWRITE_TAC[]) in
      d1
    end);;

(* F3: the stuffer in is a view (its flags byte has no bit 0) or is kept    *)

let rrt_ok_kx_f3 (a12:thm) (nbit:thm) : thm =
  rrt_pq_prove [("a",a12); ("b",nbit)]
    (rrt_parse "(~bit 0 (read (memory :> bytes8 (word_add conn (word 1748))) \
                  s') \\/ \
                 (bit 0 (read (memory :> bytes8 (word_add conn (word 1748))) \
                  s) /\\ \
                  read (memory :> bytes64 (word_add conn (word 1712))) s' = \
                  read (memory :> bytes64 (word_add conn (word 1712))) s /\\ \
                  read (memory :> bytes32 (word_add conn (word 1720))) s' = \
                  read (memory :> bytes32 (word_add conn (word 1720))) s))")
    (DISJ1_TAC THEN ASM_REWRITE_TAC[]);;

let rrt_ok_kx_facts_g (bz:bool) (a12:thm) (nbit:thm) : thm list =
  [rrt_ok_kx_f1 (); rrt_ok_kx_f2 bz; rrt_ok_kx_f3 a12 nbit];;

let rrt_ok_kx_facts (bz:bool) : thm list =
  rrt_ok_kx_facts_g bz
    (rrt_rf_gets "read (memory :> bytes8 (word_add conn (word 1748))) s' = \
                  word 4") S2N_RRT_NBIT0_4;;

(* the bytes of handshake.io at the state before (the head: no event in    *)
(* flight)                                                                 *)

let rrt_ok_hs_in () : unit =
  let n x = rrt_rf_gets x in
  let io = n "s2n_srv_io_state conn (tls_g_fl g) (tls_g_hb g) s" in
  let hs = rrt_pq_prove [("a",io); ("b",n "tls_g_fl g = []")]
    (rrt_parse "s2n_srv_hs_in conn (tls_g_hb g) s")
    (FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[s2n_srv_io_state] o
       check (fun th -> rrt_pq_has_const "s2n_srv_io_state" (concl th))) THEN
     ASM_REWRITE_TAC[] THEN MESON_TAC[]) in
  rrt_rf_put "hs_in_s" hs;;

let rrt_ok_kx (bz:bool) (gk:term) (hp:term) : thm =
  rrt_ok_hs_in ();
  let js = rrt_ok_kx_facts bz in
  rrt_ok_kapply S2N_RRT_KX20 gk hp
    (fun p -> find (fun th -> aconv (concl th) p) js);;

(* the ties of the decoders of AWS-LC's region, from the environment       *)

let rrt_ok_ties () : thm =
  let hs = rrt_pq_flatc (REWRITE_RULE [s2n_srv_env_hyp; s2n_srv_env_lib;
             s2n_lib_prims] (rrt_rf_th "hy")) in
  find (fun th -> rrt_rf_is_app "s2n_lib_ties" th) hs;;

(* the three facts of S2N_RRT_OK_EXTRA at the state of the call *)

(* the facts of the entry state that the fragment has room and that the     *)
(* view of in is at the offset 5, from the invariant (D1b-xiv: s2n_srv_in_  *)
(* rel has irc = 0 and brc = 5 + iwc for a complete header, s2n_int_bufs    *)
(* has the size 16384 for a block) and the exit class X11                    *)

let rrt_ok_head_parts () : thm list =
  let head = rrt_rf_get
    (parse_term "s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv \
       (cipv:num->int64->C option) kv P cfg conn recvf sendf rctx sctx io \
       iol inpf outpf (live:H->(int64#num)list) (h:H) (g:tls_ghost) \
       (s:armstate)") in
  rrt_pq_flatc (MP (fst(EQ_IMP_RULE (SPEC_ALL S2N_MP_HEAD_SPLIT))) head);;

let rrt_ok_x4b () : thm =
  let eqv x = rrt_rf_eqv x in
  let hpts = rrt_ok_head_parts () in
  let rev_eqs = map (fun x -> SYM (eqv x))
                  ["hwc"; "brc"; "iw"; "ir"; "idata"] in
  let inrel = rrt_pq_flatc
    (REWRITE_RULE rev_eqs
       (CONV_RULE (rrs_bh_pred_conv [s2n_srv_in_rel])
          (find (fun th -> rrt_rf_is_app "s2n_srv_in_rel" th) hpts))) in
  let pick tm = find (fun th -> aconv (concl th) tm) inrel in
  let i1 = pick (rrt_parse "~(idata = word 0) /\\ val hwc = 5 ==> \
                            val brc = 5 + val iw") in
  let i5 = pick (rrt_parse "val hwc = 5 ==> ~(idata = word 0) /\\ \
                            val ir = 0") in
  rrt_pq_prove [("i1",i1); ("i5",i5)]
    (rrt_parse "val hwc = 5 ==> val brc - (val iw - val ir) = 5")
    (DISCH_THEN(fun h5 ->
       let c = MP i5 h5 in
       let b = MP i1 (CONJ (CONJUNCT1 c) h5) in
       MP_TAC b THEN MP_TAC (CONJUNCT2 c) THEN ARITH_TAC));;

let rrt_ok_x4a () : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let hpts = rrt_ok_head_parts () in
  let rev_eqs = [SYM (rrt_rf_def "bdata"); SYM (rrt_rf_def "bsize")] in
  let bl = rrt_pq_flatc
    (REWRITE_RULE rev_eqs
       (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
          (REWRITE_RULE [s2n_int_bufs; s2n_int_stuffer; ALL; LET_DEF;
                         LET_END_DEF; S2N_RRT_WORD_NEST]
             (find (fun th -> rrt_rf_is_app "s2n_int_bufs" th) hpts)))) in
  let bsz16 = find (fun th -> aconv (concl th)
    (rrt_parse "~(bdata = word 0) ==> val bsize = 16384")) bl in
  let stream_eq = rrt_rf_stream_eq () in
  let x11 = n "~(s2n_rio_cond_x11 g)" in
  let x11u = REWRITE_RULE [GSYM stream_eq]
    (REWRITE_RULE [s2n_rio_cond_x11; s2n_rio_stream; DE_MORGAN_THM; NOT_LE;
                   tls_rec_cap] x11) in
  let len_le = rrt_pq_prove [("x",x11u); ("len",eqv "len")]
    (rrt_parse "5 + val len <= 16384")
    (REWRITE_TAC[eqv "len"] THEN COND_CASES_TAC THENL
      [REWRITE_TAC[S2N_RRT_VAL_U16] THEN
       FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o
         check (fun th -> is_disj(concl th))) THEN ASM_ARITH_TAC;
       REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC]) in
  let bs1 = rrt_pq_prove [("b",bsz16); ("d",eqv "bsize1")]
    (rrt_parse "val bsize1 = 16384")
    (REWRITE_TAC[eqv "bsize1"] THEN COND_CASES_TAC THENL
      [REWRITE_TAC[rrs_val16384]; ASM_MESON_TAC[]]) in
  rrt_pq_prove [("a",len_le); ("b",bs1)]
    (rrt_parse "5 + val len <= val bsize1") ASM_ARITH_TAC;;

(* the fact of S2N_RRT_OK_EXTRA at the instance of the state, and the facts  *)
(* that the invariant gives (the number of the protected records read: from  *)
(* the absence of the exit class X14; the other, x3, is derived when the     *)
(* null cipher needs it: s2n_rrt_rdok_ka.ml)                                 *)

let rrt_ok_x2 () : thm =
  let n x = rrt_rf_gets x in
  MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
            S2N_RRT_NPROT_OF_NOT_X14)
     (end_itlist CONJ
        [n "tls_srv_reads P cfg g"; n "tls_inv_abs P cfg g";
         n "tls_g_S g = tls_g_wire P g";
         n "~(tls_x14 P cfg (tls_g_R g) (tls_g_S g))"]);;

(* the facts of the extra premises in the table: x1 (S2N_RRT_OK_EXTRA), x5   *)
(* (S2N_RRT_OK_NOPROT of D1b-xv: a record opened with a cipher other than    *)
(* the null cipher has a Finished message in the trace, which the third part *)
(* of s2n_int_misc, s2n_int_noprot, needs at the state after the record),    *)
(* x2, x4a and x4b                                                           *)

let rrt_ok_extra () : unit =
  let vs = fst(strip_forall S2N_RRT_OK_EXTRA_STMT) in
  let inst = SPECL vs S2N_RRT_OK_EXTRA in
  let (ante,_) = dest_imp (concl inst) in
  let th = MP inst (rrt_rf_pc ante) in
  rrt_rf_put "x1" th;
  let vs5 = fst(strip_forall S2N_RRT_OK_NOPROT_STMT) in
  let inst5 = SPECL vs5 S2N_RRT_OK_NOPROT in
  let (ante5,_) = dest_imp (concl inst5) in
  rrt_rf_put "x5" (MP inst5 (rrt_rf_pc ante5));
  rrt_rf_put "x2" (rrt_ok_x2 ());
  rrt_rf_put "x4a" (rrt_ok_x4a ());
  rrt_rf_put "x4b" (rrt_ok_x4b ());;

(* the block of buffer_in is not a block of 952 bytes: the size of its      *)
(* allocation is 0 (no block) or at least 16384                             *)

let rrt_ok_ball_ne () : unit =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let blobs = snd(find (fun (_,th) -> rrt_rf_is_app "s2n_int_blobs" th)
                       !rrt_rf_asl) in
  let bl = rrt_pq_flatc (REWRITE_RULE [s2n_int_blobs; ALL; LET_DEF;
                                       LET_END_DEF] blobs) in
  let big = find (fun th -> can (find_term (fun t -> t = `16384`)) (concl th))
              bl in
  let big' = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
               (REWRITE_RULE [S2N_RRT_WORD_NEST] big) in
  let ne = rrt_pq_prove
    [("big",big');
     ("a",n "~(bdata = word 0) ==> MEM (bdata,val ball) (live2 h) /\\ \
             val bsize <= val ball /\\ val bdata + val bsize < 2 EXP 64 /\\ \
             5 <= val bsize /\\ val len <= val bsize");
     ("b",n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
             ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5 /\\ val len <= 16384");
     ("c",eqv "bdata"); ("d",eqv "bsize")]
    (rrt_parse "~(952 = val ball)")
    (ASM_CASES_TAC `bdata:int64 = word 0` THENL
      [SUBGOAL_THEN `ball:int32 = word 0` ASSUME_TAC THENL
        [ASM_MESON_TAC[]; ALL_TAC] THEN
       ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
       SUBGOAL_THEN `~(read (memory :> bytes64 (word_add (conn:int64)
          (word 1672))) (s:armstate) = word 0)` ASSUME_TAC THENL
        [ASM_MESON_TAC[]; ALL_TAC] THEN
       SUBGOAL_THEN `16384 <= val (bsize:int32)` ASSUME_TAC THENL
        [ASM_MESON_TAC[]; ALL_TAC] THEN
       SUBGOAL_THEN `val (bsize:int32) <= val (ball:int32)` ASSUME_TAC THENL
        [ASM_MESON_TAC[]; ALL_TAC] THEN
       ASM_ARITH_TAC]) in
  rrt_rf_put "ball_ne" ne;;

(* a block of crypto parameters other than the parse block is kept: q is   *)
(* the pointer (read at s), qnz the fact ~(q = 0), qp the fact ~(q = p)      *)

let rrt_ok_block_kept (q:term) (qnz:thm) (qp:thm) : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let ks = rrt_ok_k_entry () in
  let hp = rrt_pq_flatc (REWRITE_RULE [s2n_srv_heap; LET_DEF; LET_END_DEF]
             (rrt_rf_pick "s2n_srv_heap" ks)) in
  let mem_t sz lv = mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                              mk_pair(q,sz)),lv) in
  let live_h = `(live:H->(int64#num)list) h` in
  let imp = find (fun th -> is_imp(concl th) &&
                            rand(concl th) = mem_t `952` live_h) hp in
  let mem_live = MP imp qnz in
  let uniq = rrt_rf_th "uniq" in
  let ne_by (other:term) (sz:term) (mem_o:thm) =
    rrt_pq_prove [("u",uniq); ("m",mem_live); ("c",mem_o)]
      (mk_neg(mk_eq(q,other)))
      (DISCH_TAC THEN
       SUBGOAL_THEN (mk_eq(`952`,sz)) MP_TAC THENL
        [FIRST_X_ASSUM(fun th -> if is_forall(concl th)
           then MATCH_MP_TAC th else NO_TAC) THEN
         MAP_EVERY EXISTS_TAC [q; other] THEN ASM_REWRITE_TAC[];
         ARITH_TAC]) in
  let q_ne_conn = ne_by `conn:int64` `4280` (rrt_rf_th "mem_conn") in
  let q_ne_cfg = ne_by `cfgp:int64` `552` (rrt_rf_th "mem_cfgp") in
  let live2_t = `s2n_hsee_carves_live (live:H->(int64#num)list)
     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H)` in
  let mem_live2 = rrt_pq_prove
    [("m",mem_live); ("a",q_ne_conn); ("b",q_ne_cfg); ("c",qp)]
    (mem_t `952` live2_t)
    (REWRITE_TAC[S2N_HSEE_CARVES_LIVE; MAP; MEM; FST] THEN
     ASM_REWRITE_TAC[]) in
  let ne = rrt_pq_prove
    [("n",rrt_rf_th "ball_ne"); ("e",eqv "ball")]
    (mk_neg(mk_eq(mk_pair(q,`952`),
       `(read (memory :> bytes64 (word_add conn (word 1672))) s,
         val (read (memory :> bytes32 (word_add conn (word 1684))) s))`)))
    (REWRITE_TAC[PAIR_EQ; GSYM (eqv "ball")] THEN ASM_REWRITE_TAC[]) in
  let lk = rrt_rf_th "livekept" in
  let lk_inst = SPECL [live2_t;
      `(read (memory :> bytes64 (word_add conn (word 1672))) s,
        val (read (memory :> bytes32 (word_add conn (word 1684))) s))`;
      q; `952`; `s:armstate`; `s':armstate`] S2N_RRT_LIVE_KEPT in
  MP lk_inst (CONJ lk (CONJ mem_live2 ne));;
