(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The tails F, G, G' and H of the proof of                                  *)
(* s2n_process_client_hello_gen_spec.ml (their statements are those of       *)
(* s2n_pg_tails_spec.ml, where the header describes the tails; the           *)
(* committed proof s2n_process_client_hello_proof.ml has the tails of the    *)
(* narrower statement). Each tail is the theorem of the code from a label to *)
(* the return of the function; it is proved by a segment (the code to the    *)
(* next call or label, with the callee's theorem), the same segment with the *)
(* memory facts of the next tail kept (ENSURES_FRAME_INVARIANT, with the     *)
(* generic tactics of s2n_pgb_helpers.ml), and the next tail as an assumed   *)
(* theorem of the spec file. The tails, from the last one:                   *)
(*                                                                           *)
(*   F  0x5172c  the lookup of the certificates that match the server name   *)
(*               (s2n_conn_find_name_matching_certs, by its keeping theorem  *)
(*               at the decoder pair (ko,kv) of AWS-LC's region); a negative *)
(*               result is the return of -1, any other continues in E        *)
(*   G  0x51704  the minimum protocol version of the security policy against *)
(*               the version byte of the client (a greater one queues the    *)
(*               alert protocol_version and reports the error), then the     *)
(*               test whether QUIC is enabled (s2n_connection_is_quic_       *)
(*               enabled); an actual version above TLS 1.2 continues in F    *)
(*   G' 0x51704  G with the pieces of the connection that the code leaves    *)
(*               as they are (S2N_CHV2_PIECES), by a frame invariant         *)
(*   H  0x516e4  for an actual version above TLS 1.2, the selection of the   *)
(*               key share (s2n_extensions_server_key_share_select, whose    *)
(*               result is a negative number for an error) and then G'       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pgb_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_find_name_matching_certs_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_queue_reader_unsupported_protocol_version_alert_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extensions_server_key_share_select_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Tail F, from 0x5172c: the call of s2n_conn_find_name_matching_certs.      *)
(* ------------------------------------------------------------------------- *)

let (s2n_pgb_fvars,s2n_pgb_fpure,s2n_pgb_fpre,s2n_pgb_fpost,s2n_pgb_fframe) =
  s2n_pgb_stmt_parts S2N_PGG_TAIL_F_STMT;;

let s2n_pgb_fvar n = find (fun v -> fst(dest_var v) = n) s2n_pgb_fvars;;

(* the keeping theorem of the callee, at the decoder (ko,kv) of the pair     *)

let S2N_PGB_FKTH = INST_TYPE [`:K # (int64 -> kex_obj option)`,`:K`]
  S2N_CONN_FIND_NAME_MATCHING_CERTS_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_pgb_f_pairdec =
  let m = mk_var("m",`:num`) in
  mk_abs(m,mk_pair(mk_comb(s2n_pgb_fvar "ko",m),
                   mk_comb(s2n_pgb_fvar "kv",m)));;

let s2n_pgb_f_ilist_with ra sp =
  let win0 = s2n_pgb_fvar "win0" in
  let wbyte k = mk_comb(`word:num->byte`,
    list_mk_comb(`s2n_elp_bytes_gcc13_O2`,[win0; mk_small_numeral k; `1`])) in
  map (fun v -> match fst(dest_var v) with
    "returnaddress" -> ra
  | "stackpointer" -> sp
  | "w0" -> s2n_pgb_fvar "flg"
  | "e0" -> wbyte 64
  | "wc0" -> wbyte 65
  | "ko" -> s2n_pgb_f_pairdec
  | "m" -> s2n_pgb_fvar "mk"
  | n -> s2n_pgb_fvar n) (fst(strip_forall(concl S2N_PGB_FKTH)));;

(* the atoms of the precondition of the callee, in the variables of F        *)

let s2n_pgb_f_ca =
  let th = SPECL (s2n_pgb_f_ilist_with (s2n_pgb_fvar "returnaddress")
    (s2n_pgb_fvar "stackpointer")) S2N_PGB_FKTH in
  let (_,ens) = dest_imp (concl th) in
  let (p,_,_) = s2n_pgb_ens_parts ens in
  let atoms = conjuncts (snd(dest_abs p)) in
  snd (List.fold_left (fun (k,acc) a -> (k+1, if k >= 5 then acc @ [a]
    else acc)) (0,[]) atoms);;

let s2n_pgb_f_regs = filter s2n_pgb_is_reg s2n_pgb_fpre;;

(* the atoms of the tail E (the next one) in the variables of F *)

let (s2n_pgb_evars,s2n_pgb_epure,s2n_pgb_epre,s2n_pgb_epost,s2n_pgb_eframe) =
  s2n_pgb_stmt_parts S2N_PGG_TAIL_E_STMT;;

(* the contents of the connection after the call: the window is the number  *)
(* win2                                                                      *)
let s2n_pgb_f_c2' = `s2n_prch_splice_gcc13_O2 (c2:num) 0 3368
  [528,66,(win2:num)]`;;

let s2n_pgb_f_esub t = vsubst [s2n_pgb_fvar "av0",`a_v:byte`;
  s2n_pgb_f_c2',`c2:num`] t;;

let s2n_pgb_f_e_atoms =
  map s2n_pgb_f_esub (filter (fun a -> not(s2n_pgb_is_reg a)) s2n_pgb_epre);;

(* J: the atoms of E that F has too *)

let s2n_pgb_f_J = filter (fun a -> mem a s2n_pgb_f_e_atoms)
  (filter (fun a -> not(s2n_pgb_is_reg a)) s2n_pgb_fpre);;

(* the atoms of E that the call produces *)

let s2n_pgb_f_new =
  filter (fun a -> not(mem a s2n_pgb_f_J)) s2n_pgb_f_e_atoms;;

(* the segment S_F: from 0x5172c, the call and the test of its result *)

let s2n_pgb_f_stack_atoms =
  let is_slot a =
    is_eq a &&
    (match lhs a with
       Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
         Comb(Const("bytes64",_),addr))),_) ->
         addr = `stackpointer:int64` ||
         (match addr with
            Comb(Comb(Const("word_add",_),sp),Comb(Const("word",_),k)) ->
              sp = `stackpointer:int64` && is_numeral k &&
              mem (dest_small_numeral k) [8;16;24]
          | _ -> false)
     | _ -> false) in
  filter is_slot s2n_pgb_fpre;;

let s2n_pgb_f_c2_atom =
  let a = `read (memory :> bytes (word_add (conn:int64) (word 912),3368)) s =
           (c2:num)` in
  if mem a s2n_pgb_fpre then a else failwith "s2n_pgb_f_c2_atom";;

let s2n_pgb_f_pre_seg = mk_abs(s2n_pgb_s, list_mk_conj
  (s2n_pgb_f_regs @ s2n_pgb_td_dedup (s2n_pgb_f_ca @ s2n_pgb_f_stack_atoms @
    [s2n_pgb_f_c2_atom])));;

let s2n_pgb_f_ex1 = el 0 s2n_pgb_fpost and s2n_pgb_f_ex2 = el 1 s2n_pgb_fpost;;

let s2n_pgb_f_regs_post = [el 2 s2n_pgb_fpost; el 3 s2n_pgb_fpost;
  el 4 s2n_pgb_fpost; el 5 s2n_pgb_fpost; el 6 s2n_pgb_fpost;
  el 7 s2n_pgb_fpost];;

let s2n_pgb_f_disj = el 8 s2n_pgb_fpost;;

(* the error exit: the first disjunct of the last conjunct of the post *)
let s2n_pgb_f_err = lhand s2n_pgb_f_disj;;

let s2n_pgb_f_cont_text =
 `read PC s = word(pc + 0x51738) /\ read SP s = stackpointer /\
  read X19 s = (conn:int64) /\
  read (memory :> bytes (word_add conn (word 1440),66)) s = (win2:num) /\
  read (memory :> bytes32 conn) s = (flg6:int32) /\
  read (memory :> bytes8 (word_add conn (word 1504))) s = (fex6:byte) /\
  read (memory :> bytes8 (word_add conn (word 1505))) s = (fwc6:byte) /\
  read (memory :> bytes (word_add conn (word 912),3368)) s =
  s2n_prch_splice_gcc13_O2 (c2:num) 0 3368 [528,66,(win2:num)]`;;

let s2n_pgb_f_post_seg = mk_abs(s2n_pgb_s, list_mk_conj
  [s2n_pgb_f_ex1; s2n_pgb_f_ex2;
   mk_disj(s2n_pgb_f_cont_text,
           list_mk_conj (s2n_pgb_f_regs_post @ [s2n_pgb_f_err]))]);;

let s2n_pgb_f_c_seg =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),4880);
             memory :> bytes(conn,4);
             memory :> bytes(word_add conn (word 1440),66);
             memory :> bytes(tlsb,36);
             memory :> bytes(ka,kl)]`;;

let S2N_PGB_SEG_F_STMT =
  list_mk_forall(s2n_pgb_fvars, mk_imp(list_mk_conj s2n_pgb_fpure,
    list_mk_comb(s2n_pgb_ens_const,[`arm:armstate->armstate->bool`;
      s2n_pgb_f_pre_seg; s2n_pgb_f_post_seg; s2n_pgb_f_c_seg])));;

(* the segment with the atoms J kept *)

let s2n_pgb_f_J_body = list_mk_conj s2n_pgb_f_J;;

let s2n_pgb_f_pre' = mk_abs(s2n_pgb_s,
  mk_conj(snd(dest_abs s2n_pgb_f_pre_seg), s2n_pgb_f_J_body));;

let s2n_pgb_f_post' = mk_abs(s2n_pgb_s,
  mk_conj(snd(dest_abs s2n_pgb_f_post_seg), s2n_pgb_f_J_body));;

let S2N_PGB_SEG_F'_STMT =
  list_mk_forall(s2n_pgb_fvars, mk_imp(list_mk_conj s2n_pgb_fpure,
    list_mk_comb(s2n_pgb_ens_const,[`arm:armstate->armstate->bool`;
      s2n_pgb_f_pre'; s2n_pgb_f_post'; s2n_pgb_f_c_seg])));;

(* the theorem of the callee with the union of its frames *)

let S2N_PGB_FKTH_U =
  let th = SPEC_ALL S2N_PGB_FKTH in
  let (pure,ens) = dest_imp (concl th) in
  let (p,q,c) = s2n_pgb_ens_parts ens in
  let c' =
   `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),4880);
               memory :> bytes(conn,4);
               memory :> bytes(word_add conn (word 1440),66);
               memory :> bytes(tlsb,36);
               memory :> bytes(ka,kl)]` in
  let subc = rator(rator `(MAYCHANGE [X18]) subsumed (MAYCHANGE [X19])`) in
  let sub = prove(mk_comb(mk_comb(subc,c),c'),
    COND_CASES_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN SUBSUMED_MAYCHANGE_TAC) in
  let th' = MATCH_MP ENSURES_FRAME_SUBSUMED (CONJ sub (UNDISCH th)) in
  GENL (fst(strip_forall(concl S2N_PGB_FKTH))) (DISCH pure th');;


(* the callee's decoders: ko m' = ko mk, kv m' = kv mk, and the one-way      *)
(* clause of the digest contexts (mdr mk = mdr m turns it into one about m)  *)
let S2N_PGB_FRAME_KO =
  W(fun (asl,w) ->
    let eqs = filter (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("mdr",_),Var("mk",_))),
             Comb(Var("mdr",_),Var("m",_))) -> true
      | _ -> false) (map snd asl) in
    FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Comb(Comb(Comb(Const("evp_md_ctx_frame",_),_),_),_),_),_) ->
          ASSUME_TAC(REWRITE_RULE ([evp_md_ctx_frame; PAIR_EQ] @ eqs) th)
      | _ -> NO_TAC));;

(* a field of the window of 66 bytes at conn + 1440, at the state sv *)
let S2N_PGB_FIELD_FACT lem k sv =
  W(fun (asl,w) ->
    let wl = mk_comb(`read (memory :> bytes (word_add (conn:int64)
      (word 1440),66)):armstate->num`,sv) in
    let bign = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = wl) asl))) in
    let th = SPECL [`word_add (conn:int64) (word 1440)`; `66`; bign;
      mk_small_numeral k; sv] lem in
    MP_TAC th THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN DISCH_TAC);;

(* proof of the segment S_F *)

let s2n_pgb_f_mp_sub = `ALL (nonoverlapping (word_sub (stackpointer:int64)
  (word 4880),4880)) (s2n_map_pieces_gcc13_O2 (map:int64) (cap:num)
  (tbl:int64) (keys:num->byte list) (kp:num->int64) (mdata:byte list->int64)
  (mval:byte list->byte list))`;;

let s2n_pgb_f_ilist = s2n_pgb_f_ilist_with `read X30 s:int64`
  `read SP s:int64`;;

let S2N_PGB_F_FIN = S2N_FINAL_TAC THEN CONJ_TAC THEN
  REWRITE_TAC[UNWIND_THM1] THEN ASM_REWRITE_TAC[] THEN
  TRY(FIRST_ASSUM MATCH_ACCEPT_TAC);;

(* the contents of the connection after the call: the pieces of c2 that the  *)
(* call keeps and the window                                                 *)
let S2N_PGB_F_C2_FACT =
  SUBGOAL_THEN `(S2N_CHV2_FNMC_WIN sn mfound mval win0) MOD 2 EXP 528 =
                S2N_CHV2_FNMC_WIN sn mfound mval win0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add (conn:int64) (word 1440)`; `66`; `s3:armstate`;
      `S2N_CHV2_FNMC_WIN sn mfound mval win0`] S2N_PGB_READ_MOD) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes (word_add (conn:int64) (word 912),3368))
    s3 = s2n_prch_splice_gcc13_O2 (c2:num) 0 3368
      [528,66,S2N_CHV2_FNMC_WIN sn mfound mval win0]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGB_SPLICE_STATE THEN S2N_PGB_OK_NORM THEN
    REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           W(fun (asl,w) ->
             Printf.printf "C2 UNSOLVED: %s\n%!"
               (s2n_pgb_goal_text w);
             NO_TAC)];
    ALL_TAC];;

let S2N_PGB_SEG_F = prove(S2N_PGB_SEG_F_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  S2N_PGB_STRIP_PURE THEN s2n_pgb_subst_var "win2" THEN
  s2n_pgb_subst_var "flg6" THEN S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PGB_UNGUARD THEN
  S2N_PGB_REGION_FACT `s0:armstate` `word_add conn (word 912):int64` 3368
    `c2:num` 0 528 THEN
  S2N_PGB_REGION_FACT `s0:armstate` `word_add conn (word 912):int64` 3368
    `c2:num` 594 2774 THEN
  ARM_STEPS_TAC S2N_PGB_EXEC (1--2) THEN
  SUBGOAL_THEN s2n_pgb_f_mp_sub ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGB_ALL_SUBWINDOW THEN
    EXISTS_TAC `word_sub (stackpointer:int64) (word 65760),65760` THEN
    ASM_REWRITE_TAC[S2N_PGB_SUBWINDOW_4880];
    ALL_TAC] THEN
  S2N_MIF_UPDATE_TAC `s2:armstate` THEN
  S2N_MIF_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGB_EXEC,
    S2N_PGB_FKTH_U) s2n_pgb_f_ilist 3 THEN
  S2N_PGB_FRAME_KO THEN
  ASM_CASES_TAC `read X0 s3 = word 0` THENL
   [S2N_PGB_UNGUARD THEN S2N_PGB_FIELD_FACT S2N_PGB_F8 64 `s3:armstate` THEN
    S2N_PGB_FIELD_FACT S2N_PGB_F8 65 `s3:armstate` THEN
    S2N_PGB_F_C2_FACT THEN
    ARM_STEPS_TAC S2N_PGB_EXEC [4] THEN S2N_PGB_F_FIN;
    SUBGOAL_THEN `~(HD (sn:byte list) = word 0) /\
                  read X0 s3 = word 4294967295` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_cond(concl th) then MP_TAC th
                              else NO_TAC) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    ARM_STEPS_TAC S2N_PGB_EXEC (4--9) THEN S2N_PGB_F_FIN]);;

(* ------------------------------------------------------------------------- *)
(* The segment with the atoms J kept (ENSURES_FRAME_INVARIANT), where J are  *)
(* the memory facts of the tail E that the call does not change: the window  *)
(* of 4880 bytes of the callee lies inside that of the function, so that its *)
(* apartness from the regions of the atoms follows from the facts about the  *)
(* big window (S2N_PGB_SUBWINDOW_4880 for the drivers of the generic tactic).*)
(* ------------------------------------------------------------------------- *)

let s2n_pgb_f_J_body = list_mk_conj s2n_pgb_f_J;;

let s2n_pgb_f_pre' = mk_abs(s2n_pgb_s,
  mk_conj(snd(dest_abs s2n_pgb_f_pre_seg), s2n_pgb_f_J_body));;

let s2n_pgb_f_post' = mk_abs(s2n_pgb_s,
  mk_conj(snd(dest_abs s2n_pgb_f_post_seg), s2n_pgb_f_J_body));;

let S2N_PGB_SEG_F'_STMT =
  list_mk_forall(s2n_pgb_fvars, mk_imp(list_mk_conj s2n_pgb_fpure,
    list_mk_comb(s2n_pgb_ens_const,[`arm:armstate->armstate->bool`;
      s2n_pgb_f_pre'; s2n_pgb_f_post'; s2n_pgb_f_c_seg])));;

let s2n_pgb_f_J_abs = mk_abs(s2n_pgb_s, s2n_pgb_f_J_body);;

let S2N_PGB_SEG_F_KEEPS = s2n_pgb_mk_keep_lemmas s2n_pgb_f_c_seg;;

let S2N_PGB_SEG_F' = prove(S2N_PGB_SEG_F'_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_pgb_f_pre_seg; s2n_pgb_f_post_seg; s2n_pgb_f_c_seg;
    s2n_pgb_f_J_abs] ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PGB_KEPT_TAC'
      (ASSUME_TAC(SPEC `stackpointer:int64` S2N_PGB_SUBWINDOW_4880))
      S2N_PGB_SEG_F_KEEPS s2n_pgb_fvars s2n_pgb_f_c_seg;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_pgb_fvars S2N_PGB_SEG_F) THEN
      ASM_REWRITE_TAC[])]);;

(* the tail F *)

(* the values of the ghosts win2 and flg6 that the pure facts define *)
let s2n_pgb_f_def n =
  let c = find (fun c -> is_eq c && is_var(lhs c) &&
    fst(dest_var(lhs c)) = n) s2n_pgb_fpure in
  rhs c;;

let s2n_pgb_f_win2_val = s2n_pgb_f_def "win2";;
let s2n_pgb_f_flg6_val = s2n_pgb_f_def "flg6";;

let s2n_pgb_f_esub_tm t =
  let t1 = vsubst [s2n_pgb_f_win2_val,`win2:num`;
                   s2n_pgb_f_flg6_val,`flg6:int32`] t in t1;;

(* the arguments of the segment: the variables, win2 and flg6 by their value *)
let s2n_pgb_f_seg_ilist =
  map (fun v -> match fst(dest_var v) with
         "win2" -> s2n_pgb_f_win2_val | "flg6" -> s2n_pgb_f_flg6_val
       | _ -> v) s2n_pgb_fvars;;

(* the arguments of the tail E: its variables a_v, c2, xv are av0, the     *)
(* contents after the call and 0                                            *)
let s2n_pgb_f_e_ilist =
  map (fun v -> match fst(dest_var v) with
         "a_v" -> s2n_pgb_fvar "av0"
       | "c2" -> s2n_pgb_f_esub_tm s2n_pgb_f_c2'
       | "xv" -> `0`
       | "flg6" -> s2n_pgb_f_flg6_val
       | _ -> s2n_pgb_fvar (fst(dest_var v))) s2n_pgb_evars;;

(* the facts E44 and E51 about the window, at the state sv *)

let s2n_pgb_f_E51 sv =
  subst [sv,`s:armstate`]
 `!t. t < 4 ==> read (memory :> bytes64 (word_add (conn:int64)
      (word (1440 + 8 * t)))) s = (fem6:num->int64) t /\
      read (memory :> bytes64 (word_add conn (word (1472 + 8 * t)))) s =
      (fwm6:num->int64) t`;;

let s2n_pgb_f_E44 sv =
  subst [sv,`s:armstate`]
 `!t. t < 3 ==> read (memory :> bytes64 (word_add (conn:int64)
      (word (1440 + 8 * t)))) s = (fem6:num->int64) t /\
      read (memory :> bytes64 (word_add conn (word (1472 + 8 * t)))) s =
      (fwm6:num->int64) t /\
      read (memory :> bytes64 (word_add (config:int64)
      (word (24 + 8 * t)))) s = (dc:num->int64) t`;;

let S2N_PGB_F_WINDOW_FACTS sv =
  let win = s2n_pgb_f_win2_val in
  let f64 k =
    MP_TAC(ISPECL [`word_add (conn:int64) (word 1440)`; `66`; win; k; sv]
      S2N_PGB_F64) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                                    FIRST_ASSUM ACCEPT_TAC];
                    ALL_TAC] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN DISCH_TAC in
  let inst_pure v =
    FIRST_ASSUM(fun th ->
      let c = concl th in
      if is_forall c && can (find_term (fun u -> u = v)) c &&
         can (find_term (fun u -> is_const u &&
               fst(dest_const u) = "s2n_elp_bytes_gcc13_O2")) c
      then ASSUME_TAC(SPEC `t:num` th) else NO_TAC) in
  SUBGOAL_THEN (s2n_pgb_f_E51 sv) ASSUME_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    MP_TAC(ARITH_RULE `t < 4 ==> 8 * t + 8 <= 66 /\ (32 + 8 * t) + 8 <= 66`)
    THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    f64 `8 * t` THEN f64 `32 + 8 * t` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE
      `1440 + (32 + 8 * t) = 1472 + 8 * t`]) THEN
    inst_pure `fem6:num->int64` THEN inst_pure `fwm6:num->int64` THEN
    S2N_PGB_UNGUARD THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_PGB_F_WINDOW_FACTS' sv =
  S2N_PGB_F_WINDOW_FACTS sv THEN
  SUBGOAL_THEN (s2n_pgb_f_E44 sv) ASSUME_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    MP_TAC(ARITH_RULE `t < 3 ==> t < 4`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    FIRST_ASSUM(fun th ->
      if concl th = s2n_pgb_f_E51 sv then ASSUME_TAC(SPEC `t:num` th)
      else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = subst [sv,`s:armstate`]
        `!t. t < 4 ==> read (memory :> bytes64 (word_add (config:int64)
           (word (24 + 8 * t)))) s = (dc:num->int64) t`
      then ASSUME_TAC(SPEC `t:num` th) else NO_TAC) THEN
    S2N_PGB_UNGUARD THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The tail F: the segment, then the tail E (or the return, if the lookup    *)
(* failed).                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_PGG_TAIL_F = prove(S2N_PGG_TAIL_F_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  S2N_PGB_STRIP_PURE THEN s2n_pgb_subst_var "win2" THEN
  s2n_pgb_subst_var "flg6" THEN
  S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PGB_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PGB_EXEC S2N_PGB_SEG_F' s2n_pgb_f_seg_ilist 1
  THENL
   [S2N_PGB_UNGUARD THEN S2N_PGB_F_WINDOW_FACTS' `s1:armstate` THEN
    S2N_CONTRACT_SIM_TAC S2N_PGB_EXEC S2N_PGG_TAIL_E s2n_pgb_f_e_ilist 2 THEN
    S2N_PGB_UNIFY_KA THEN S2N_PGB_FIN;
    S2N_PGB_UNIFY_KA THEN S2N_PGB_FIN]);;

(* ------------------------------------------------------------------------- *)
(* Tail G, from 0x51704: the minimum version of the policy, QUIC.            *)
(* ------------------------------------------------------------------------- *)

let (s2n_pgb_gvars,s2n_pgb_gpure,s2n_pgb_gpre,s2n_pgb_gpost,s2n_pgb_gframe) =
  s2n_pgb_stmt_parts S2N_PGG_TAIL_G_STMT;;

let s2n_pgb_gvar n = find (fun v -> fst(dest_var v) = n) s2n_pgb_gvars;;

let s2n_pgb_g_regs = filter s2n_pgb_is_reg s2n_pgb_gpre;;

(* an atom of the precondition, given by its text *)
let s2n_pgb_g_atom t =
  if mem t s2n_pgb_gpre then t
  else failwith ("s2n_pgb_g_atom: not an atom of the tail G: " ^
                 string_of_term t);;

(* the atoms that the code of the segment G reads *)
let s2n_pgb_g_used = map s2n_pgb_g_atom
 [`read X0 s = word_zx (cv1:byte):int64`;
  `read (memory :> bytes64 (word_add (stackpointer:int64) (word 48))) s =
   (if (override:int64) = word 0 then (cpolicy:int64) else override)`;
  `read (memory :> bytes8 (if (override:int64) = word 0 then (cpolicy:int64)
                           else override)) s = (minb:byte)`;
  `read (memory :> bytes32 (conn:int64)) s = (flg:int32)`;
  `read (memory :> bytes64 (word_add conn (word 8))) s = (config:int64)`;
  `read (memory :> bytes8 config) s = (fflags:byte)`;
  `read (memory :> bytes8 (word_add conn (word 163))) s = (av0:byte)`];;

let s2n_pgb_g_pre_seg = mk_abs(s2n_pgb_s,
  list_mk_conj (s2n_pgb_g_regs @ s2n_pgb_g_used));;

let s2n_pgb_g_post_seg =
 `\s. read PC s = word(pc + 0x5172c) /\ read SP s = stackpointer /\
      read X19 s = (conn:int64)`;;

let s2n_pgb_g_c_seg =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP]`;;

let s2n_pgb_g_pure_seg = s2n_pgb_gpure @
  [`~(val (cv1:byte) < val (minb:byte))`];;

let S2N_PGB_SEG_G_STMT =
  list_mk_forall(s2n_pgb_gvars, mk_imp(list_mk_conj s2n_pgb_g_pure_seg,
    list_mk_comb(s2n_pgb_ens_const,[`arm:armstate->armstate->bool`;
      s2n_pgb_g_pre_seg; s2n_pgb_g_post_seg; s2n_pgb_g_c_seg])));;

(* the segment S_G *)

let S2N_PGB_G_QUIC_THM =
  S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_PGB_G_SUBS =
  [layout "s2n_connection_is_quic_enabled",
   (fun k ->
     let sv = mk_var("s" ^ string_of_int(k - 1),`:armstate`) in
     (let th = SPECL [`conn:int64`; sv] S2N_PGB_BYTE0_OF_32 in
      SUBGOAL_THEN (concl th) ASSUME_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THEN
     S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGB_EXEC, S2N_PGB_G_QUIC_THM)
      [`conn:int64`; `word_subword (flg:int32) (0,8):byte`; `config:int64`;
       `fflags:byte`; `pc:num`; `read X30 s`] k);
   0x5172c, (fun k -> S2N_FINAL_TAC)];;

let S2N_PGB_G_RUN = S2N_RUN_TAC (S2N_PGB_EXEC, S2N_PGB_G_SUBS);;

let S2N_PGB_G_QUIC_CASE = `bit 2 (word_subword (flg:int32) (0,8):byte) \/ bit
  1 (fflags:byte)`;;

let S2N_PGB_G_HI = GSYM NOT_LE :: S2N_PGB_HI33 :: S2N_PGB_BHI;;


let S2N_PGB_SEG_G = prove(S2N_PGB_SEG_G_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  S2N_PGB_STRIP_PURE THEN S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  SUBGOAL_THEN `~(val (av0:byte) <= 33)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_LE]; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PGB_VALS THEN
  S2N_PGB_CONTRACTS THEN
  ARM_STEPS_TAC S2N_PGB_EXEC (1--5) THEN S2N_PGB_PC_SIMP S2N_PGB_BHI THEN
  ASM_CASES_TAC S2N_PGB_G_QUIC_CASE THENL
   [S2N_PGB_G_RUN THEN S2N_PGB_PC_SIMP S2N_PGB_G_HI THEN S2N_PGB_G_RUN;
    S2N_PGB_G_RUN]);;

(* the segment S_G with the atoms of the tail F kept: the frame writes only  *)
(* registers, so that the memory is the same and the atoms (unfolded) are    *)
(* the same                                                                  *)

let s2n_pgb_g_J =
  let (_,_,fpre,_,_) = s2n_pgb_stmt_parts S2N_PGG_TAIL_F_STMT in
  filter (fun a -> not(s2n_pgb_is_reg a) && mem a fpre) s2n_pgb_gpre;;

let s2n_pgb_g_J_body = list_mk_conj s2n_pgb_g_J;;

let s2n_pgb_g_pre' = mk_abs(s2n_pgb_s,
  mk_conj(snd(dest_abs s2n_pgb_g_pre_seg), s2n_pgb_g_J_body));;

let s2n_pgb_g_post' = mk_abs(s2n_pgb_s,
  mk_conj(snd(dest_abs s2n_pgb_g_post_seg), s2n_pgb_g_J_body));;

let S2N_PGB_SEG_G'_STMT =
  list_mk_forall(s2n_pgb_gvars, mk_imp(list_mk_conj s2n_pgb_g_pure_seg,
    list_mk_comb(s2n_pgb_ens_const,[`arm:armstate->armstate->bool`;
      s2n_pgb_g_pre'; s2n_pgb_g_post'; s2n_pgb_g_c_seg])));;

let s2n_pgb_g_J_abs = mk_abs(s2n_pgb_s, s2n_pgb_g_J_body);;

(* a frame that writes only registers keeps the memory, hence the atoms *)

let S2N_PGB_REGS_MEMORY_KEPT = prove
 (`!(s:armstate) (s':armstate).
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18; X19; X20; X29; X30; SP]) s s'
     ==> read memory s' = read memory s`,
  S2N_PGB_KEEP_FRAME_TAC);;

let S2N_PGB_REGS_KEPT_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(MATCH_MP S2N_PGB_REGS_MEMORY_KEPT th)) THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2;
    s2n_sca_wire_gcc13_O2; s2n_sca_data_gcc13_O2; s2n_map_in_gcc13_O2;
    READ_COMPONENT_COMPOSE]) THEN
  REWRITE_TAC[s2n_sig_scheme_list_gcc13_O2; s2n_sca_wire_gcc13_O2;
    s2n_sca_data_gcc13_O2; s2n_map_in_gcc13_O2; READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[];;

let S2N_PGB_SEG_G' = prove(S2N_PGB_SEG_G'_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_pgb_g_pre_seg; s2n_pgb_g_post_seg; s2n_pgb_g_c_seg;
    s2n_pgb_g_J_abs] ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PGB_REGS_KEPT_TAC;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_pgb_gvars S2N_PGB_SEG_G) THEN
      ASM_REWRITE_TAC[])]);;

(* tail G, the case of the alert: the minimum version of the policy is above *)
(* the version of the client                                                 *)

let S2N_PGB_TG_ALERT_THM =
  S2N_QUEUE_READER_UNSUPPORTED_PROTOCOL_VERSION_ALERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_pgb_tg_alert_term = `word(s2n_sca_field_gcc13_O2 (c2:num) 945
  1):byte`;;

let s2n_pgb_tg_byte_fact sv =
  subst [sv,`s:armstate`] `read (memory :> bytes8 (word_add conn (word 1857)))
    s = word(s2n_sca_field_gcc13_O2 (c2:num) 945 1):byte`;;

let s2n_pgb_tg_byte_lemma =
  let th = CONJUNCT1 S2N_PGB_SCA_READ_WORDS in
  fun sv ->
    let th1 = ISPECL [`word_add conn (word 912):int64`; `3368`; `c2:num`;
      `945`; sv] th in
    let th2 = MP th1 (CONJ (ASSUME (subst [sv,`s:armstate`] `read (memory :>
      bytes (word_add conn (word 912),3368)) s = (c2:num)`))
                           (EQT_ELIM(NUM_REDUCE_CONV `945 + 1 <= 3368`))) in
    CONV_RULE(DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th2);;

let S2N_PGB_TGA_SUBS =
  [layout "s2n_calculate_stacktrace",
   (fun k -> S2N_CALCULATE_STACKTRACE_TAC S2N_PGB_EXEC [`pc:num`; `read X30
     s`] k);
   layout "s2n_queue_reader_unsupported_protocol_version_alert",
   (fun k ->
     let sv = mk_var("s" ^ string_of_int(k - 1),`:armstate`) in
     SUBGOAL_THEN (s2n_pgb_tg_byte_fact sv) ASSUME_TAC THENL
      [MP_TAC (s2n_pgb_tg_byte_lemma sv) THEN ASM_REWRITE_TAC[] THEN
       DISCH_THEN(fun th -> ACCEPT_TAC th) ORELSE ALL_TAC;
       ALL_TAC] THEN
     S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGB_EXEC,
        S2N_PGB_TG_ALERT_THM)
      [`conn:int64`; s2n_pgb_tg_alert_term; `pc:num`; `read X30 s`; `read SP
        s`;
       `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)];;

let S2N_PGB_TGA_RUN = S2N_RUN_TAC (S2N_PGB_EXEC, S2N_PGB_TGA_SUBS);;

(* drop the facts about the old state that the case does not need *)

let S2N_PGB_DROP keep =
  let keep0 = map (vsubst [`s0:armstate`,`s:armstate`]) keep in
  W(fun (asl,_) ->
    MAP_EVERY (fun (_,th) ->
      let c = concl th in
      if can (find_term ((=) `s0:armstate`)) c && not(s2n_pgb_is_reg c) &&
         not(can (find_term (fun u -> is_const u && fst(dest_const u) =
           "MAYCHANGE")) c) &&
         not(mem c keep0)
      then UNDISCH_THEN c (K ALL_TAC) else ALL_TAC) asl);;


let s2n_pgb_g_a_keep = map s2n_pgb_g_atom
 [`read X0 s = word_zx (cv1:byte):int64`;
  `read (memory :> bytes64 (word_add (stackpointer:int64) (word 48))) s =
   (if (override:int64) = word 0 then (cpolicy:int64) else override)`;
  `read (memory :> bytes8 (if (override:int64) = word 0 then (cpolicy:int64)
                           else override)) s = (minb:byte)`;
  `read (memory :> bytes64 (word (pc + 1047856))) s = (tga:int64)`;
  `read (memory :> bytes8 (word (pc + 1147304))) s = word 0`;
  `read (memory :> bytes (ea:int64,el:num)) s = (ev:num)`;
  `read (memory :> bytes64 (stackpointer:int64)) s = (x29_init:int64)`;
  `read (memory :> bytes64 (word_add stackpointer (word 8))) s =
   (returnaddress:int64)`;
  `read (memory :> bytes64 (word_add stackpointer (word 16))) s =
   (x19_init:int64)`;
  `read (memory :> bytes64 (word_add stackpointer (word 24))) s =
   (x20_init:int64)`;
  `read (memory :> bytes (word_add (conn:int64) (word 912),3368)) s =
   (c2:num)`;
  `read (memory :> bytes (ka:int64,kl:num)) s = (mk:num)`];;

let S2N_PGG_TAIL_G = prove(S2N_PGG_TAIL_G_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  S2N_PGB_STRIP_PURE THEN S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  SUBGOAL_THEN `~(val (av0:byte) <= 33)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_LE]; ALL_TAC] THEN
  ASM_CASES_TAC `val (cv1:byte) < val (minb:byte)` THENL
   [ENSURES_INIT_TAC "s0" THEN S2N_PGB_DROP s2n_pgb_g_a_keep THEN
    S2N_PCREL_MEMORY_TAC THEN S2N_PGB_VALS THEN S2N_PGB_CONTRACTS THEN
    ARM_STEPS_TAC S2N_PGB_EXEC (1--5) THEN S2N_PGB_PC_SIMP S2N_PGB_BHI THEN
    S2N_PGB_TGA_RUN THEN S2N_PGB_FIN;
    ENSURES_INIT_TAC "s0" THEN S2N_PGB_UNGUARD THEN
    S2N_CONTRACT_SIM_TAC S2N_PGB_EXEC S2N_PGB_SEG_G'
      (S2N_PGB_ILIST S2N_PGB_SEG_G') 1 THEN
    S2N_PGB_UNGUARD THEN
    S2N_CONTRACT_SIM_TAC S2N_PGB_EXEC S2N_PGG_TAIL_F
      (S2N_PGB_ILIST S2N_PGG_TAIL_F) 2 THEN
    S2N_PGB_UNIFY_KA THEN S2N_PGB_FIN]);;

(* ------------------------------------------------------------------------- *)
(* Tail G' of G with the parts of the connection that the code from 0x51704  *)
(* leaves as they are (S2N_CHV2_PIECES).                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_PGB_PIECES_OF = prove
 (`!(conn:int64) (c1:num) (c2:num) (s:armstate).
     read (memory :> bytes (word_add conn (word 4),900)) s = c1 /\
     read (memory :> bytes (word_add conn (word 912),3368)) s = c2
     ==> S2N_CHV2_PIECES conn c1 c2 s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_PIECES] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`word_add conn (word 912):int64`; `3368`; `c2:num`;
                 `0`; `504`; `s:armstate`] S2N_PGB_FR) THEN
  MP_TAC(ISPECL [`word_add conn (word 912):int64`; `3368`; `c2:num`;
                 `594`; `351`; `s:armstate`] S2N_PGB_FR) THEN
  MP_TAC(ISPECL [`word_add conn (word 912):int64`; `3368`; `c2:num`;
                 `946`; `2422`; `s:armstate`] S2N_PGB_FR) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;


let (s2n_pgb_gvars,s2n_pgb_gpure,s2n_pgb_gpre,s2n_pgb_gpost,s2n_pgb_gframe) =
  s2n_pgb_stmt_parts S2N_PGG_TAIL_G_STMT;;

let (s2n_pgb_gpvars,s2n_pgb_gppure,s2n_pgb_gppre,s2n_pgb_gppost,
     s2n_pgb_gpframe) = s2n_pgb_stmt_parts S2N_PGG_TAIL_GP_STMT;;

let s2n_pgb_gp_pieces =
 `S2N_CHV2_PIECES (conn:int64) (c1:num) (c2:num) (s:armstate)`;;

let s2n_pgb_gp_Pj = mk_abs(s2n_pgb_s,
  mk_conj(list_mk_conj s2n_pgb_gpre, s2n_pgb_gp_pieces));;

let s2n_pgb_gp_Qj = mk_abs(s2n_pgb_s,
  mk_conj(list_mk_conj s2n_pgb_gpost, s2n_pgb_gp_pieces));;

let s2n_pgb_gp_Gpre = mk_abs(s2n_pgb_s, list_mk_conj s2n_pgb_gpre);;
let s2n_pgb_gp_Gpost = mk_abs(s2n_pgb_s, list_mk_conj s2n_pgb_gpost);;

let s2n_pgb_gp_Jabs = mk_abs(s2n_pgb_s, s2n_pgb_gp_pieces);;

let S2N_PGB_GP_KEEPS = s2n_pgb_mk_keep_lemmas s2n_pgb_gframe;;

let S2N_PGB_GP_KEPT_TAC =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[S2N_CHV2_PIECES] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN
  S2N_PGB_ATOM_TAC S2N_PGB_GP_KEEPS s2n_pgb_gvars s2n_pgb_gframe;;

let S2N_PGG_TAIL_GP = prove(S2N_PGG_TAIL_GP_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  EXISTS_TAC s2n_pgb_gp_Pj THEN EXISTS_TAC s2n_pgb_gp_Qj THEN
  CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_PGB_PIECES_OF THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    ASM_CASES_TAC `val (cv1:byte) < val (minb:byte)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `s2n_prch_quic_gcc13_O2 (flg:int32) (config:int64)
      (fflags:byte) /\ val (av0:byte) <= 33` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_pgb_gp_Gpre; s2n_pgb_gp_Gpost; s2n_pgb_gframe; s2n_pgb_gp_Jabs]
    ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PGB_GP_KEPT_TAC;
    FIRST_ASSUM(fun th ->
      ACCEPT_TAC(MP (SPECL s2n_pgb_gvars S2N_PGG_TAIL_G) th))]);;

(* ------------------------------------------------------------------------- *)
(* Tail H, from 0x516e4: the actual version, the selection of the key share. *)
(* ------------------------------------------------------------------------- *)

let (s2n_pgb_hvars,s2n_pgb_hpure,s2n_pgb_hpre,s2n_pgb_hpost,s2n_pgb_hframe) =
  s2n_pgb_stmt_parts S2N_PGG_TAIL_H_STMT;;

let s2n_pgb_hvar n = find (fun v -> fst(dest_var v) = n) s2n_pgb_hvars;;

let S2N_PGB_H_SEL_THM =
  S2N_EXTENSIONS_SERVER_KEY_SHARE_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_pgb_h_polp = `(if (override:int64) = word 0 then (cpolicy:int64) else
  override)`;;

(* the names of the callee, in the variables of H *)
let s2n_pgb_h_ren_pairs =
  [s2n_pgb_hvar "av0",`actual:byte`; s2n_pgb_hvar "cv1",`cv:byte`;
   s2n_pgb_hvar "sv1",`sv:byte`; s2n_pgb_hvar "htype2",`htype:int32`;
   s2n_pgb_h_polp,`pol:int64`;
   s2n_pgb_hvar "d0",`c0:int16`; s2n_pgb_hvar "d1",`c1:int16`;
   s2n_pgb_hvar "d2",`c2:int16`; s2n_pgb_hvar "d3",`c3:int16`];;

let s2n_pgb_h_ren t = vsubst s2n_pgb_h_ren_pairs t;;

let s2n_pgb_h_callee_vars = fst(strip_forall(concl S2N_PGB_H_SEL_THM));;

let s2n_pgb_h_ilist_with ra sp =
  map (fun v ->
    let r = s2n_pgb_h_ren v in
    if r <> v then r else
    match fst(dest_var v) with
      "returnaddress" -> ra
    | "stackpointer" -> sp
    | n -> s2n_pgb_hvar n) s2n_pgb_h_callee_vars;;

let s2n_pgb_h_inst = SPECL (s2n_pgb_h_ilist_with (s2n_pgb_hvar "returnaddress")
  (s2n_pgb_hvar "stackpointer")) S2N_PGB_H_SEL_THM;;

let s2n_pgb_h_known = [`~(conn:int64 = word 0)`; `~(config:int64 = word 0)`;
  `~((override:int64) = word 0 /\ (cpolicy:int64) = word 0)`];;

(* the atoms of the precondition of the callee (those after the registers) *)
let s2n_pgb_h_katoms =
  let (_,ens) = dest_imp (concl s2n_pgb_h_inst) in
  let (p,_,_) = s2n_pgb_ens_parts ens in
  let atoms = conjuncts (snd(dest_abs p)) in
  let flat = List.concat (map (s2n_pgb_flatten_pre s2n_pgb_h_known) atoms) in
  filter (fun a -> not(s2n_pgb_is_reg a)) flat;;

let s2n_pgb_h_missing = filter (fun a -> not(mem a s2n_pgb_hpre))
  s2n_pgb_h_katoms;;

(* the next tail, G' (with the pieces) *)
let (s2n_pgb_gpvars,s2n_pgb_gppure,s2n_pgb_gppre,s2n_pgb_gppost,
     s2n_pgb_gpframe) = s2n_pgb_stmt_parts S2N_PGG_TAIL_GP_STMT;;

let s2n_pgb_h_kd_hrr = `~((kd:num) = 0 \/ kd = 1 \/ kd = 3)`;;

let s2n_pgb_h_htype' = subst [s2n_pgb_h_kd_hrr,`HRR:bool`]
  `(if (HRR:bool) then word_or (htype2:int32) (word 16) else htype2):int32`;;
let s2n_pgb_h_sm' = subst [s2n_pgb_h_kd_hrr,`HRR:bool`]
  `(if (HRR:bool) then word 2 else (sm:int32)):int32`;;
let s2n_pgb_h_eds' = subst [s2n_pgb_h_kd_hrr,`HRR:bool`]
  `(if (HRR:bool) then (if (eds:int32) = word 1 then word 4 else eds)
    else eds):int32`;;

let s2n_pgb_h_curve' = `(if (kd:num) = 1 \/ kd = 2 then word 0
  else if kd = 3 then (cc:int64) else if kd = 4 then (x2:int64)
  else (sc:int64)):int64`;;
let s2n_pgb_h_group' = `(if (kd:num) = 1 then (ckg:int64)
  else if kd = 3 \/ kd = 4 then word 0 else (skg:int64)):int64`;;
let s2n_pgb_h_kem' = `(if (kd:num) = 1 then (ckm:int64)
  else if kd = 3 then word 0 else (skm:int64)):int64`;;
let s2n_pgb_h_kemc' = `(if (kd:num) = 1 then (ckc:int64)
  else if kd = 3 then word 0 else (scv:int64)):int64`;;

let s2n_pgb_h_c1' = subst [s2n_pgb_h_curve',`CURVE:int64`;
  s2n_pgb_h_group',`GROUP:int64`; s2n_pgb_h_kem',`KEM:int64`;
  s2n_pgb_h_kemc',`KEMC:int64`]
 `s2n_prch_splice_gcc13_O2 (c1:num) 0 900
   [(596,8,val (CURVE:int64));
    (660,16,val (GROUP:int64) + 2 EXP 64 * val (KEM:int64));
    (748,8,val (KEMC:int64))]`;;

let s2n_pgb_h_c2' = subst [s2n_pgb_h_htype',`HTYPE:int32`;
  s2n_pgb_h_sm',`SM:int32`; s2n_pgb_h_eds',`EDS:int32`]
 `s2n_prch_splice_gcc13_O2 (c2:num) 0 3368
   [(1116,4,val (HTYPE:int32)); (1148,4,val (SM:int32));
    (3208,4,val (EDS:int32))]`;;

(* the substitution of the ghosts of G' by the contents after the call *)
let s2n_pgb_h_gsub t = vsubst [s2n_pgb_h_c1',`c1:num`; s2n_pgb_h_c2',`c2:num`;
  s2n_pgb_h_htype',`htype2:int32`] t;;

let s2n_pgb_h_gatoms = filter (fun a -> not(s2n_pgb_is_reg a)) s2n_pgb_gppre;;

(* the atoms that G' needs and that the call changes *)
let s2n_pgb_h_changed = filter (fun a ->
  let a' = s2n_pgb_h_gsub a in a' <> a) s2n_pgb_h_gatoms;;

(* J: the atoms of G' that H has and the call keeps *)
let s2n_pgb_h_J = filter (fun a -> mem a s2n_pgb_hpre &&
  not(mem a s2n_pgb_h_changed)) s2n_pgb_h_gatoms;;

let s2n_pgb_h_new = filter (fun a -> not(mem a s2n_pgb_hpre))
  (map s2n_pgb_h_gsub s2n_pgb_h_gatoms);;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_extensions_server_key_share_select with the codes of   *)
(* the slots and of the client's curve read only at the pointers that are    *)
(* not NULL (the statement of the tail H gives them so; the callee reads the *)
(* code at address 0 when a pointer is NULL, but does not use it).           *)
(* ------------------------------------------------------------------------- *)

let S2N_PGB_SLOT_CONG = prove
 (`!p0 p1 p2 p3 (c0:int16) (c1:int16) (c2:int16) (c3:int16)
    (e0:int16) (e1:int16) (e2:int16) (e3:int16) g.
     (~(p0 = word 0) ==> c0 = e0) /\ (~(p1 = word 0) ==> c1 = e1) /\
     (~(p2 = word 0) ==> c2 = e2) /\ (~(p3 = word 0) ==> c3 = e3)
     ==> s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 g =
         s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 e0 e1 e2 e3 g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_sks_slot_gcc13_O2] THEN
  ASM_CASES_TAC `p0:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  S2N_PGB_UNGUARD THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p1:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  S2N_PGB_UNGUARD THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p2:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  S2N_PGB_UNGUARD THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p3:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  S2N_PGB_UNGUARD THEN ASM_REWRITE_TAC[]);;

let S2N_PGB_SKS_CONG = prove
 (`!p0 p1 p2 p3 (c0:int16) (c1:int16) (c2:int16) (c3:int16)
    (e0:int16) (e1:int16) (e2:int16) (e3:int16) v n.
     (~(p0 = word 0) ==> c0 = e0) /\ (~(p1 = word 0) ==> c1 = e1) /\
     (~(p2 = word 0) ==> c2 = e2) /\ (~(p3 = word 0) ==> c3 = e3)
     ==> s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 v n =
         s2n_sks_index_gcc13_O2 p0 p1 p2 p3 e0 e1 e2 e3 v n /\
         s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 v n =
         s2n_sks_group_gcc13_O2 p0 p1 p2 p3 e0 e1 e2 e3 v n /\
         s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
           (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 v n) =
         s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 e0 e1 e2 e3
           (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 e0 e1 e2 e3 v n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!g. s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 g =
                    s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 e0 e1 e2 e3 g`
    ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC S2N_PGB_SLOT_CONG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_sks_group_gcc13_O2; s2n_sks_index_gcc13_O2]);;

let S2N_PGB_KIND_CONG = prove
 (`!bad ckg ckm skg fnd cc a b.
     (~(cc = word 0) ==> (a <=> b))
     ==> s2n_sks_kind_gcc13_O2 bad ckg ckm skg fnd cc a =
         s2n_sks_kind_gcc13_O2 bad ckg ckm skg fnd cc b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[s2n_sks_kind_gcc13_O2] THEN
  ASM_CASES_TAC `cc:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  S2N_PGB_UNGUARD THEN ASM_REWRITE_TAC[]);;

let rec s2n_pgb_repl a b t =
  if t = a then b else
  match t with
    Comb(x,y) -> mk_comb(s2n_pgb_repl a b x, s2n_pgb_repl a b y)
  | Abs(v,y) -> mk_abs(v, s2n_pgb_repl a b y)
  | _ -> t;;

let S2N_PGB_H_SEL_G_STMT =
  let t = concl S2N_PGB_H_SEL_THM in
  let (vars,body) = strip_forall t in
  let is_b16_atom t = is_eq t &&
    (match lhs t with
       Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
         Comb(Const("bytes16",_),x))),_) ->
           is_var x && mem (fst(dest_var x)) ["p0";"p1";"p2";"p3";"cc"]
     | _ -> false) in
  let atoms = setify(find_terms is_b16_atom body) in
  let guard a =
    match lhs a with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
        Comb(_,x))),_) -> mk_imp(mk_neg(mk_eq(x,`word 0:int64`)),a)
    | _ -> failwith "guard" in
  let body' = itlist (fun a b -> s2n_pgb_repl a (guard a) b) atoms body in
  list_mk_forall(vars,body');;

let S2N_PGB_H_SEL_G =
  let thm = S2N_PGB_H_SEL_THM in
  let vars = fst(strip_forall(concl thm)) in
  let vv n = find (fun v -> fst(dest_var v) = n) vars in
  let s = `s:armstate` in
  let cond p c =
    let rd = mk_comb(mk_comb(`read:(armstate,int16)component->armstate->int16`,
      mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
        (int64->byte,int16)component->(armstate,int16)component`,`memory`),
        mk_comb(`bytes16:int64->(int64->byte,int16)component`,p))),s) in
    mk_cond(mk_eq(p,`word 0:int64`),rd,c) in
  let cs = [vv "c0",vv "p0"; vv "c1",vv "p1"; vv "c2",vv "p2";
            vv "c3",vv "p3"; vv "cid",vv "cc"] in
  let ilist = map (fun v ->
    try let p = snd(find (fun (c,_) -> c = v) cs) in cond p v
    with Failure _ -> v) vars in
  let cv n = el (index (vv n) vars) ilist in
  let sks = SPECL [vv "p0"; vv "p1"; vv "p2"; vv "p3";
    cv "c0"; cv "c1"; cv "c2"; cv "c3";
    vv "c0"; vv "c1"; vv "c2"; vv "c3"; vv "idv"; `val (cnt:byte)`]
    S2N_PGB_SKS_CONG in
  let sks_tac =
    MP_TAC sks THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] in
  prove(S2N_PGB_H_SEL_G_STMT,
    REPEAT GEN_TAC THEN S2N_PGB_STRIP_PURE THEN REWRITE_TAC[ensures] THEN
    X_GEN_TAC `s:armstate` THEN DISCH_TAC THEN
    MP_TAC(SPECL ilist thm) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(sks_tac THEN
          MATCH_MP_TAC S2N_PGB_KIND_CONG THEN DISCH_TAC THEN
          ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY(sks_tac THEN NO_TAC);
      ALL_TAC] THEN
    REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_conj(concl th) then
         MP_TAC th else NO_TAC) THEN
      REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[]);;

(* the segment S_H: the call of s2n_extensions_server_key_share_select *)

let s2n_pgb_h_atom t =
  if mem t s2n_pgb_hpre then t
  else failwith ("s2n_pgb_h_atom: not an atom of the tail H: " ^
                 string_of_term t);;

let s2n_pgb_h_gpg_atom = find (fun a -> is_imp a &&
  can (find_term (fun u -> u = `ids:int64`)) a) s2n_pgb_hpre;;

let s2n_pgb_h_ksel = filter (fun a -> mem a s2n_pgb_hpre) s2n_pgb_h_katoms @
  [s2n_pgb_h_gpg_atom];;

let s2n_pgb_h_used = map s2n_pgb_h_atom
 [`read (memory :> bytes8 (word_add (conn:int64) (word 163))) s = (av0:byte)`;
  `read (memory :> bytes8 (word_add conn (word 161))) s = (cv1:byte)`;
  `read (memory :> bytes (word_add conn (word 4),900)) s = (c1:num)`;
  `read (memory :> bytes (word_add conn (word 912),3368)) s = (c2:num)`;
  `read (memory :> bytes64 (stackpointer:int64)) s = (x29_init:int64)`;
  `read (memory :> bytes64 (word_add stackpointer (word 8))) s =
   (returnaddress:int64)`;
  `read (memory :> bytes64 (word_add stackpointer (word 16))) s =
   (x19_init:int64)`;
  `read (memory :> bytes64 (word_add stackpointer (word 24))) s =
   (x20_init:int64)`];;

let s2n_pgb_h_regs = filter s2n_pgb_is_reg s2n_pgb_hpre;;

let s2n_pgb_h_pre_seg = mk_abs(s2n_pgb_s, list_mk_conj
  (s2n_pgb_h_regs @ s2n_pgb_td_dedup (s2n_pgb_h_ksel @ s2n_pgb_h_used)));;

let (s2n_pgb_h_ok_cond,s2n_pgb_h_err_body) =
  let (q,(_,e)) = dest_cond(el 2 s2n_pgb_hpost) in (q,e);;

let s2n_pgb_h_ok_post = list_mk_conj
  ([s2n_pgb_h_ok_cond; `read PC s = word(pc + 0x51704)`;
    `read SP s = stackpointer`; `read X19 s = (conn:int64)`] @ s2n_pgb_h_new);;

let s2n_pgb_h_err_post =
  mk_conj(mk_neg s2n_pgb_h_ok_cond, s2n_pgb_h_err_body);;

let s2n_pgb_h_post_seg = mk_abs(s2n_pgb_s,
  mk_disj(s2n_pgb_h_ok_post, s2n_pgb_h_err_post));;

let s2n_pgb_h_c_seg =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144);
             memory :> bytes(word_add conn (word 600),8);
             memory :> bytes(word_add conn (word 664),16);
             memory :> bytes(word_add conn (word 752),8);
             memory :> bytes(word_add conn (word 2028),4);
             memory :> bytes(word_add conn (word 2060),4);
             memory :> bytes(word_add conn (word 4120),4);
             memory :> bytes(tlsb,36)]`;;

let S2N_PGB_SEG_H_STMT =
  list_mk_forall(s2n_pgb_hvars, mk_imp(list_mk_conj s2n_pgb_hpure,
    list_mk_comb(s2n_pgb_ens_const,[`arm:armstate->armstate->bool`;
      s2n_pgb_h_pre_seg; s2n_pgb_h_post_seg; s2n_pgb_h_c_seg])));;

(* the proof of the segment S_H *)

let S2N_PGB_TH_START = S2N_PGB_UNGUARD THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_PGB_VALS;;

let s2n_pgb_th_a4 = `word_add conn (word 4):int64`;;

let S2N_PGB_THB_C1_FACTS =
  MAP_EVERY (fun (k,m) -> S2N_PGB_REGION_FACT `s0:armstate` s2n_pgb_th_a4 900
    `c1:num` k m)
    [0,596; 604,56; 676,72; 756,144];;

let s2n_pgb_th_a912 = `word_add conn (word 912):int64`;;

let S2N_PGB_THB_C2_FACTS =
  MAP_EVERY (fun (k,m) -> S2N_PGB_REGION_FACT `s0:armstate` s2n_pgb_th_a912
    3368 `c2:num` k m)
    [0,1116; 1120,28; 1152,2056; 3212,156];;

let S2N_PGB_THB_START = S2N_PGB_TH_START THEN S2N_PGB_UNGUARD THEN
  S2N_PGB_THB_C1_FACTS THEN S2N_PGB_THB_C2_FACTS;;

let S2N_PGB_THB_ABBREV =
  ABBREV_TAC `pol:int64 = (if (override:int64) = word 0 then (cpolicy:int64)
    else override)`;;

let S2N_PGB_THB_RESOLVE ts =
  let ths = map (fun t -> if is_eq t then EQT_INTRO(ASSUME t) else ASSUME t) ts
    in
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_cond c ||
       (is_imp c && can (find_term ((=) `kd:num`)) (lhand c) &&
        can (find_term (fun u -> is_var u && fst(dest_var u) = "s6")) c)
    then REWRITE_RULE ths th else th) THEN
  S2N_PGB_SPLIT_CONJS;;

let S2N_PGB_THB_FIN_ERR = S2N_FINAL_TAC THEN
  REWRITE_TAC[s2n_prch_sel_ok_gcc13_O2] THEN ASM_REWRITE_TAC[ARITH_EQ];;

let S2N_PGB_THB_SPLICE =
  MATCH_MP_TAC S2N_PGB_SPLICE_STATE THEN S2N_PGB_OK_NORM THEN
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC(S2N_PGB_BYTES16_EQ_N :: S2N_PGB_VB_GSYM) THEN
         CONV_TAC(TRY_CONV S2N_PGB_NORM_CONV) THEN
         ASM_REWRITE_TAC[ARITH_EQ; S2N_PGB_VAL_MOD64; S2N_PGB_VAL_MOD32;
           S2N_PGB_GK_MOD_N; S2N_PGB_GK_MOD3] THEN NO_TAC;
         W(fun (asl,w) ->
           let s = String.concat " " (map String.trim (String.split_on_char
             '\n' (string_of_term w))) in
           Printf.printf "SPLICE UNSOLVED: %s\n%!" (if String.length s > 800
             then String.sub s 0 800 else s);
           NO_TAC)];;

let S2N_PGB_THB_FIN_OK =
  S2N_FINAL_TAC THEN DISJ1_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [REWRITE_TAC[s2n_prch_sel_ok_gcc13_O2] THEN ASM_REWRITE_TAC[ARITH_EQ]
    THEN NO_TAC;
         SIMP_TAC[S2N_PGB_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8; DIMINDEX_16;
           DIMINDEX_32; DIMINDEX_64; ARITH] THEN NO_TAC;
         ASM_REWRITE_TAC[ARITH_EQ] THEN NO_TAC;
         S2N_PGB_THB_SPLICE;
         W(fun (asl,w) ->
           let s = String.concat " " (map String.trim (String.split_on_char
             '\n' (string_of_term w))) in
           Printf.printf "UNSOLVED: %s\n%!" (if String.length s > 1500 then
             String.sub s 0 1500 else s);
           List.iter (fun (_,th) ->
             let t = concl th in
             if can (find_term (fun u -> is_var u && fst(dest_var u) = "skg"))
               t && length(frees t) < 8 then
               Printf.printf "  ASM: %s\n%!" (String.concat " " (map
                 String.trim (String.split_on_char '\n' (string_of_term t)))))
                 asl;
           NO_TAC)];;

let S2N_PGB_THB_SC = `((sc:int64) = word 0) <=> ((skg:int64) = word 0)`;;

let s2n_pgb_thb_av_big = `~(val (av0:byte) <= 33)`;;

let S2N_PGB_THB_ERR = ARM_STEPS_TAC S2N_PGB_EXEC (7--12) THEN
  S2N_PGB_THB_FIN_ERR;;

let S2N_PGB_THB_OKX = ARM_STEPS_TAC S2N_PGB_EXEC (7--11) THEN
  S2N_PGB_PC_SIMP (S2N_PGB_HI33 :: S2N_PGB_BHI) THEN S2N_PGB_THB_FIN_OK;;

let S2N_PGB_THB_AFTER =
  SUBGOAL_THEN s2n_pgb_thb_av_big ASSUME_TAC THENL
   [UNDISCH_TAC `33 < val (av0:byte)` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC S2N_PGB_THB_SC THENL
   [S2N_PGB_THB_RESOLVE [S2N_PGB_THB_SC;
     s2n_pgb_thb_av_big] THEN S2N_PGB_THB_ERR;
    ASM_CASES_TAC `kd = 0` THENL
     [S2N_PGB_THB_RESOLVE [mk_neg S2N_PGB_THB_SC; `kd = 0`;
       s2n_pgb_thb_av_big] THEN S2N_PGB_THB_ERR;
      ASM_CASES_TAC `kd = 1` THENL
       [S2N_PGB_THB_RESOLVE [mk_neg S2N_PGB_THB_SC; `~(kd =
         0)`; `kd = 1`; s2n_pgb_thb_av_big] THEN
        S2N_PGB_THB_OKX;
        ASM_CASES_TAC `kd = 3` THENL
         [S2N_PGB_THB_RESOLVE [mk_neg S2N_PGB_THB_SC; `~(kd
           = 0)`; `~(kd = 1)`; `kd = 3`;
                       s2n_pgb_thb_av_big] THEN S2N_PGB_THB_OKX;
          ASM_CASES_TAC `(sm:int32) = word 1` THENL
           [S2N_PGB_THB_RESOLVE [mk_neg S2N_PGB_THB_SC;
             `~(kd = 0)`; `~(kd = 1)`; `~(kd = 3)`;
                         `(sm:int32) = word 1`; s2n_pgb_thb_av_big] THEN
                           S2N_PGB_THB_ERR;
            S2N_PGB_THB_RESOLVE [mk_neg S2N_PGB_THB_SC;
              `~(kd = 0)`; `~(kd = 1)`; `~(kd = 3)`;
                         `~((sm:int32) = word 1)`; s2n_pgb_thb_av_big] THEN
                           S2N_PGB_THB_OKX]]]]];;

(* the values of the ghosts d0 to d3 and cid that the pure facts define *)
let s2n_pgb_h_def n =
  let c = find (fun c -> is_eq c && is_var(lhs c) &&
    fst(dest_var(lhs c)) = n) s2n_pgb_hpure in
  rhs c;;

let s2n_pgb_h_dsub t =
  vsubst (map (fun n -> s2n_pgb_h_def n, s2n_pgb_hvar n)
    ["d0"; "d1"; "d2"; "d3"; "cid"]) t;;

let s2n_pgb_h_sel_ilist =
  map (fun t -> if t = s2n_pgb_h_polp then `pol:int64`
                else s2n_pgb_h_dsub t)
    (s2n_pgb_h_ilist_with `read X30 s:int64` `read SP s:int64`);;

let S2N_PGB_SEG_H = prove(S2N_PGB_SEG_H_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  S2N_PGB_STRIP_PURE THEN
  s2n_pgb_subst_var "d0" THEN s2n_pgb_subst_var "d1" THEN
  s2n_pgb_subst_var "d2" THEN s2n_pgb_subst_var "d3" THEN
  s2n_pgb_subst_var "cid" THEN
  S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  ASM_CASES_TAC `gp:int64 = word 0` THEN S2N_PGB_UNGUARD THEN
    S2N_PGB_THB_ABBREV THEN
  S2N_PGB_THB_START THEN
  ARM_STEPS_TAC S2N_PGB_EXEC (1--3) THEN
  S2N_PGB_PC_SIMP (S2N_PGB_HI33 :: S2N_PGB_BHI) THEN
  ARM_STEPS_TAC S2N_PGB_EXEC (4--5) THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGB_EXEC,
    S2N_PGB_H_SEL_G)
    s2n_pgb_h_sel_ilist 6 THEN
  S2N_PGB_THB_AFTER);;

(* the segment S_H with the atoms J kept *)

let s2n_pgb_h_J_body = list_mk_conj s2n_pgb_h_J;;

let s2n_pgb_h_pre' = mk_abs(s2n_pgb_s,
  mk_conj(snd(dest_abs s2n_pgb_h_pre_seg), s2n_pgb_h_J_body));;

let s2n_pgb_h_post' = mk_abs(s2n_pgb_s,
  mk_conj(snd(dest_abs s2n_pgb_h_post_seg), s2n_pgb_h_J_body));;

let S2N_PGB_SEG_H'_STMT =
  list_mk_forall(s2n_pgb_hvars, mk_imp(list_mk_conj s2n_pgb_hpure,
    list_mk_comb(s2n_pgb_ens_const,[`arm:armstate->armstate->bool`;
      s2n_pgb_h_pre'; s2n_pgb_h_post'; s2n_pgb_h_c_seg])));;

let s2n_pgb_h_J_abs = mk_abs(s2n_pgb_s, s2n_pgb_h_J_body);;

let S2N_PGB_SEG_H_KEEPS = s2n_pgb_mk_keep_lemmas s2n_pgb_h_c_seg;;

(* the pieces of the map are apart from the regions of the frame: those in  *)
(* the connection, the window of the callee, and the thread-local block, so  *)
(* that s2n_map_in is kept (s2n_map_in_frame.ml)                             *)

let s2n_pgb_h_pieces =
 `s2n_map_pieces_gcc13_O2 (map:int64) (cap:num) (tbl:int64)
    (keys:num->byte list) (kp:num->int64) (mdata:byte list->int64)
    (mval:byte list->byte list)`;;

let s2n_pgb_h_all_nov r =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    mk_comb(`nonoverlapping:int64#num->int64#num->bool`,r)),
    s2n_pgb_h_pieces);;

let s2n_pgb_h_conn_piece (k,m) =
  SUBGOAL_THEN (s2n_pgb_h_all_nov (mk_pair(mk_comb(mk_comb(
    `word_add:int64->int64->int64`,`conn:int64`),
    mk_comb(`word:num->int64`,mk_small_numeral k)),mk_small_numeral m)))
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGB_ALL_SUBWINDOW THEN
    EXISTS_TAC `(conn:int64),4280` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_PGB_CONTAINED_OFFSET THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC];;

let S2N_PGB_H_MAP_IN =
  W(fun (asl,w) ->
    if not(is_s2n_map_in w) then failwith "S2N_PGB_H_MAP_IN" else
    MAP_EVERY s2n_pgb_h_conn_piece
      [600,8; 664,16; 752,8; 2028,4; 2060,4; 4120,4] THEN
    SUBGOAL_THEN (s2n_pgb_h_all_nov
      `(word_sub (stackpointer:int64) (word 144),144)`) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PGB_ALL_SUBWINDOW THEN
      EXISTS_TAC `(word_sub (stackpointer:int64) (word 65760),65760)` THEN
      ASM_REWRITE_TAC[S2N_PGB_SUBWINDOW_144];
      ALL_TAC] THEN
    S2N_MIF_UPDATE_TAC `s':armstate` THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_PGB_H_KEPT_TAC keeps vars frame =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  ASSUME_TAC(SPEC `stackpointer:int64` S2N_PGB_SUBWINDOW_144) THEN
  S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  S2N_PGB_KEPT_PREP THEN
  FIRST [S2N_PGB_H_MAP_IN; S2N_PGB_ATOM_TAC keeps vars frame];;

let S2N_PGB_SEG_H' = prove(S2N_PGB_SEG_H'_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_pgb_h_pre_seg; s2n_pgb_h_post_seg; s2n_pgb_h_c_seg;
    s2n_pgb_h_J_abs] ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PGB_H_KEPT_TAC S2N_PGB_SEG_H_KEEPS s2n_pgb_hvars s2n_pgb_h_c_seg;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_pgb_hvars S2N_PGB_SEG_H) THEN
      ASM_REWRITE_TAC[])]);;

(* the tail H *)

(* the ghosts that the tail replaces by their values (the codes d0 to d3 and *)
(* cid, and the version vact), in the arguments of the segment and of G'     *)
let s2n_pgb_h_tsub t =
  vsubst (map (fun n -> s2n_pgb_h_def n, s2n_pgb_hvar n)
    ["d0"; "d1"; "d2"; "d3"; "cid"; "vact"]) t;;

let s2n_pgb_h_seg_ilist = map s2n_pgb_h_tsub s2n_pgb_hvars;;

(* the arguments of the tail G': its variables, with the contents c1, c2    *)
(* and the handshake type after the call                                     *)
let s2n_pgb_h_gp_ilist =
  map (fun v -> s2n_pgb_h_tsub (s2n_pgb_h_gsub
        (s2n_pgb_hvar (fst(dest_var v))))) s2n_pgb_gpvars;;

(* the actual version is above TLS 1.2: the callbacks' contracts of the tail *)
(* are those of G' when the actual version vact is av0 and the tests of the  *)
(* version are resolved                                                      *)
let S2N_PGB_H_VACT =
  s2n_pgb_subst_var "vact" THEN
  SUBGOAL_THEN `~(val (av0:byte) <= 33)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_LE]; ALL_TAC] THEN
  W(fun (asl,w) ->
    let nle = ASSUME `~(val (av0:byte) <= 33)` in
    MAP_EVERY (fun (_,th) ->
      let c = concl th in
      if can (find_term (fun u -> u = `val (av0:byte) <= 33`)) c &&
         c <> concl nle
      then FIRST_X_ASSUM(fun t ->
             if t = th then ASSUME_TAC(REWRITE_RULE[nle] th) else NO_TAC)
      else ALL_TAC) asl);;

let S2N_PGG_TAIL_H = prove(S2N_PGG_TAIL_H_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  S2N_PGB_STRIP_PURE THEN
  s2n_pgb_subst_var "d0" THEN s2n_pgb_subst_var "d1" THEN
  s2n_pgb_subst_var "d2" THEN s2n_pgb_subst_var "d3" THEN
  s2n_pgb_subst_var "cid" THEN S2N_PGB_H_VACT THEN
  S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  ASM_CASES_TAC `gp:int64 = word 0` THEN S2N_PGB_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PGB_UNGUARD THEN
  (S2N_CONTRACT_SIM_TAC S2N_PGB_EXEC S2N_PGB_SEG_H' s2n_pgb_h_seg_ilist 1
   THENL
    [S2N_PGB_UNGUARD THEN
     S2N_CONTRACT_SIM_TAC S2N_PGB_EXEC S2N_PGG_TAIL_GP s2n_pgb_h_gp_ilist 2
     THEN S2N_PGB_UNIFY_KA THEN S2N_PGB_FIN;
     S2N_PGB_UNIFY_KA THEN S2N_PGB_FIN]));;
