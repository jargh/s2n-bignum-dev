(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_recv_impl_spec.ml. The paths that end before  *)
(* the loop (a negative size, a connection that is not readable, QUIC, early *)
(* data not allowed, a size of 0) are simulated through the theorems of      *)
(* their callees (s2n_blob_init, s2n_connection_check_io_status,             *)
(* s2n_atomic_flag_test, s2n_connection_is_quic_enabled,                     *)
(* s2n_early_data_validate_recv, s2n_calculate_stacktrace for the error      *)
(* reports). The loop is entered once: the call of s2n_read_full_record is   *)
(* made through S2N_RI_RFR, a corollary of the theorem of                    *)
(* s2n_read_full_record_keep_spec.ml (S2N_RI_KEEP, which this proof uses as  *)
(* a hypothesis; it has its own proof in                                     *)
(* s2n_read_full_record_keep_proof.ml): the theorem of s2n_read_full_record  *)
(* with the configuration pointer and the length of the session id of the    *)
(* connection kept on failure, for the first record of the stream, with the  *)
(* scenario of the specification (the facts that its hypotheses need follow  *)
(* from those of the specification and the header; the contracts of the      *)
(* error blinding and of the library functions that it calls, and the facts  *)
(* that they need, are hypotheses of the specification as they are of the    *)
(* theorem). A failure ends in the test of the error (blocked, or the call   *)
(* of s2n_allowed_to_cache_connection and of the cache_delete callback); the *)
(* success continues with the fields of the connection read from the regions *)
(* that the callee keeps, s2n_stuffer_erase_and_read for all of the content  *)
(* (then s2n_record_wipe) or for the first sz bytes of it, and the test of   *)
(* the flag of the configuration that ends the loop. The end of each path is *)
(* the frame of the callees subsumed by that of the statement (with the      *)
(* symbolic sizes abbreviated, as the containment test ignores facts about   *)
(* val). The callees are called with S2N_RI_SIM_TAC, S2N_SUBROUTINE_SIM_TAC  *)
(* with a hook that drops the facts that the rest of the path does not need, *)
(* between the discharge of the precondition and the big step.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_impl_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* ------------------------------------------------------------------------- *)
(* The code of the function and the plt stub of __tls_get_addr               *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_IMPL_GCC13_O2_EXEC_FN =
  let th = S2N_TLS_GCC13_O2_EXEC ["s2n_recv_impl"; "plt_tls_get_addr"] in
  fun () -> th;;

let ri_ex () = S2N_RECV_IMPL_GCC13_O2_EXEC_FN ();;

(* Variables of the statement, in order *)
let S2N_RI_VARS =
  fst(strip_forall S2N_RECV_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT);;

(* ------------------------------------------------------------------------- *)
(* The statement: its variables, the introduction (the stack region of 4752  *)
(* bytes, the antecedent folded as ant), the split of the nonoverlapping     *)
(* facts (disj), the nonzero facts of the stack addresses and the preserved  *)
(* registers                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_RI_INTRO2_TAC =
  let before,after = chop_list (index `stackpointer:int64` S2N_RI_VARS)
                               S2N_RI_VARS in
  MAP_EVERY X_GEN_TAC before THEN WORD_FORALL_OFFSET_TAC 4752 THEN
  MAP_EVERY X_GEN_TAC after THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(LABEL_TAC "ant") THEN
  USE_THEN "ant" (fun th ->
    SUBST_ALL_TAC(find (fun c -> concl c = `apv:byte = word 34`)
                       (CONJUNCTS th)));;

(* Split the antecedent: the facts other than the nonoverlapping ones, and   *)
(* those about the stack region as assumptions; the others folded in "disj". *)

let S2N_RI_SPLIT_TAC =
  let is_nov c =
    match c with
      Comb(Comb(Const("nonoverlapping",_),_),_) -> true | _ -> false in
  let stk = `stackpointer:int64` in
  USE_THEN "ant" (fun th ->
    let cs = CONJUNCTS (REWRITE_RULE[ALL; ALLPAIRS; PAIRWISE] th) in
    let nov,rest = partition (fun c -> is_nov(concl c)) cs in
    let stkn,other = partition (fun c ->
      free_in stk (concl c) || rand(concl c) = `(word 0:int64,1)`) nov in
    let tgac = find (fun c ->
      try fst(dest_const(fst(strip_comb(concl c)))) = "tls_get_addr_contract"
      with Failure _ -> false) rest in
    MAP_EVERY ASSUME_TAC rest THEN S2N_TLS_CONTRACTS_TAC tgac THEN
    FIRST_ASSUM(fun th ->
      if is_imp(concl th) &&
         lhand(concl th) = `bit 3 (fflags:byte) /\ ~(sidlen:byte = word 0)`
      then LABEL_TAC "cbc" th else NO_TAC) THEN
    MAP_EVERY ASSUME_TAC stkn THEN
    LABEL_TAC "disj" (end_itlist CONJ other));;

let ri_is_nov c =
  match c with Comb(Comb(Const("nonoverlapping",_),_),_) -> true | _ -> false;;

let S2N_RI_NOV_ADD_TAC vs =
  USE_THEN "disj" (fun th ->
    MAP_EVERY ASSUME_TAC
     (filter (fun c -> exists (fun v -> free_in v (concl c)) vs)
             (CONJUNCTS th)));;

let S2N_RI_NOV_DROP_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    ri_is_nov (concl th) && not(free_in `stackpointer:int64` (concl th)))));;

(* Addresses in the stack region are not 0 *)

let S2N_RI_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_RI_STACK_NONZERO_TAC ks =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; `4752`; mk_small_numeral k]
             S2N_RI_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[] THEN DISCH_TAC) ks;;

let S2N_RI_PRESERVE_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
  ENSURES_PRESERVED_TAC "x26_init" `X26`;;

let S2N_RI_CS_TAC = S2N_CALCULATE_STACKTRACE_TAC (ri_ex ());;

(* ------------------------------------------------------------------------- *)
(* Running the code: the calls of the callees, the stop at given addresses,  *)
(* the 32-bit argument facts                                                 *)
(* ------------------------------------------------------------------------- *)

(* The calls *)

let ri_lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;
let ri_sim th = S2N_SUBROUTINE_SIM_TAC (ri_lth, ri_ex (), th);;

(* The 32-bit argument fact read W2 s = w at the state before the call *)
let ri_w_fact rd w k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (mk_eq(mk_comb(rd,s),w)) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; WORD_ZX_0; WORD_ZX_ZX_32_64] THEN
    TRY(CONV_TAC WORD_REDUCE_CONV);
    ALL_TAC];;

let S2N_RI_PC_VALUE (asl,w) =
  let st = rand w in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
     lhand(concl th) = mk_comb(`read PC:armstate->int64`,st)) asl)));;

let S2N_RI_PC_RWS =
  [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0; NOT_LT; BIT_WORD_ZX;
   BIT_WORD_0; BIT_WORD_1; BIT_WORD; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
   ARITH; WORD_ZX_0; VAL_WORD_0];;


(* S2N_RUN_TAC with a list of PC offsets at which to stop *)

let S2N_RI_RUN_STOP_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ ->
      failwith ("S2N_RUN_TAC: no value " ^ string_of_term l) in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun stops (execth,subs) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         (if mem n stops then ALL_TAC
          else if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_RI_RUNS_TAC stops subs =
  S2N_RI_RUN_STOP_TAC stops (ri_ex (),
   [layout "s2n_calculate_stacktrace",
    (fun k -> S2N_RI_CS_TAC [`pc:num`; `read X30 s`] k)] @ subs);;

let rec S2N_RI_GOS_TAC stops subs n =
  if n = 0 then ALL_TAC else
  S2N_RI_RUNS_TAC stops subs THEN
  W(fun (asl,w as gl) ->
    let v = try S2N_RI_PC_VALUE gl with Failure _ -> `F` in
    if not(is_cond v) then ALL_TAC
    else
      S2N_PC_TAC S2N_RI_PC_RWS THEN
      W(fun gl' ->
        let v' = try S2N_RI_PC_VALUE gl' with Failure _ -> `F` in
        if is_cond v' then ALL_TAC
        else S2N_RI_GOS_TAC stops subs (n - 1)));;

let S2N_RI_ZX0 =
  WORD_BLAST `!x:byte. (word_zx x:int32 = word 0 <=> x = word 0)`;;

(* ------------------------------------------------------------------------- *)
(* The calls before the loop, the cases of the early paths, and the paths    *)
(* themselves                                                                *)
(* ------------------------------------------------------------------------- *)

let ri_io = `s2n_io_status_gcc13_O2 (word 1) (~((rcl:int32) = word 0))
              (~((wcl:int32) = word 0))
              (s2n_connection_protocol_version_gcc13_O2 (word 34)
                (mode:int32) (cpv:byte) (spv:byte))`;;

let S2N_RI_BI =
  ri_sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RI_CIO =
  ri_sim S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RI_AF =
  ri_sim S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let ri_subs_B =
 [layout "s2n_blob_init",
  (fun k -> ri_w_fact `read W2:armstate->int32` `word 0:int32` k THEN
            S2N_RI_BI [`word_add stackpointer (word 4728):int64`;
                       `buf:int64`; `word 0:int32`; `pc:num`; `read X30 s`;
                       `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                       `el:num`; `ev:num`] k);
  layout "s2n_connection_check_io_status",
  (fun k -> ri_w_fact `read W1:armstate->int32` `word 1:int32` k THEN
            S2N_RI_CIO [`conn:int64`; `word 1:int32`; `rcl:int32`;
                        `wcl:int32`; `word 34:byte`; `mode:int32`; `cpv:byte`;
                        `spv:byte`; `pc:num`; `read X30 s`; `read SP s`] k);
  layout "s2n_atomic_flag_test",
  (fun k -> S2N_RI_AF [`word_add conn (word 1864):int64`; `cnr:int32`;
                       `pc:num`; `read X30 s`] k)];;

let ri_quic = `bit 2 (cfb:byte) \/ bit 1 (fflags:byte)`;;
let ri_early = `s2n_early_data_io_gcc13_O2
                  (s2n_conn_message_type_gcc13_O2 (sm:int32) (hs12:num)
                    (val (htype:int32)) (val (mn:int32))) (cfl:int32)
                  (mode:int32) (eds:int32) /\
                ~(bit 9 cfl /\ mode = word S2N_SERVER /\ eds = word 3 /\
                  s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                    (val mn) = END_OF_EARLY_DATA)`;;

let S2N_RI_QUIC =
  ri_sim S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RI_EARLY =
  ri_sim S2N_EARLY_DATA_VALIDATE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let ri_subs_C =
  ri_subs_B @
 [layout "s2n_connection_is_quic_enabled",
  (fun k -> S2N_RI_QUIC [`conn:int64`; `cfb:byte`; `cfg:int64`;
                         `fflags:byte`; `pc:num`; `read X30 s`] k);
  layout "s2n_early_data_validate_recv",
  (fun k -> S2N_RI_EARLY [`conn:int64`; `cfl:int32`; `mode:int32`;
                          `eds:int32`; `sm:int32`; `htype:int32`; `mn:int32`;
                          `hs12:num`; `pc:num`; `read X30 s`; `read SP s`;
                          `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                          `ev:num`] k)];;

let () = List.iter (fun t -> if type_vars_in_term t <> [] then
                      failwith "S2N_RI: type variables in a case term")
  [ri_io; ri_quic; ri_early];;

(* The start of a path: preserved registers, initial state, the facts *)

let ri_path_init vs =
  S2N_RI_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_RI_SPLIT_TAC THEN
  S2N_RI_NOV_ADD_TAC vs THEN S2N_RI_STACK_NONZERO_TAC [4728; 4715; 4716] THEN
  S2N_PCREL_MEMORY_TAC;;

(* The paths that end before the loop *)

let S2N_RI_PATH vs subs =
  ri_path_init vs THEN S2N_RI_GOS_TAC [] subs 20 THEN S2N_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* s2n_read_full_record (the strengthened statement) for the first record of *)
(* the stream: an authentic record of application data with an AEAD cipher   *)
(* of TLS 1.3, with recv_buffering off and the bytes buffered not beyond the *)
(* record, and the postcondition for the call of s2n_recv_impl: the result   *)
(* is -1 (with the configuration pointer and the length of the session id    *)
(* kept), or 0 with the state of the connection after the record.            *)
(* ------------------------------------------------------------------------- *)

let S2N_RI_POST_MONO = prove
 (`!(step:A->A->bool) (P:A->bool) (C:A->A->bool) (Q:A->bool) (Q':A->bool).
     (!x. Q x ==> Q' x) ==> ensures step P Q C ==> ensures step P Q' C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[]);;

let S2N_RI_RFR_POST =
 `\s. read PC s = (returnaddress:int64) /\
      read (memory :> bytes32 (ssl2:int64)) s = word 0 /\
      ?m. m <= LENGTH((inp:num->byte list) (st:num)) /\
          inp(read (memory :> bytes(io:int64,iol:num)) s) =
          SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
          (read X0 s = word 0xffffffff /\
           read (memory :> bytes64(word_add (conn:int64)
                  (word s2n_connection__config))) s = (cfg:int64) /\
           read (memory :> bytes8(word_add conn
                  (word s2n_connection__session_id_len))) s = (sid0:byte) \/
           read X0 s = word 0 /\
           read (memory :> bytes8 (rt:int64)) s = word TLS_APPLICATION_DATA /\
           LENGTH(cn:byte list) <= val(len:int16) /\
           read (memory :> bytes32(word_add conn
                  (word s2n_connection__in__read_cursor))) s = word 0 /\
           read (memory :> bytes32(word_add conn
                  (word s2n_connection__in__write_cursor))) s =
           word(LENGTH cn) /\
           read (memory :> bytelist(word_add (bdata:int64)
                  (word((val(brc:int32) + 5) - val(hwc:int32))),LENGTH cn))
                s = cn /\
           read (memory :> bytes32(word_add conn
                  (word s2n_connection__in_status))) s = word 1 /\
           read (memory :> bytes32(word_add conn
             (word s2n_connection__header_in__read_cursor))) s = word 0 /\
           read (memory :> bytes32(word_add conn
             (word s2n_connection__header_in__write_cursor))) s = word 5 /\
           read (memory :> bytes32(word_add conn
            (word s2n_connection__header_in__high_water_mark))) s = word 5 /\
           read (memory :> bytes32(word_add conn
             (word s2n_connection__buffer_in__read_cursor))) s =
           word((val brc + 5) - val hwc + val len) /\
           read (memory :> bytes32(word_add conn
             (word s2n_connection__buffer_in__write_cursor))) s =
           word(val(bwc:int32) + m) /\
           read (memory :> bytes32(word_add conn
            (word s2n_connection__buffer_in__high_water_mark))) s =
           word(MAX (val(bhwm:int32)) (val bwc + m)) /\
           read (memory :> bytes8(word_add conn
                  (word s2n_connection__buffer_in__alloced))) s =
           word_or (bfl:byte) (word 4) /\
           read (memory :> bytes64(word_add conn
                  (word s2n_connection__in))) s =
           word_add bdata (word((val brc + 5) - val hwc)) /\
           read (memory :> bytes32(word_add conn
                  (word s2n_connection__in__blob__size))) s =
           word_zx len /\
           read (memory :> bytes32(word_add conn
             (word s2n_connection__in__high_water_mark))) s =
           word_zx len /\
           read (memory :> bytes8(word_add conn
                  (word s2n_connection__in__tainted))) s = word 4 /\
           read (memory :> bytes(conn,576)) s = (cr0:num) /\
           read (memory :> bytes(word_add conn (word 592),1032)) s =
           (cr1:num) /\
           read (memory :> bytes(word_add conn (word 1629),27)) s =
           (cr2:num) /\
           read (memory :> bytes(word_add conn (word 1668),28)) s =
           (cr3:num) /\
           read (memory :> bytes(word_add conn (word 1709),3)) s =
           (cr4:num) /\
           read (memory :> bytes(word_add conn (word 1752),40)) s =
           (cr5:num) /\
           read (memory :> bytes(word_add conn (word 1796),300)) s =
           (cr6:num) /\
           read (memory :> bytes(word_add conn (word 2104),16)) s =
           (cr7:num) /\
           read (memory :> bytes(word_add conn (word 2124),1461)) s =
           (cr8:num) /\
           read (memory :> bytes(word_add conn (word 3587),693)) s =
           (cr9:num))`;;

(* The statement: the hypotheses of the strengthened theorem except the     *)
(* three that follow from the facts about the record, and those facts.      *)

let S2N_RI_KEEP_STMT =
  S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_RI_KEEP = S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_RI_RFR_PARTS =
  let vs,bod = strip_forall S2N_RI_KEEP_STMT in
  let hyp,ens = dest_imp bod in
  let f,args = strip_comb ens in
  vs,hyp,f,args;;

let ri_retype tm =
  let (vs,_,_,_) = S2N_RI_RFR_PARTS in
  let vs = vs @ [`f:byte list`; `tl:byte list`; `pt:byte list`; `np:num`;
                 `cn:byte list`] in
  let name v = fst(dest_var v) in
  let tyinst = itlist (fun v acc ->
    try let w = find (fun w -> name w = name v) vs in
        type_match (type_of v) (type_of w) acc
    with Failure _ -> acc) (frees tm) [] in
  inst tyinst tm;;

let S2N_RI_RFR_DERIVED =
 [`~bit 7 (t:byte)`;
  `5 <= LENGTH(APPEND (hb:byte list) (APPEND (ub:byte list)
                       ((inp:num->byte list) (st:num)))) ==>
   SUB_LIST(0,5) (APPEND hb (APPEND ub (inp st))) =
   CONS t (APPEND (tls_u16 (v:int16)) (tls_u16 (len:int16)))`;
  `s2n_record_parse_params_gcc13_O2 (apv:byte) t (hc:bool) (mode:int32)
     (ip:int64) (cp:int64) (spp:int64) = (p:int64)`];;

let S2N_RI_RFR_SCEN =
 [`~((isv:int32) = word 1)`; `(apv:byte) = word 34`;
  `~((c:int64) = word(pc + data_s2n_null_cipher))`;
  `(t:byte) = word TLS_APPLICATION_DATA`; `(v:int16) = word 0x303`;
  `LENGTH(f:byte list) = val(len:int16)`;
  `APPEND (hb:byte list) (APPEND (ub:byte list) ((inp:num->byte list) st)) =
   APPEND (APPEND (CONS t (APPEND (tls_u16 v) (tls_u16 len))) f)
          (tl:byte list)`;
  `LENGTH hb + LENGTH ub <= 5 + val len`; `~bit 21 (cfl:int32)`;
  `(OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option)
     (a:num) (k:byte list) (tls_record_nonce (ivb:byte list)
                              (tls_num(seq:byte list)))
     (CONS t (APPEND (tls_u16 v) (tls_u16 len))) f = SOME(pt:byte list)`;
  `tls_unpad 0 (REVERSE pt) = SOME(cn:byte list,word TLS_APPLICATION_DATA:byte,
                                   np:num)`;
  `(if (mode:int32) = word 1 then (spp:int64) else (cp:int64)) = (p:int64)`];;

let S2N_RI_RFR_STMT =
  let vs,hyp,f,args = S2N_RI_RFR_PARTS in
  let cs = filter (fun c -> not (mem c (map ri_retype S2N_RI_RFR_DERIVED)))
                  (conjuncts hyp) in
  let hyp' = list_mk_conj (cs @ map ri_retype S2N_RI_RFR_SCEN) in
  let ens' = list_mk_comb(f,[el 0 args; el 1 args; ri_retype S2N_RI_RFR_POST;
                             el 3 args]) in
  list_mk_forall(vs @ [`f:byte list`; `tl:byte list`; `pt:byte list`;
                       `np:num`; `cn:byte list`],mk_imp(hyp',ens'));;

let () = if frees S2N_RI_RFR_STMT <> [] then failwith "S2N_RI_RFR_STMT";;

let S2N_RI_HEADER5 = prove
 (`!(h:byte list) f rest.
     LENGTH h = 5 ==> SUB_LIST(0,5) (APPEND (APPEND h f) rest) = h`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM APPEND_ASSOC] THEN
  MP_TAC(ISPECL [`h:byte list`; `APPEND (f:byte list) rest`;
                 `LENGTH(h:byte list)`] SUB_LIST_APPEND_LEFT) THEN
  REWRITE_TAC[LE_REFL; SUB_LIST_LENGTH]);;

let S2N_RI_LENGTH_HEADER = prove
 (`!(t:byte) v len.
     LENGTH(CONS t (APPEND (tls_u16 v) (tls_u16 len))) = 5`,
  REWRITE_TAC[LENGTH; LENGTH_APPEND; LENGTH_TLS_U16] THEN ARITH_TAC);;

let S2N_RI_UNPAD_LENGTH = prove
 (`!(pt:byte list) cn ty np.
     tls_unpad 0 (REVERSE pt) = SOME(cn,ty,np) ==> LENGTH cn < LENGTH pt`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TLS_UNPAD] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
  REWRITE_TAC[LENGTH_REVERSE; LENGTH_APPEND; LENGTH; LENGTH_REPLICATE] THEN
  ARITH_TAC);;

let S2N_RI_SUB_LIST_APPEND_RIGHT = prove
 (`!(l1:A list) l2 i n.
     SUB_LIST(LENGTH l1 + i,n) (APPEND l1 l2) = SUB_LIST(i,n) l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_RI_SUB_LIST_APPEND_LEN = prove
 (`!(l:A list) r. SUB_LIST(0,LENGTH l) (APPEND l r) = l`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; SUB_LIST_CLAUSES]);;

let S2N_RI_CT = prove
 (`!(h:byte list) f tl.
     LENGTH h = 5 ==> SUB_LIST(5,LENGTH f) (APPEND (APPEND h f) tl) = f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:byte list`; `APPEND (f:byte list) tl`; `0`;
                `LENGTH(f:byte list)`] S2N_RI_SUB_LIST_APPEND_RIGHT) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; APPEND_ASSOC; S2N_RI_SUB_LIST_APPEND_LEN]);;

let ri_kept_tac =
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `read X0 s = word 4294967295`)) THEN
  ASM_REWRITE_TAC[];;

let ri_has_var n t = exists (fun v -> fst(dest_var v) = n) (frees t);;

let ri_exp_cond =
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_cond(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "EXP"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let S2N_RI_RFR = prove
 (S2N_RI_RFR_STMT,
  let (_,hyp0,_,_) = S2N_RI_RFR_PARTS in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~bit 7 (t:byte)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `(t:byte) = word TLS_APPLICATION_DATA`
      then SUBST1_TAC th else NO_TAC) THEN
    REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `5 <= LENGTH(APPEND (hb:byte list) (APPEND (ub:byte list)
                        ((inp:num->byte list) (st:num)))) ==>
    SUB_LIST(0,5) (APPEND hb (APPEND ub (inp st))) =
    CONS (t:byte) (APPEND (tls_u16 (v:int16)) (tls_u16 (len:int16)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) =
         `APPEND (hb:byte list) (APPEND (ub:byte list)
            ((inp:num->byte list) (st:num)))`
      then REWRITE_TAC[th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_RI_HEADER5 THEN REWRITE_TAC[S2N_RI_LENGTH_HEADER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_record_parse_params_gcc13_O2 (apv:byte) (t:byte) (hc:bool)
      (mode:int32) (ip:int64) (cp:int64) (spp:int64) = (p:int64)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `(apv:byte) = word 34` then SUBST1_TAC th else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `(t:byte) = word TLS_APPLICATION_DATA`
      then SUBST1_TAC th else NO_TAC) THEN
    REWRITE_TAC[s2n_record_parse_params_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN hyp0
   (fun hth -> MP_TAC(MATCH_MP (SPEC_ALL S2N_RI_KEEP) hth)) THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC S2N_RI_POST_MONO THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  (* too few bytes for the header *)
  ASM_CASES_TAC
   `val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m < 5` THEN
  ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN ri_kept_tac;
    ALL_TAC] THEN
  (* the header and the version are right *)
  SUBGOAL_THEN
   `~(~((est:byte) = word 0) /\
      ~(20 <= val(word 23:byte) /\ val(word 23:byte) <= 23) \/
      ~(est = word 0) /\
      ~(s2n_record_version_gcc13_O2 (word 771:int16) =
        (if val(word 34:byte) <= 33 then word 34 else word 33)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_record_version_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the record is not all there *)
  ASM_CASES_TAC
   `val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m <
    5 + val(len:int16)` THEN
  ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN ri_kept_tac;
    ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN ri_kept_tac; ALL_TAC] THEN
  (* the record is there: the plaintext and its type *)
  FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const("s2n_read_full_record_open_gcc13_O2",_),_) ->
        STRIP_ASSUME_TAC(REWRITE_RULE[s2n_read_full_record_open_gcc13_O2;
          ASSUME `~((c:int64) = word(pc + data_s2n_null_cipher))`] th)
    | _ -> NO_TAC) THEN
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) &&
       (ri_has_var "OPEN" (concl th) ||
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "tls_unpad"))
            (concl th))
    then REWRITE_RULE[ASSUME `(t:byte) = word TLS_APPLICATION_DATA`;
                      ASSUME `(v:int16) = word 0x303`] th
    else th) THEN
  SUBGOAL_THEN
   `SUB_LIST(5,val(len:int16))
      (APPEND (APPEND (CONS (word 23:byte) (APPEND (tls_u16 (word 771:int16))
                                                   (tls_u16 len))) f) tl) =
    f`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `LENGTH(f:byte list) = val(len:int16)`)] THEN
    MATCH_MP_TAC S2N_RI_CT THEN REWRITE_TAC[S2N_RI_LENGTH_HEADER];
    ALL_TAC] THEN
  SUBGOAL_THEN `pt':byte list = pt` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      ri_has_var "OPEN" (concl th) && is_eq(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "SUB_LIST"))
          (concl th))) THEN
    ASM_REWRITE_TAC[option_INJ] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `pt':byte list = pt`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_cond(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "tls_unpad"))
        (concl th))) THEN
  ASM_CASES_TAC `16401 < LENGTH(pt:byte list)` THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THENL
   [STRIP_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN ri_kept_tac;
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `cn':byte list`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ty:byte`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `np':num`)) THEN
  ASM_CASES_TAC `2 EXP 14 < LENGTH(cn:byte list)` THEN
  ASM_REWRITE_TAC[] THENL
   [ri_exp_cond THEN
    DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN ri_kept_tac;
    ALL_TAC] THEN
  ri_exp_cond THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_RI_UNPAD_LENGTH o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "tls_unpad"))
        (concl th) &&
    rand(concl th) = `SOME(cn:byte list,word 23:byte,np:num)`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `LENGTH(pt:byte list) = val(len:int16) - 16`)) THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The first n bytes of a list of bytes read from memory                     *)
(* ------------------------------------------------------------------------- *)

let S2N_RI_PREFIX_BYTES = prove
 (`!(a:int64) (l:byte list) n s.
     read (memory :> bytelist(a,LENGTH l)) s = l /\ n <= LENGTH l
     ==> read (memory :> bytes(a,n)) s = num_of_bytelist(SUB_LIST(0,n) l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:byte list`; `n:num`] SUB_LIST_TOPSPLIT) THEN
  ABBREV_TAC `l1 = SUB_LIST(0,n) (l:byte list)` THEN
  ABBREV_TAC `l2 = SUB_LIST(n,LENGTH(l:byte list) - n) l` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(l1:byte list) = n` ASSUME_TAC THENL
   [EXPAND_TAC "l1" THEN
    ASM_SIMP_TAC[LENGTH_SUB_LIST; ARITH_RULE `n <= m ==> MIN n (m - 0) = n`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(a,LENGTH(APPEND l1 l2))) s = APPEND l1 l2`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[read_bytelist_append] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `l1:byte list` &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "bytelist"))
        (concl th))) THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Values of small words and of sums of addresses                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RI_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_RI_VAL_ADD64 = prove
 (`!(b:int64) k. val b + k < 2 EXP 64
                 ==> val(word_add b (word k)) = val b + k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_RI_NONZERO_ADD = prove
 (`!(b:int64) k. ~(b = word 0) /\ val b + k < 2 EXP 64
                 ==> ~(word_add b (word k) = word 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `k:num`] S2N_RI_VAL_ADD64) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_add b (word k):int64) = 0` MP_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ASSUME `~(b:int64 = word 0)`) THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The size of the output blob: the CSEL (unsigned lower or same) of the    *)
(* available bytes c and the room sz, as the code stores its low half.      *)
(* ------------------------------------------------------------------------- *)

let S2N_RI_ZX64 = prove
 (`!c. c < 2 EXP 32 ==> val(word_zx(word c:int32):int64) = c`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `c MOD 2 EXP 32 = c` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2 EXP 32` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_RI_BLOBSIZE_CONS = prove
 (`!(c:num) (sz:int64).
     c < 2 EXP 32 /\ c <= val sz
     ==> word_zx(if ~(val sz <= val(word_zx(word c:int32):int64) /\
                      ~(val(word_sub (word_zx(word c:int32):int64) sz) = 0))
                 then word_zx(word c:int32):int64 else sz):int32 = word c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_RI_ZX64) THEN
  ABBREV_TAC `x = word_zx(word c:int32):int64` THEN
  SUBGOAL_THEN
   `~(val(sz:int64) <= val(x:int64) /\ ~(val(word_sub x sz) = 0))`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `val(sz:int64) <= val(x:int64)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x:int64 = sz` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "x" THEN REWRITE_TAC[WORD_ZX_ZX_32_64]);;

let S2N_RI_BLOBSIZE_PART = prove
 (`!(c:num) (sz:int64).
     c < 2 EXP 32 /\ val sz < c
     ==> word_zx(if ~(val sz <= val(word_zx(word c:int32):int64) /\
                      ~(val(word_sub (word_zx(word c:int32):int64) sz) = 0))
                 then word_zx(word c:int32):int64 else sz):int32 =
         word(val sz)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_RI_ZX64) THEN
  ABBREV_TAC `x = word_zx(word c:int32):int64` THEN
  SUBGOAL_THEN
   `~(~(val(sz:int64) <= val(x:int64) /\ ~(val(word_sub x sz) = 0)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
    SUBGOAL_THEN `~(x:int64 = sz)` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[word_zx]);;

let S2N_RI_ZERO_ADD = prove
 (`!y:N word. word_add (word 0) y = y`,
  GEN_TAC THEN ONCE_REWRITE_TAC[WORD_ADD_SYM] THEN REWRITE_TAC[WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* Fields of the connection inside the regions that s2n_read_full_record     *)
(* keeps (as in s2n_shutdown_proof.ml): a field as a function of the region. *)
(* ------------------------------------------------------------------------- *)

let S2N_RI_SUBBYTES = prove
 (`!(a:int64) n k l s.
     k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         (read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_RI_SUBFIELD = prove
 (`!(a:int64) n k s.
     (k + 8 <= n
      ==> read (memory :> bytes64(word_add a (word k))) s =
          word((read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD
               2 EXP (8 * 8))) /\
     (k + 4 <= n
      ==> read (memory :> bytes32(word_add a (word k))) s =
          word((read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD
               2 EXP (8 * 4))) /\
     (k + 1 <= n
      ==> read (memory :> bytes8(word_add a (word k))) s =
          word((read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD
               2 EXP (8 * 1)))`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; READ_COMPONENT_COMPOSE; asword;
              through; read] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_SIMP_TAC[S2N_RI_SUBBYTES]);;

(* region offset b, region length n, field offset a, field size *)

let s2n_ri_fields =
 [0,576,8,8; 0,576,0,1; 0,576,160,1;
  1629,27,1632,8;
  3587,693,4160,8; 3587,693,4192,4];;

let s2n_ri_field_th s (b,n,a,sz) =
  let reg = if b = 0 then `conn:int64`
            else mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
                         mk_comb(`word:num->int64`,mk_small_numeral b)) in
  let th = SPECL [reg; mk_small_numeral n; mk_small_numeral(a - b); s]
                 S2N_RI_SUBFIELD in
  let idx = assoc sz [8,0; 4,1; 1,2] in
  let th1 = el idx (CONJUNCTS th) in
  let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
  let th3 = CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV
             (REWR_CONV(GSYM WORD_ADD_ASSOC) ORELSEC ALL_CONV))) th2 in
  CONV_RULE(LAND_CONV(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
                                   WORD_ADD_0] THENC
                      DEPTH_CONV NUM_ADD_CONV) THENC
            RAND_CONV(DEPTH_CONV NUM_RED_CONV)) th3;;

(* At s: the relations between the values of the fields and their regions  *)

let S2N_RI_RELS_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let one f =
      let th = s2n_ri_field_th s f in
      let l = lhand(concl th) in
      try
        let fth = snd(find (fun (_,t) -> is_eq(concl t) && lhand(concl t) = l)
                           asl) in
        let th' = TRANS (SYM fth) th in
        let th'' = REWRITE_RULE(map snd (filter (fun (_,t) ->
                     is_eq(concl t) &&
                     can (find_term (fun x -> is_const x &&
                       fst(dest_const x) = "bytes")) (lhand(concl t)))
                     asl)) th' in
        ASSUME_TAC(SYM th'')
      with Failure _ -> ALL_TAC in
    MAP_EVERY one s2n_ri_fields);;

(* At s: the facts about the fields, from the facts about their regions     *)

let S2N_RI_FIELDS_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let one f =
      let th = s2n_ri_field_th s f in
      let regth = REWRITE_RULE(map snd (filter (fun (_,t) ->
                     is_eq(concl t) &&
                     can (find_term (fun x -> is_const x &&
                       fst(dest_const x) = "bytes")) (lhand(concl t)))
                     asl)) th in
      let th' = REWRITE_RULE(map snd (filter (fun (_,t) ->
                  is_eq(concl t) &&
                  can (find_term (fun x -> is_const x &&
                    fst(dest_const x) = "MOD")) (lhand(concl t)))
                  asl)) regth in
      if can (find_term (fun x -> is_const x && fst(dest_const x) = "MOD"))
             (rand(concl th'))
      then ALL_TAC else ASSUME_TAC th' in
    MAP_EVERY one s2n_ri_fields);;

(* ------------------------------------------------------------------------- *)
(* The regions of the fields of the peer in prm (the IV at ivp, the MAC     *)
(* state at mac, the sequence number at seqp and the AEAD context pointer   *)
(* at key + 8) are disjoint from each region that prm is disjoint from      *)
(* (as in s2n_shutdown_proof.ml).                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_RI_NONOVERLAPPING_SUB = prove
 (`!(a:int64) m i n (x:int64) k.
     nonoverlapping (a,m) (x,k) /\ i + n <= m
     ==> nonoverlapping (word_add a (word i),n) (x,k) /\
         nonoverlapping (x,k) (word_add a (word i),n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[NONOVERLAPPING_SYM]
   `nonoverlapping (p:int64,n) (q,k) ==>
    nonoverlapping (p,n) (q,k) /\ nonoverlapping (q,k) (p,n)`) THEN
  MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`; `x:int64`; `k:num`] THEN
  ASM_REWRITE_TAC[CONTAINED_REFL] THEN
  REWRITE_TAC[contained] THEN CONTAINED_TAC);;

let S2N_RI_PEER_SUB = prove
 (`!mode (p:int64) a b n (x:int64) k.
     a + n <= s2n_crypto_parameters_size /\
     b + n <= s2n_crypto_parameters_size /\
     nonoverlapping (p,s2n_crypto_parameters_size) (x,k)
     ==> nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode p a b,n) (x,k) /\
         nonoverlapping (x,k) (s2n_record_parse_peer_gcc13_O2 mode p a b,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  MATCH_MP_TAC S2N_RI_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `s2n_crypto_parameters_size:num` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RI_PEER_ADD = prove
 (`!mode (p:int64) a b c.
     word_add (s2n_record_parse_peer_gcc13_O2 mode p a b) (word c) =
     s2n_record_parse_peer_gcc13_O2 mode p (a + c) (b + c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let S2N_RI_PEER_FACTS_TAC =
  let pp = `prm:int64,952` in
  let fields =
   [`ivp:int64`,(`904`,`920`,`12`);
    `mac:int64`,(`40`,`472`,`432`);
    `seqp:int64`,(`936`,`944`,`8`);
    `word_add (key:int64) (word 8)`,(`16`,`32`,`8`)] in
  let peq (asl:(string*thm)list) x =
    snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && rand c = x &&
      (match strip_comb(lhand c) with
         (Const("s2n_record_parse_peer_gcc13_O2",_),_) -> true
       | _ -> false)) asl) in
  let le a n =
    EQT_ELIM(NUM_REDUCE_CONV
      (mk_binop `(<=):num->num->bool` (mk_binop `(+):num->num->num` a n)
                `952`)) in
  W(fun (asl,w) ->
    let regths = mapfilter (fun (_,th) ->
      let c = concl th in
      match strip_comb c with
        (Const("nonoverlapping",_),[l;r]) ->
          if l = pp then th
          else if r = pp then ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th
          else failwith ""
      | _ -> failwith "") asl in
    let one (x,(a,b,n)) =
      let eqth =
        match x with
          Comb(Comb(Const("word_add",_),key),_) ->
            let th = peq asl key in
            let th1 = AP_THM (AP_TERM `word_add:int64->int64->int64` th)
                        `word 8:int64` in
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_RI_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      MAP_EVERY (fun rth ->
        let r = rand(concl rth) in
        let th = SPECL [mode; `prm:int64`; a; b; n; fst(dest_pair r);
                        snd(dest_pair r)] S2N_RI_PEER_SUB in
        let th1 = REWRITE_RULE[eqth] th in
        let th2 = MP th1 (CONJ (le a n) (CONJ (le b n) rth)) in
        STRIP_ASSUME_TAC th2) regths in
    MAP_EVERY one fields);;

(* The fields of the peer are disjoint from each other and from the        *)
(* cipher suite pointer at prm (for the facts kept across the writes of    *)
(* s2n_read_full_record to the MAC state and the sequence number)          *)

let S2N_RI_PEER_DISJ = prove
 (`!mode (prm:int64).
     nonoverlapping (prm,952) (word 0,1)
     ==> nonoverlapping (prm,8)
          (s2n_record_parse_peer_gcc13_O2 mode prm 40 472,432) /\
         nonoverlapping (prm,8)
          (s2n_record_parse_peer_gcc13_O2 mode prm 936 944,8) /\
         nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode prm 904 920,12)
          (s2n_record_parse_peer_gcc13_O2 mode prm 40 472,432) /\
         nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode prm 904 920,12)
          (s2n_record_parse_peer_gcc13_O2 mode prm 936 944,8) /\
         nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode prm 16 32,8)
          (s2n_record_parse_peer_gcc13_O2 mode prm 40 472,432) /\
         nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode prm 16 32,8)
          (s2n_record_parse_peer_gcc13_O2 mode prm 936 944,8)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  COND_CASES_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let S2N_RI_PEER_DISJ_TAC =
  W(fun (asl,w) ->
    let peq x =
      snd(find (fun (_,th) ->
        let c = concl th in
        is_eq c && rand c = x &&
        (match strip_comb(lhand c) with
           (Const("s2n_record_parse_peer_gcc13_O2",_),_) -> true
         | _ -> false)) asl) in
    let kth = peq `key:int64` in
    let k8 = CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_RI_PEER_ADD] THENC
                                  DEPTH_CONV NUM_ADD_CONV))
               (AP_THM (AP_TERM `word_add:int64->int64->int64` kth)
                       `word 8:int64`) in
    let mode = el 0 (snd(strip_comb(lhand(concl kth)))) in
    let nz = snd(find (fun (_,th) ->
      concl th = `nonoverlapping (prm:int64,952) (word 0,1)`) asl) in
    let th = MP (SPECL [mode; `prm:int64`] S2N_RI_PEER_DISJ) nz in
    let th' = REWRITE_RULE[peq `mac:int64`; peq `seqp:int64`;
                           peq `ivp:int64`; k8] th in
    STRIP_ASSUME_TAC th');;

(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC with a hook (a tactic that drops the assumptions   *)
(* that are not needed afterwards) between the discharge of the precondition *)
(* and the big step, whose update of every memory fact over every region of  *)
(* the frame of the callee dominates its time.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_RI_BIGSTEP_TAC =
  let lemma = prove
   (`P s /\ (!s':S. Q s' /\ C s s' ==> eventually step R s')
     ==> ensures step P Q C ==> eventually step R s`,
    STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [ensures] THEN
    DISCH_THEN(MP_TAC o SPEC `s:S`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[]
     `(!s:S. eventually step P s ==> eventually step Q s)
      ==> eventually step P s ==> eventually step Q s`) THEN
    GEN_REWRITE_TAC I [EVENTUALLY_IMP_EVENTUALLY] THEN
    ASM_REWRITE_TAC[]) in
  fun hook (execth1,_) sname (asl,w) ->
    let sv = mk_var(sname,type_of(rand(rand w))) in
    (GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
      (!simulation_precanon_thms) THEN
     MATCH_MP_TAC lemma THEN CONJ_TAC THENL
      [BETA_TAC THEN ASM_REWRITE_TAC[];
       hook THEN
       BETA_TAC THEN X_GEN_TAC sv THEN
       REPEAT(DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
       GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
       GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
       GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
       GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
       CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
       REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT_GEN_ALPHA_TAC THEN
       NONSELFMODIFYING_STATE_UPDATE_TAC
        (MATCH_MP aligned_bytes_loaded_update execth1) THEN
       ASSUMPTION_STATE_UPDATE_TAC THEN
       MAYCHANGE_STATE_UPDATE_TAC THEN
       DISCH_THEN(K ALL_TAC) THEN
       DISCARD_OLDSTATE_TAC sname])
    (asl,w);;

let S2N_RI_SIM_TAC (lenth,execth,subth) hook =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_RI_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      (NONOVERLAPPING_TAC ORELSE
       DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
       DISJ2_TAC THEN NONOVERLAPPING_TAC ORELSE
       (ARITH_TAC THEN NO_TAC));
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    S2N_RI_BIGSTEP_TAC hook execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          FAIL_TAC "S2N_RI_SIM_TAC: could not discharge the precondition");;

(* The hook: drop the memory facts about the stack-independent state that    *)
(* are not needed after the call, and the nonoverlapping facts that do not   *)
(* concern the stack, the flag block, the configuration and the code of the  *)
(* callback.                                                                 *)

let ri_is_memfact c =
  is_eq c &&
  (match lhand c with
     Comb(Comb(Const("read",_),
               Comb(Comb(Const(":>",_),Const("memory",_)),_)),_) -> true
   | _ -> false);;

let ri_keep_offsets =
  map layout ["got_tls_get_addr"; "got_memmove"; "got_memset";
              "got_nanosleep"; "got_RAND_public_bytes"; "got_clock_gettime";
              "data_s_s2n_stack_traces_enabled"];;

let ri_mem_needed c =
  let l = lhand c in
  free_in `word_add (conn:int64) (word 8)` l ||
  free_in `word_add (conn:int64) (word 160)` l ||
  free_in `word_add (conn:int64) (word 1744)` l || free_in `buf:int64` l ||
  free_in `stackpointer:int64` l || free_in `blocked:int64` l ||
  free_in `cfg:int64` l || free_in `cb:int64` l || free_in `ea:int64` l ||
  (free_in `pc:num` l &&
   exists (fun n -> can (find_term (fun t -> is_numeral t &&
                          (try dest_small_numeral t = n
                           with Failure _ -> false))) l)
          ri_keep_offsets);;

let ri_nov_needed c =
  free_in `stackpointer:int64` c || free_in `blocked:int64` c ||
  free_in `cfg:int64` c || free_in `cb:int64` c || free_in `pc:num` c ||
  free_in `ea:int64` c;;

let S2N_RI_DROP_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in
    (ri_is_memfact c && not(ri_mem_needed c)) ||
    (ri_is_nov c && not(ri_nov_needed c)))));;

(* the call of s2n_read_full_record *)

let ri_rfr_vars = fst(strip_forall(concl S2N_RI_RFR));;

let ri_rfr_overrides =
 [("rt", `word_add stackpointer (word 4715):int64`);
  ("ssl2", `word_add stackpointer (word 4716):int64`);
  ("apv", `word 34:byte`);
  ("hc", `s2n_handshake_is_complete_gcc13_O2 (sm:int32) (hs12:num)
            (sm12:num) (val(htype:int32)) (val(mn:int32)) \/
          bit 20 (cfl:int32)`);
  ("p", `prm:int64`);
  ("ictx", `word 0:int64`); ("ikctx", `word 0:int64`);
  ("octx", `word 0:int64`); ("okctx", `word 0:int64`);
  ("mkey", `[]:byte list`);
  ("mds", `(\n:num. word 0:int64)`);
  ("H", `(\n:num l:byte list. l)`);
  ("HL", `(\n:num. 0)`);
  ("mdf", `read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s`);
  ("szf", `read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s`);
  ("fnf", `read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s`);
  ("xff", `read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s`);
  ("cpf", `read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s`);
  ("duf", `read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s`);
  ("sk", `0`);
  ("mdr", `(\a:num b:int64 c:num d:byte list. F)`);
  ("returnaddress", `read X30 s`); ("stackpointer", `read SP s`);
  ("sid0", `sidlen:byte`)];;

let ri_rfr_ilist =
  map (fun v -> try assoc (fst(dest_var v)) ri_rfr_overrides
                with Failure _ -> v) ri_rfr_vars;;

let S2N_RI_RFR_SIM = ri_sim S2N_RI_RFR;;

let S2N_RI_NOV_ALL_TAC =
  USE_THEN "disj" (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* The load of s2n_errno after a failed read (7dbdc): the contents of the   *)
(* thread-local block are not known after the call, so a ghost e names them *)

let ri_errno_load k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let tm = vsubst[s,`s:armstate`]
    `?e:int32. read (memory :> bytes32(word_add tlsb (word 32))) s = e` in
  SUBGOAL_THEN tm STRIP_ASSUME_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  ARM_STEPS_TAC (ri_ex()) [k];;

let ri_subs_F0 =
  ri_subs_C @ [layout "s2n_recv_impl" + 716, ri_errno_load];;

(* ------------------------------------------------------------------------- *)
(* The facts about the lengths and addresses that the calls after a          *)
(* successful read of the first record are given, with off the offset of     *)
(* the record in buffer_in (an abbreviation of (val brc + 5) - val hwc).     *)
(* ------------------------------------------------------------------------- *)

let S2N_RI_PRECALL_TAC =
  SUBGOAL_THEN
   `val(len:int16) < 2 EXP 16 /\ val(bdata:int64) + off < 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(cn:byte list) < 2 EXP 32` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_zx(len:int16):int32) = val len` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_add (bdata:int64) (word off)) = val bdata + off`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RI_VAL_ADD64 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add (bdata:int64) (word off) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RI_NONZERO_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word 0:int32) = 0` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word 5:int32) = 5` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~bit 0 (word 4:byte)` ASSUME_TAC THENL
   [REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add (conn:int64) (word 1712) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RI_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add (conn:int64) (word 1624) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RI_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(bdata:int64) + off) + val(len:int16) <= 2 EXP 64`
  ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(LENGTH(cn:byte list) = 0)` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC];;

let S2N_RI_PRECALL_CONS_TAC =
  SUBGOAL_THEN `val(word(LENGTH(cn:byte list)):int32) = LENGTH cn`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RI_VAL_WORD32 THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let S2N_RI_PRECALL_PART_TAC =
  SUBGOAL_THEN `val(sz:int64) < LENGTH(cn:byte list)` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(sz:int64) < 2 EXP 32` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word(val(sz:int64)):int32) = val sz`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RI_VAL_WORD32 THEN ASM_REWRITE_TAC[]; ALL_TAC];;

(* The facts about the user buffer, from ~bit 63 sz, into the folded ones *)

let S2N_RI_BUF_FACTS_TAC =
  FIRST_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~bit 63 (sz:int64)` then
      let th' = MP th (ASSUME `~bit 63 (sz:int64)`) in
      let cs = CONJUNCTS(REWRITE_RULE[ALL] th') in
      USE_THEN "disj" (fun d ->
        LABEL_TAC "disj" (end_itlist CONJ (CONJUNCTS d @ cs)))
    else NO_TAC);;

(* The output blob size: the CSEL resolved by a lemma *)

let ri_blobsize_fix lem =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && ri_is_memfact c &&
       can (find_term (fun t -> is_numeral t &&
                        (try dest_small_numeral t = 4736
                         with Failure _ -> false))) (lhand c)
    then REWRITE_RULE[WORD_SUB_0; WORD_ZX_ZX_32_64; lem] th else th);;

(* The call of s2n_stuffer_erase_and_read: the hook keeps the facts about   *)
(* the connection and the user buffer                                       *)

let ri_mem_needed2 c =
  ri_mem_needed c || free_in `conn:int64` (lhand c) ||
  free_in `buf:int64` (lhand c);;

let ri_nov_needed2 c =
  ri_nov_needed c ||
  (free_in `conn:int64` c &&
   (free_in `tlsb:int64` c || free_in `buf:int64` c ||
    free_in `bdata:int64` c));;

let S2N_RI_DROP2_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in
    (ri_is_memfact c && not(ri_mem_needed2 c)) ||
    (ri_is_nov c && not(ri_nov_needed2 c)))));;

let S2N_RI_ER =
  S2N_RI_SIM_TAC (ri_lth, ri_ex (),
    S2N_STUFFER_ERASE_AND_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   S2N_RI_DROP2_TAC;;

let ri_er_ilist nterm xterm =
 [`word_add conn (word 1712):int64`; `word_add stackpointer (word 4728):int64`;
  `buf:int64`; nterm; `word_add (bdata:int64) (word off):int64`;
  `word_zx(len:int16):int32`; `word 0:int32`;
  `word(LENGTH(cn:byte list)):int32`; xterm; `pc:num`; `read X30 s`;
  `read SP s`; `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`;
  `ea:int64`; `el:num`; `ev:num`];;

let ri_er_cons k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  ri_blobsize_fix
   (MP (SPECL [`LENGTH(cn:byte list)`; `sz:int64`] S2N_RI_BLOBSIZE_CONS)
       (CONJ (ASSUME `LENGTH(cn:byte list) < 2 EXP 32`)
             (ASSUME `LENGTH(cn:byte list) <= val(sz:int64)`))) THEN
  S2N_RI_NOV_ALL_TAC THEN
  SUBGOAL_THEN (vsubst[s,`s:armstate`]
   `read (memory :> bytes(word_add (word_add (bdata:int64) (word off))
       (word(val(word 0:int32))),val(word(LENGTH(cn:byte list)):int32))) s =
    num_of_bytelist(SUB_LIST(0,LENGTH cn) cn)`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_ADD_0] THEN
    MATCH_MP_TAC S2N_RI_PREFIX_BYTES THEN ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN (vsubst[s,`s:armstate`]
   `read (memory :> bytes(word_add (bdata:int64) (word off),
                          LENGTH(cn:byte list))) s =
    num_of_bytelist(SUB_LIST(0,LENGTH cn) cn)`) ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0]; ALL_TAC] THEN
  S2N_RI_ER (ri_er_ilist `word(LENGTH(cn:byte list)):int32`
              `num_of_bytelist(SUB_LIST(0,LENGTH(cn:byte list)) cn)`) k THEN
  S2N_RI_NOV_DROP_TAC;;

let ri_er_part k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  ri_blobsize_fix
   (MP (SPECL [`LENGTH(cn:byte list)`; `sz:int64`] S2N_RI_BLOBSIZE_PART)
       (CONJ (ASSUME `LENGTH(cn:byte list) < 2 EXP 32`)
             (ASSUME `val(sz:int64) < LENGTH(cn:byte list)`))) THEN
  S2N_RI_NOV_ALL_TAC THEN
  SUBGOAL_THEN (vsubst[s,`s:armstate`]
   `read (memory :> bytes(word_add (word_add (bdata:int64) (word off))
       (word(val(word 0:int32))),val(word(val(sz:int64)):int32))) s =
    num_of_bytelist(SUB_LIST(0,val sz) cn)`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_ADD_0] THEN
    MATCH_MP_TAC S2N_RI_PREFIX_BYTES THEN ASM_REWRITE_TAC[] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (vsubst[s,`s:armstate`]
   `read (memory :> bytes(word_add (bdata:int64) (word off),
                          val(sz:int64))) s =
    num_of_bytelist(SUB_LIST(0,val sz) cn)`) ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0]; ALL_TAC] THEN
  S2N_RI_ER (ri_er_ilist `word(val(sz:int64)):int32`
              `num_of_bytelist(SUB_LIST(0,val(sz:int64)) cn)`) k THEN
  S2N_RI_NOV_DROP_TAC;;

(* After the call: the conditional postcondition resolved (the reads of the  *)
(* stuffer are in range), and for a partial read the facts about the words   *)
(* that the branches of the code after it test                               *)

let ri_cond_fact th =
  match concl th with
    Comb(Comb(Comb(Const("COND",_),_),_),_) -> true | _ -> false;;

let ri_er_cons_h k =
  ri_er_cons k THEN
  FIRST_X_ASSUM(MP_TAC o check ri_cond_fact) THEN
  REWRITE_TAC[ADD_CLAUSES; LT_REFL; S2N_RI_ZERO_ADD] THEN STRIP_TAC;;

let ri_er_part_h k =
  ri_er_part k THEN
  SUBGOAL_THEN `~(LENGTH(cn:byte list) < val(sz:int64))` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check ri_cond_fact) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; LT_REFL; S2N_RI_ZERO_ADD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_zx(word(val(sz:int64)):int32):int64 = sz` ASSUME_TAC THENL
   [REWRITE_TAC[word_zx] THEN ASM_SIMP_TAC[S2N_RI_VAL_WORD32; WORD_VAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word(LENGTH(cn:byte list)):int32 = word(val(sz:int64)))`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word(LENGTH(cn:byte list)):int32 = word_zx(sz:int64))`
  ASSUME_TAC THENL
   [REWRITE_TAC[word_zx] THEN ASM_REWRITE_TAC[]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_record_wipe (after the stream has been consumed): the     *)
(* hook keeps the facts about the stack, the configuration and the user      *)
(* buffer                                                                    *)
(* ------------------------------------------------------------------------- *)

let ri_nov_needed3 c =
  ri_nov_needed c || free_in `buf:int64` c ||
  (free_in `conn:int64` c &&
   (free_in `tlsb:int64` c || free_in `bdata:int64` c));;

let S2N_RI_DROP3_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in
    (ri_is_memfact c && not(ri_mem_needed c)) ||
    (ri_is_nov c && not(ri_nov_needed3 c)))));;

let S2N_RI_WP =
  S2N_RI_SIM_TAC (ri_lth, ri_ex (),
    S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   S2N_RI_DROP3_TAC;;

let ri_wipe_ilist =
 [`conn:int64`; `word_add conn (word 1624):int64`; `word 5:int32`;
  `read (memory :> bytes8(word_add conn (word 1668))) s`;
  `word_add (bdata:int64) (word off):int64`; `word_zx(len:int16):int32`;
  `word 4:byte`; `word(off + val(len:int16)):int32`;
  `word(val(bwc:int32) + m):int32`; `word_or (bfl:byte) (word 4)`;
  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `msf:int64`;
  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let ri_wipe k =
  S2N_RI_NOV_ALL_TAC THEN S2N_RI_WP ri_wipe_ilist k THEN
  S2N_RI_NOV_DROP_TAC THEN
  SUBGOAL_THEN
   `val(word_zx(word(LENGTH(cn:byte list)):int32):int64) = LENGTH cn`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RI_ZX64 THEN ASM_REWRITE_TAC[]; ALL_TAC];;

(* The end of the path of a consumed record: the return, with the frame of   *)
(* the callees subsumed by that of the statement (the sizes abbreviated, as  *)
(* the containment ignores facts about val), and the facts of the post       *)

let ri_pth = prove
 (`(R:A->B->bool) s s' ==> R subsumed R' ==> R' s s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let S2N_RI_FRAME_TAC =
  FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP ri_pth o
               check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN CONV_TAC S2N_STACK_ADDR_CONV THEN
  ABBREV_TAC `szv = val(sz:int64)` THEN
  ABBREV_TAC `bsz = val(bsize:int32)` THEN
  ABBREV_TAC `lenv = val(len:int16)` THEN
  SUBSUMED_MAYCHANGE_TAC;;

let S2N_RI_FINAL2_TAC fin frame =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
    GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
    CONJ_TAC THENL [fin; frame]);;

(* The facts of the post for a consumed record *)

let S2N_RI_CONS_FACTS_TAC =
  ASM_REWRITE_TAC[MIN] THEN DISJ2_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[word_zx] THEN ASM_SIMP_TAC[S2N_RI_VAL_WORD32];
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES; SUB_LIST_LENGTH] THEN
    ASM_REWRITE_TAC[SUB_LIST_LENGTH]];;

let S2N_RI_CONS_FRAME_TAC = S2N_RI_FRAME_TAC;;

(* and for a partial one (the first sz bytes) *)

let S2N_RI_PART_FACTS_TAC =
  ASM_REWRITE_TAC[MIN; WORD_VAL] THEN DISJ2_TAC THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN CONJ_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST; SUB_0] THEN S2N_VAL_ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC];;

let S2N_RI_PART_FRAME_TAC =
  SUBGOAL_THEN `off + val(sz:int64) <= val(bsize:int32)` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  S2N_RI_FRAME_TAC;;

(* ------------------------------------------------------------------------- *)
(* The failure of the read of the first record: the error is blocked (the    *)
(* result is -1), or else s2n_allowed_to_cache_connection is called and the  *)
(* cache_delete callback of the configuration if it says so (the result is   *)
(* -1 in all the cases).                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_RI_AL =
  S2N_RI_SIM_TAC (ri_lth, ri_ex (),
    S2N_ALLOWED_TO_CACHE_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   S2N_RI_DROP_TAC;;

let ri_ghost_fact name ty rdtm k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let v = mk_var(name,ty) in
  let tm = mk_exists(v,mk_eq(vsubst[s,`s:armstate`] rdtm,v)) in
  SUBGOAL_THEN tm STRIP_ASSUME_TAC THENL [MESON_TAC[]; ALL_TAC];;

let ri_alcall k =
  ri_ghost_fact "cov" `:byte`
   `read (memory :> bytes8(word_add conn
      (word s2n_connection__client_cert_auth_type_overridden))) s` k THEN
  ri_ghost_fact "ctype" `:int32`
   `read (memory :> bytes32(word_add conn
      (word s2n_connection__client_cert_auth_type))) s` k THEN
  ri_ghost_fact "mode2" `:int32`
   `read (memory :> bytes32(word_add conn
      (word s2n_connection__mode))) s` k THEN
  S2N_RI_AL [`conn:int64`; `cfg:int64`; `cov:byte`; `ctype:int32`;
             `mode2:int32`; `fov:byte`; `ftype:int32`; `fflags:byte`;
             `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
             `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
  ASM_CASES_TAC
   `s2n_client_auth_type_gcc13_O2 (cov:byte) (ctype:int32) (fov:byte)
      (ftype:int32) (mode2:int32) = word 0 /\ bit 3 (fflags:byte)` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    lhand(concl th) = mk_comb(`read X0:armstate->int64`,
                              mk_var("s"^string_of_int k,`:armstate`)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

let ri_subs_F1 =
  ri_subs_F0 @
  [layout "s2n_allowed_to_cache_connection", ri_alcall];;

(* The call of the callback through its contract *)

let ri_callback_tac name ilist0 n =
  let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
  and svar0 = mk_var("s",`:armstate`) in
  let ilist = map (vsubst[svar,svar0]) ilist0 in
  REMOVE_THEN name (fun th ->
    MP_TAC(SPECL ilist th) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst (ri_ex())] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC (ri_ex()) ("s"^string_of_int n) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC));;

let ri_callback =
  SUBGOAL_THEN `bit 3 (fflags:byte) /\ ~(sidlen:byte = word 0)`
   (fun anth ->
     USE_THEN "cbc" (fun th -> LABEL_TAC "cbk"
       (REWRITE_RULE
         [s2n_process_alert_fragment_cache_delete_contract_gcc13_O2]
         (MP th anth)))) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  W(fun (asl,w) ->
    let k = int_of_string(let sn = fst(dest_var(rand w)) in
              String.sub sn 1 (String.length sn - 1)) + 1 in
    ri_callback_tac "cbk"
     [`read X0 s`; `read X1 s`; `read X2 s`; `read X3 s`; `read X30 s`;
      `read SP s`] k);;

let rec S2N_RI_GO_ALL_TAC stops subs =
  S2N_RI_GOS_TAC stops subs 20 THEN
  W(fun gl ->
    let v = try S2N_RI_PC_VALUE gl with Failure _ -> `F` in
    if v = `cdel:int64` then ri_callback THEN S2N_RI_GO_ALL_TAC stops subs
    else ALL_TAC);;

(* The failure branch after the call of s2n_read_full_record *)

let ri_zx_rws = S2N_RI_ZX0 :: S2N_RI_PC_RWS;;

let S2N_RI_F_FAIL =
  S2N_RI_GOS_TAC [] ri_subs_F0 3 THEN
  ASM_CASES_TAC `(e:int32) = word 201326592` THENL
   [(* the error is blocked *)
    S2N_PC_TAC S2N_RI_PC_RWS THEN S2N_RI_GOS_TAC [] ri_subs_F1 5 THEN
    S2N_FINAL_TAC;
    (* the call of s2n_allowed_to_cache_connection *)
    S2N_PC_TAC S2N_RI_PC_RWS THEN S2N_RI_GOS_TAC [] ri_subs_F1 3 THENL
     [ASM_CASES_TAC `sidlen:byte = word 0` THENL
       [S2N_PC_TAC ri_zx_rws THEN S2N_RI_GOS_TAC [] ri_subs_F1 5 THEN
        S2N_FINAL_TAC;
        S2N_PC_TAC ri_zx_rws THEN S2N_RI_GO_ALL_TAC [] ri_subs_F1 THEN
        S2N_FINAL_TAC];
      S2N_PC_TAC ri_zx_rws THEN S2N_RI_GO_ALL_TAC [] ri_subs_F1 THEN
      S2N_FINAL_TAC]];;

(* ------------------------------------------------------------------------- *)
(* The successful read of the first record: the plaintext cn is copied to    *)
(* the user buffer, all of it (the record is consumed: s2n_record_wipe, the  *)
(* result is its length and blocked becomes 0) or the first sz bytes of it   *)
(* (the result is sz and blocked stays 1). The code then tests the bit 15 of *)
(* the flags of the configuration, which ends the loop in both cases here.   *)
(* ------------------------------------------------------------------------- *)

let ri_subs_F2 =
  ri_subs_F1 @ [layout "s2n_stuffer_erase_and_read", ri_er_cons_h;
                layout "s2n_record_wipe", ri_wipe];;

let ri_subs_P2 =
  ri_subs_F1 @ [layout "s2n_stuffer_erase_and_read", ri_er_part_h];;

(* The bit 15 of the flags is set: the antecedent has val sz <= LENGTH cn,   *)
(* so that the remaining room is 0 and the loop ends                         *)

let S2N_RI_BIT15_TAC =
  SUBGOAL_THEN `val(sz:int64) <= LENGTH(cn:byte list)` ASSUME_TAC THENL
   [USE_THEN "ant" (fun th ->
      let c = find (fun c ->
        is_disj(concl c) &&
        can (find_term (fun t -> t = `bit 15 (cfw:int32)`)) (concl c))
        (CONJUNCTS th) in
      MP_TAC c) THEN
    MP_TAC(ASSUME `bit 15 (cfw:int32)`) THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `word_sub (sz:int64) (word_zx(word(LENGTH(cn:byte list)):int32)) = word 0`
  ASSUME_TAC THENL
   [REWRITE_TAC[WORD_SUB_EQ_0; GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC];;

let S2N_RI_CONS_TAC =
  S2N_RI_PRECALL_TAC THEN S2N_RI_PRECALL_CONS_TAC THEN
  S2N_RI_GOS_TAC [] ri_subs_F2 10 THEN
  ASM_CASES_TAC `bit 15 (cfw:int32)` THENL
   [S2N_PC_TAC S2N_RI_PC_RWS THEN S2N_RI_BIT15_TAC;
    S2N_PC_TAC S2N_RI_PC_RWS] THEN
  S2N_RI_NOV_ADD_TAC [`blocked:int64`] THEN
  S2N_RI_GOS_TAC [] ri_subs_F2 3 THEN
  S2N_RI_FINAL2_TAC S2N_RI_CONS_FACTS_TAC S2N_RI_CONS_FRAME_TAC;;

let S2N_RI_PART_TAC =
  S2N_RI_PRECALL_TAC THEN S2N_RI_PRECALL_PART_TAC THEN
  S2N_RI_PRECALL_CONS_TAC THEN
  S2N_RI_GOS_TAC [] ri_subs_P2 10 THEN
  ASM_CASES_TAC `bit 15 (cfw:int32)` THEN
  S2N_PC_TAC S2N_RI_PC_RWS THEN
  S2N_RI_NOV_ADD_TAC [`blocked:int64`] THEN
  S2N_RI_GOS_TAC [] ri_subs_P2 3 THEN
  S2N_RI_FINAL2_TAC S2N_RI_PART_FACTS_TAC S2N_RI_PART_FRAME_TAC;;

let S2N_RI_F_SUCC =
  S2N_RI_FIELDS_TAC THEN
  ABBREV_TAC `off = (val(brc:int32) + 5) - val(hwc:int32)` THEN
  S2N_RI_GOS_TAC [layout "s2n_recv_impl" + 456] ri_subs_F0 5 THEN
  ASM_CASES_TAC `LENGTH(cn:byte list) <= val(sz:int64)` THENL
   [S2N_RI_CONS_TAC; S2N_RI_PART_TAC];;

(* ------------------------------------------------------------------------- *)
(* The loop: the call of s2n_read_full_record, whose strengthened theorem    *)
(* (S2N_RI_RFR) gives the failure or the first record.                       *)
(* ------------------------------------------------------------------------- *)

let ri_next_state w =
  match w with
    Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1)) + 1
  | _ -> failwith "ri_next_state";;

let S2N_RI_RFR_CALL =
  W(fun (asl,w) ->
    S2N_RI_SIM_TAC (ri_lth, ri_ex(), S2N_RI_RFR) S2N_RI_DROP_TAC
      ri_rfr_ilist (ri_next_state w));;

let S2N_RI_F_TAC =
  ri_path_init [`tlsb:int64`; `blocked:int64`] THEN
  S2N_RI_RELS_TAC THEN S2N_RI_PEER_FACTS_TAC THEN S2N_RI_PEER_DISJ_TAC THEN
  S2N_RI_GOS_TAC [layout "s2n_read_full_record"] ri_subs_C 20 THEN
  FIRST_ASSUM(fun th ->
    if is_imp(concl th) &&
       lhand(concl th) = `bit 3 (fflags:byte) /\ ~(sidlen:byte = word 0)`
    then LABEL_TAC "cbc" th else NO_TAC) THEN
  S2N_RI_BUF_FACTS_TAC THEN
  S2N_RI_NOV_ALL_TAC THEN S2N_RI_PEER_FACTS_TAC THEN S2N_RI_PEER_DISJ_TAC THEN
  S2N_RI_RFR_CALL THENL [S2N_RI_F_FAIL; S2N_RI_F_SUCC];;

(* The cases that end before the loop (a negative size, the connection not   *)
(* readable, QUIC, early data not allowed, a size of 0)                      *)

let S2N_RI_CASES_A_TO_E =
  ASM_CASES_TAC `bit 63 (sz:int64)` THEN ASM_REWRITE_TAC[] THENL
   [S2N_RI_PATH [`tlsb:int64`; `blocked:int64`] ri_subs_C; ALL_TAC] THEN
  ASM_CASES_TAC ri_io THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    ASM_CASES_TAC `(cnr:int32) = word 0` THEN ASM_REWRITE_TAC[] THENL
     [S2N_RI_PATH [`tlsb:int64`; `blocked:int64`] ri_subs_C;
      S2N_RI_PATH [`tlsb:int64`; `blocked:int64`] ri_subs_C]] THEN
  ASM_CASES_TAC ri_quic THEN ASM_REWRITE_TAC[] THENL
   [S2N_RI_PATH [`tlsb:int64`; `blocked:int64`] ri_subs_C; ALL_TAC] THEN
  ASM_CASES_TAC ri_early THEN ASM_REWRITE_TAC[] THENL
   [S2N_RI_PATH [`tlsb:int64`; `blocked:int64`] ri_subs_C; ALL_TAC] THEN
  ASM_CASES_TAC `sz:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_RI_PATH [`tlsb:int64`; `blocked:int64`] ri_subs_C; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECV_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_RI_INTRO2_TAC THEN S2N_RI_CASES_A_TO_E THEN S2N_RI_F_TAC);;
