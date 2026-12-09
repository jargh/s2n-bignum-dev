(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The glue of the proof of s2n_negotiate (s2n_negotiate_proof.ml): the      *)
(* statement of the wrapper taken apart, the intermediate assertions of the  *)
(* chain of pieces, the obligations (facts about the parts of the invariant  *)
(* that the proof assumes) and the tactics of the lifts.                     *)
(*                                                                           *)
(* The proof chains six pieces: the prefix of the code (the flag, the first  *)
(* reading of the clock, the first checkpoint), the call of                  *)
(* s2n_negotiate_impl, the code after the call up to the total time, and
   then *)
(* the end for the outcomes done (events, flag cleared) and blocked (flag    *)
(* cleared). Each piece is a lemma about the code of the wrapper only        *)
(* (s2n_negw_narrow_proof.ml: atomic hypotheses, no heap, no invariant),     *)
(* lifted to the statement by S2N_NEGW_LIFT: the invariant, the heap and the *)
(* frame of the statement are carried through the piece by the agreement of  *)
(* the states outside the regions W that the wrapper writes (s2n_negw_win:
   its *)
(* stack frame, the flag, the timing fields and the event embedded in the    *)
(* connection, the thread-local block and errno). The outcomes failed and    *)
(* exit of the call, and its two unclaimed states, are the postcondition of  *)
(* the statement as it is (s2n_drv_escape, s2n_drv_wfail, s2n_drv_wfail2).   *)
(*                                                                           *)
(* The obligations are assumed here (assume_spec): the invariant has to      *)
(* supply them (the footprints of its parts, toplevel_foot.ml):              *)
(*  - S2N_NEGW_OBL_CFGSEP: the configuration of the connection is apart from *)
(* the stack window, the connection, the image, its data, the thread-local *)
(*    block, errno and the library region;                                   *)
(*  - S2N_NEGW_OBL_FL1: the invariant between calls, at a state that differs *)
(* from it only in W and has the flag set, is the invariant of the driver; *)
(*  - S2N_NEGW_OBL_FL2: the parts of the invariant after the call of the     *)
(*    driver, at a state that differs from it only in W and has the flag     *)
(*    clear, are the parts of the invariant between calls;                   *)
(*  - S2N_NEGW_OBL_EV_R: for a connection that has completed the handshake  *)
(*    (the step of the driver is done, with the ghost state in tls_head_ok)  *)
(*    the structures that the events read are those of s2n_negw_ev (the      *)
(*    crypto parameters, the cipher suite, the key exchange, the curve and   *)
(*    its name are not NULL, there is no KEM group, the configuration has a  *)
(*    security policy and no callback for the events, the table of the named *)
(*    policies ends), at any state that has the bytes of the image (the      *)
(*    strings that the events read are those of the image) and differs from  *)
(*    the one after the call only in W.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_lemmas.ml";;


(* ------------------------------------------------------------------------- *)
(* The statements of s2n_negotiate and of s2n_negotiate_impl, taken          *)
(* apart: the binders, the antecedent, the precondition, the                 *)
(* postcondition and the frame of the statement of the wrapper.              *)
(* ------------------------------------------------------------------------- *)

(* the statements of s2n_negotiate and of s2n_negotiate_impl, taken apart *)


let dest_stmt stm =
  let vs,body = strip_forall stm in
  let ant,ens = dest_imp body in
  let hd_,args = strip_comb ens in
  vs,ant,hd_,args;;

let named vs n = find (fun v -> fst(dest_var v) = n) vs;;

let wr_vs,wr_ant,wr_hd,wr_args =
  dest_stmt S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let im_vs,im_ant,im_hd,im_args =
  dest_stmt S2N_NEGOTIATE_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let wr_env = hd (conjuncts wr_ant);;

let (envh,envargs) = strip_comb wr_env;;

let negw_V n = named wr_vs n;;

(* the environment with the window of the callee *)
let negw_env_shr =
  list_mk_comb(envh, map (fun (i,a) ->
      if i = 3 then `130960` else if i = 5 then
        `word_sub (stackpointer:int64) (word 112)` else a)
    (List.mapi (fun i a -> (i,a)) envargs));;

let S2N_NEGW_ENV_SHRINK_STMT =
  list_mk_forall(wr_vs, mk_imp(mk_conj(wr_env, `cbw <= 130960`),
    negw_env_shr));;

let S2N_NEGW_GEOM_OF_ENV_STMT =
  let vs = wr_vs @ [`s:armstate`] in
  let hyp = mk_conj(wr_env, `(heap_repr:H->armstate->bool) (h:H) s /\ MEM
    (conn,s2n_connection_size) ((live:H->(int64#num)list) h)`) in
  let concl_ = `s2n_negw_geom pc stackpointer conn tlsb ea el eloc /\ EX
    (contained (conn,s2n_connection_size)) regions` in
  list_mk_forall(vs, mk_imp(hyp,concl_));;

let negw_head_name th =
  try fst(dest_const(fst(strip_comb (concl th)))) with Failure _ -> "";;

let negw_has_head name th = negw_head_name th = name;;


(* ------------------------------------------------------------------------- *)
(* The environment of the wrapper gives that of the callee (a stack          *)
(* window of 112 bytes less), the geometry of the regions and the apart      *)
(* regions of the window of the callee.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_ENV_SHRINK = prove(S2N_NEGW_ENV_SHRINK_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_env_hyp; s2n_srv_env_stack; s2n_srv_env_lib;
              s2n_srv_apart_stack] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP S2N_NEGW_ALIGN_112 th));
         FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP S2N_NEGW_VAL_SUB_112 th));
         FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP S2N_NEGW_WIN_SUB th))]);;


let S2N_NEGW_GEOM_OF_ENV = prove(S2N_NEGW_GEOM_OF_ENV_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_env_hyp; s2n_srv_env_stack; s2n_srv_env_lib;
              s2n_srv_apart_stack; s2n_srv_apart_fixed; ALLPAIRS; ALL;
              ALL_APPEND] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `EX (contained (conn:int64,s2n_connection_size))
                   (regions:(int64#num)list)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
      `(conn:int64,s2n_connection_size)`] S2N_NEGW_LIVE_CONTAINED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val (conn:int64) + s2n_connection_size <= 2 EXP 64`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_EX_NOWRAP THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (word_sub (stackpointer:int64) (word (sk + 131072)),
                         sk + 131072))
        [word pc:int64,libs2n_size; word(pc + libs2n_data):int64,
         libs2n_data_size; (tlsb:int64),libs2n_tls_size; (ea:int64),el;
         (eloc:int64),4; (conn:int64),s2n_connection_size]`
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_negw_geom] THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
  TRY(ASM_REWRITE_TAC[ALL] THEN NO_TAC) THEN
  TRY(MATCH_MP_TAC S2N_NEGW_ALL_NONOV_SUB THEN
      EXISTS_TAC `(word_sub (stackpointer:int64) (word (sk + 131072)),
                   sk + 131072)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_NEGW_STACK_SUB THEN
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC THEN NO_TAC) THEN
  TRY(REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
      MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      NO_TAC));;


let S2N_NEGW_STATIC_OF_ENV_STMT =
  let vs = wr_vs @ [`s:armstate`] in
  let hyp = mk_conj(wr_env, `(heap_repr:H->armstate->bool) (h:H) s /\ MEM
    (conn,s2n_connection_size) ((live:H->(int64#num)list) h)`) in
  let concl_ = `s2n_negw_static pc stackpointer conn tlsb ea el eloc io iol
    blocked regions (live:H->(int64#num)list) (h:H)` in
  list_mk_forall(vs, mk_imp(hyp,concl_));;

let negw_acc_tac =
  FIRST_ASSUM(fun th -> ACCEPT_TAC th ORELSE
                        ACCEPT_TAC(ONCE_REWRITE_RULE[S2N_NEGW_NONOV_SYM] th));;

let negw_win_nonov_tac x =
  MP_TAC(SPECL [x; `stackpointer:int64`; `sk:num`; `conn:int64`;
                `tlsb:int64`; `eloc:int64`; `regions:(int64#num)list`]
         S2N_NEGW_ALL_NONOV_WIN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [negw_acc_tac; ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC];;

let S2N_NEGW_STATIC_OF_ENV = prove(S2N_NEGW_STATIC_OF_ENV_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL (wr_vs @ [`s:armstate`]) S2N_NEGW_GEOM_OF_ENV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_env_hyp" th then
      MP_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_stack; s2n_srv_env_lib;
              s2n_srv_apart_stack; s2n_srv_apart_fixed; ALLPAIRS; ALL;
              ALL_APPEND] th)
    else NO_TAC) THEN
  STRIP_TAC THEN
  REWRITE_TAC[s2n_negw_static] THEN
  SUBGOAL_THEN `val (conn:int64) + s2n_connection_size <= 2 EXP 64`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_EX_NOWRAP THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_NEGW_ALL_SWAP3 THEN REPEAT CONJ_TAC THENL
     [negw_win_nonov_tac `(word pc:int64,libs2n_size)`;
      negw_win_nonov_tac `(word(pc + libs2n_data):int64,libs2n_data_size)`;
      negw_win_nonov_tac `(ea:int64,el:num)`];
    MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; `conn:int64`; `tlsb:int64`;
                  `eloc:int64`; `regions:(int64#num)list`;
                  `live:H->(int64#num)list`; `h:H`] S2N_NEGW_WIN_HEAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    negw_win_nonov_tac `(io:int64,iol:num)`;
    negw_win_nonov_tac `(blocked:int64,4)`;
    negw_acc_tac]);;


(* the regions that s2n_negotiate_impl may write (its window, errno, ...) *)
let negw_wimpl =
 `APPEND [word_sub (word_sub (stackpointer:int64) (word 112))
                   (word (sk + 130960)),sk + 130960;
          (blocked:int64),4; (tlsb:int64),libs2n_tls_size; (ka:int64),kl;
          (io:int64),iol; (eloc:int64),4]
         (regions:(int64#num)list)`;;


let S2N_NEGW_ISTATIC_OF_ENV_STMT =
  list_mk_forall(wr_vs, mk_imp(wr_env,
    `s2n_negw_istatic pc stackpointer sk ea el blocked tlsb ka kl io iol eloc
      regions`));;

let negw_impl_nonov_tac x =
  MP_TAC(SPECL [x; `stackpointer:int64`; `sk:num`; `blocked:int64`;
                `tlsb:int64`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `eloc:int64`; `regions:(int64#num)list`]
         S2N_NEGW_ALL_NONOV_IMPL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [negw_acc_tac; ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC];;

let S2N_NEGW_ISTATIC_OF_ENV = prove(S2N_NEGW_ISTATIC_OF_ENV_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_env_hyp; s2n_srv_env_stack; s2n_srv_env_lib;
              s2n_srv_apart_stack; s2n_srv_apart_fixed; ALLPAIRS; ALL;
              ALL_APPEND] THEN
  STRIP_TAC THEN REWRITE_TAC[s2n_negw_istatic] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_ALL_SWAP3 THEN REPEAT CONJ_TAC THENL
     [negw_impl_nonov_tac `(word pc:int64,libs2n_size)`;
      negw_impl_nonov_tac `(word(pc + libs2n_data):int64,libs2n_data_size)`;
      negw_impl_nonov_tac `(ea:int64,el:num)`];
    MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; `blocked:int64`;
                  `tlsb:int64`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `eloc:int64`; `regions:(int64#num)list`]
           S2N_NEGW_CELL_NONOV_IMPL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST [negw_acc_tac; ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]]);;


(* ------------------------------------------------------------------------- *)
(* The intermediate assertions of the proof, defined for the variables       *)
(* of the statement that they use (the definitions are generated from        *)
(* the binders, with their types).                                           *)
(* ------------------------------------------------------------------------- *)

(* generated definitions of the intermediate assertions of the proof *)


let negw_names =
  ["pc"; "imp"; "hs12"; "sm12"; "pkv"; "ka"; "kl"; "mds"; "mdr"; "blkv";
   "aeadv"; "cipv"; "kv"; "P"; "cfg"; "fair_r"; "fair_w"; "conn"; "recvf";
   "sendf"; "rctx"; "sctx"; "blocked"; "tlsb"; "eloc"; "io"; "iol"; "inpf";
   "outpf"; "heap_repr"; "live"; "h"; "g"; "stackpointer"; "returnaddress";
   "ea"; "el"; "ev"; "x29_0"; "x19_0"; "x20_0"; "x21_0"; "x22_0"; "x23_0";
   "x24_0"; "x25_0"; "x26_0"; "x27_0"; "x28_0"];;

let negw_params = map negw_V negw_names;;

let negw_binder_text vs =
  String.concat " "
    (map (fun v -> "(" ^ fst(dest_var v) ^ ":" ^
                   string_of_type(type_of v) ^ ")") vs);;

let negw_names_text =
  String.concat " " (map (fun v -> fst(dest_var v)) negw_params);;

let negw_def name extra body =
  let txt = name ^ " " ^ negw_binder_text negw_params ^ " " ^ extra ^
            " <=> " ^ body in
  new_definition (parse_term txt);;

let negw_flag v = "read (memory :> bytes8 (word_add conn (word \
  s2n_connection__negotiate_in_use))) " ^ v;;

let negw_regs x21 =
  "read X19 s = conn /\\ read X20 s = blocked /\\ read X21 s = " ^ x21 ^ " \
    /\\ " ^
  "read X22 s = word_add conn (word 4096) /\\ " ^
  "read X23 s = x23_0 /\\ read X24 s = x24_0 /\\ read X25 s = x25_0 /\\ " ^
  "read X26 s = x26_0 /\\ read X27 s = x27_0 /\\ read X28 s = x28_0 /\\ " ^
  "read SP s = word_sub stackpointer (word 112) /\\ " ^
  "read X29 s = word_sub stackpointer (word 112) /\\ " ^
  "s2n_negw_frame (word_sub stackpointer (word 112)) x29_0 returnaddress " ^
  "x19_0 x20_0 x21_0 x22_0 s";;

(* the parts of the invariant after the call of the driver (drivers' form
   of the memory part) and for the next call (the invariant's own form) *)
let s2n_negw_dparts = negw_def "s2n_negw_dparts"
  "(h':H) (g':tls_ghost) (oc:tls_oc) (s:armstate)"
  {|s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g') (tls_g_rest g') s /\
    s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h' g' s /\
    s2n_srv_heap conn live h' s /\
    (oc = OcDone
     ==> s2n_rel_keys P aeadv ka kl conn (tls_ev_msgs (tls_g_tr g'))
           (tls_g_ss g') s)|};;

let s2n_negw_sparts = negw_def "s2n_negw_sparts"
  "(h':H) (g':tls_ghost) (oc:tls_oc) (s:armstate)"
  {|s2n_srv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g') (tls_g_rest g') s /\
    s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h' g' s /\
    s2n_srv_heap conn live h' s /\
    (oc = OcDone
     ==> s2n_rel_keys P aeadv ka kl conn (tls_ev_msgs (tls_g_tr g'))
           (tls_g_ss g') s)|};;

(* what the last piece needs of the state after the driver: the facts about
   the ghost state and the heap, and the parts of the invariant as a
   function of the states that agree with it outside the regions that the
   rest of the code writes *)
let s2n_negw_tail = negw_def "s2n_negw_tail"
  "(h':H) (g':tls_ghost) (oc:tls_oc) (s:armstate)"
  ({|tls_step P cfg fair_r fair_w g g' oc /\
    heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g' /\
    tls_head_ok P cfg g' /\
    (tls_g_fl g' = [] ==> tls_g_S g' = tls_g_wire P g') /\
    (oc = OcDone ==> read (memory :> bytes32 blocked) s = word 0) /\
    (oc = OcBlockedRead
     ==> read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_IO_BLOCKED /\
         read (memory :> bytes32 blocked) s = word 1) /\
    (oc = OcBlockedWrite
     ==> read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_IO_BLOCKED /\
         read (memory :> bytes32 blocked) s = word 2) /\
    (!s'. s2n_negw_agree (s2n_negw_win stackpointer conn tlsb eloc) s s' /\ |}
      ^
   negw_flag "s'" ^ {| = word 0
          ==> s2n_negw_sparts |} ^ negw_names_text ^ {| h' g' oc s')|});;

let s2n_negw_mid1 = negw_def "s2n_negw_mid1" "(s:armstate)"
  ({|s2n_negw_kept pc imp ea el ev s /\
    read PC s = word(pc + s2n_negotiate_impl) /\
    read X30 s = word(pc + s2n_negotiate + 88) /\
    read X0 s = conn /\ read X1 s = blocked /\ |} ^ negw_regs "x21_0" ^
   " /\\ " ^ negw_flag "s" ^ {| = word 1 /\
    heap_repr h s /\
    s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
      conn recvf sendf rctx sctx io iol inpf outpf live h g s|});;

let s2n_negw_mid2d = negw_def "s2n_negw_mid2d" "(s:armstate)"
  ({|s2n_negw_kept pc imp ea el ev s /\
    read PC s = word(pc + s2n_negotiate + 88) /\
    read X0 s = word 0 /\ |} ^ negw_regs "x21_0" ^
   {| /\ ?h' g'. s2n_negw_dpost pc imp hs12 sm12 pkv ka kl mds mdr blkv
      aeadv cipv kv P cfg fair_r fair_w conn recvf sendf rctx sctx blocked
      tlsb eloc io iol inpf outpf heap_repr live h' g g' OcDone s|});;

let s2n_negw_mid2b = negw_def "s2n_negw_mid2b" "(s:armstate)"
  ({|s2n_negw_kept pc imp ea el ev s /\
    read PC s = word(pc + s2n_negotiate + 88) /\
    read X0 s = word 0xffffffff /\ |} ^ negw_regs "x21_0" ^
   {| /\ ?h' g' oc. (oc = OcBlockedRead \/ oc = OcBlockedWrite) /\
      s2n_negw_dpost pc imp hs12 sm12 pkv ka kl mds mdr blkv
      aeadv cipv kv P cfg fair_r fair_w conn recvf sendf rctx sctx blocked
      tlsb eloc io iol inpf outpf heap_repr live h' g g' oc s|});;

let s2n_negw_mid3d = negw_def "s2n_negw_mid3d" "(s:armstate)"
  ({|s2n_negw_kept pc imp ea el ev s /\
    read PC s = word(pc + s2n_negotiate + 156) /\
    read X21 s = word 0 /\ |} ^ negw_regs "word 0" ^
   " /\\ " ^ negw_flag "s" ^ {| = word 1 /\
    s2n_negw_ev pc conn stackpointer tlsb eloc s /\
    ?h' g'. s2n_negw_tail |} ^ negw_names_text ^ {| h' g' OcDone s|});;

let s2n_negw_mid3b = negw_def "s2n_negw_mid3b" "(s:armstate)"
  ({|s2n_negw_kept pc imp ea el ev s /\
    read PC s = word(pc + s2n_negotiate + 156) /\
    read X21 s = word 0xffffffff /\ |} ^ negw_regs "word 0xffffffff" ^
   " /\\ " ^ negw_flag "s" ^ {| = word 1 /\
    ?h' g' oc. (oc = OcBlockedRead \/ oc = OcBlockedWrite) /\
      s2n_negw_tail |} ^ negw_names_text ^ {| h' g' oc s|});;


(* ------------------------------------------------------------------------- *)
(* The statements of the pieces of the chain, built from the statement       *)
(* of the wrapper: precondition, postcondition and frame as in it.           *)
(* ------------------------------------------------------------------------- *)

(* the statements of the pieces of the chain, built from the statement of
   s2n_negotiate *)


let negw_arm = el 0 wr_args;;

let negw_ensures = wr_hd;;

let negw_sv = `s:armstate`;;

let negw_mk_ens pre post frame =
  list_mk_comb(negw_ensures,[negw_arm; pre; post; frame]);;

let negw_app name extra =
  list_mk_comb(mk_const(name,[]), negw_params @ extra);;

let negw_mid name = mk_abs(negw_sv, negw_app name [negw_sv]);;

let negw_stmt pre post frame =
  list_mk_forall(wr_vs, mk_imp(wr_ant, negw_mk_ens pre post frame));;

(* the precondition, the postcondition and the frame of the statement *)
let negw_Pc = el 1 wr_args;;

let negw_Qc = el 2 wr_args;;

let negw_Cc = el 3 wr_args;;

let negw_Qc_body = dest_abs negw_Qc;;

let negw_beta tm = rand(concl(DEPTH_CONV BETA_CONV tm));;

let negw_Qc_or aa =
  (* \s. aa s \/ Qc s *)
  let sv,qb = negw_Qc_body in
  mk_abs(sv, mk_disj(negw_beta(mk_comb(aa,sv)), qb));;

let negw_mid1 = negw_mid "s2n_negw_mid1"
and negw_mid2d = negw_mid "s2n_negw_mid2d"
and negw_mid2b = negw_mid "s2n_negw_mid2b"
and negw_mid3d = negw_mid "s2n_negw_mid3d"
and negw_mid3b = negw_mid "s2n_negw_mid3b";;

let negw_mid2 =
  mk_abs(negw_sv, mk_disj(negw_beta(mk_comb(negw_mid2d,negw_sv)),
                          negw_beta(mk_comb(negw_mid2b,negw_sv))));;

let S2N_NEGW_STAGE1_STMT = negw_stmt negw_Pc (negw_Qc_or negw_mid1) negw_Cc;;

let S2N_NEGW_STAGE2_STMT = negw_stmt negw_mid1 (negw_Qc_or negw_mid2) negw_Cc;;

let S2N_NEGW_STAGE3D_STMT =
  negw_stmt negw_mid2d (negw_Qc_or negw_mid3d) negw_Cc;;

let S2N_NEGW_STAGE3B_STMT =
  negw_stmt negw_mid2b (negw_Qc_or negw_mid3b) negw_Cc;;

let S2N_NEGW_STAGE4D_STMT = negw_stmt negw_mid3d negw_Qc negw_Cc;;

let S2N_NEGW_STAGE4B_STMT = negw_stmt negw_mid3b negw_Qc negw_Cc;;


(* ------------------------------------------------------------------------- *)
(* The obligations: facts about the parts of the invariant, stated for       *)
(* the hypotheses of the statement and assumed (assume_spec); the            *)
(* footprints of the parts of the invariant have to supply them (they        *)
(* are the blindness of the parts to the regions W that the wrapper          *)
(* writes, and the apartness of the configuration).                          *)
(* ------------------------------------------------------------------------- *)

(* the obligations of the proof: facts about the invariant that its definition
   (and the footprints of its parts) have to supply, stated for the
   hypotheses of the statement of s2n_negotiate *)


let negw_ant = wr_ant;;

let negw_flagv v n =
  parse_term ("read (memory :> bytes8 (word_add conn (word \
    s2n_connection__negotiate_in_use))) " ^ v ^ " = word " ^ n);;

let negw_vars_of names = map negw_V names;;

let negw_icomb cname names extra =
  list_mk_icomb cname (negw_vars_of names @ extra);;

let negw_inv_names = ["pc";"imp";"hs12";"sm12";"pkv";"ka";"kl";"mds";"mdr";
  "blkv";"aeadv";"cipv";"kv";"P";"cfg";"conn";"recvf";"sendf";"rctx";"sctx";
  "io";"iol";"inpf";"outpf";"live";"h";"g"];;

let negw_s = `s:armstate` and negw_s' = `s':armstate`;;

let negw_h' = mk_var("h'", type_of (negw_V "h"))
and negw_g' = mk_var("g'", type_of (negw_V "g"))
and negw_oc = mk_var("oc", `:tls_oc`);;

let negw_heap_h h s = mk_comb(mk_comb(negw_V "heap_repr", h), s);;

let negw_inv_tm s = negw_icomb "s2n_srv_inv" negw_inv_names [s];;

let negw_drv_inv_tm s = negw_icomb "s2n_drv_inv" negw_inv_names [s];;

let negw_win_ag s s' =
  mk_comb(mk_comb(mk_comb(`s2n_negw_agree`, `s2n_negw_win stackpointer conn
    tlsb eloc`), s), s');;

let negw_parts name oc s =
  list_mk_icomb name (negw_params @ [negw_h'; negw_g'; oc; s]);;

(* the configuration of the connection is apart from the stack window, the
   connection, the image, the thread-local block and the library region *)
let S2N_NEGW_OBL_CFGSEP_STMT =
  mk_imp(list_mk_conj [negw_ant; negw_heap_h (negw_V "h") negw_s;
                       negw_inv_tm negw_s],
    `s2n_negw_cfgsep pc stackpointer conn tlsb ea el eloc
       (read (memory :> bytes64(word_add conn (word s2n_connection__config)))
             s)`);;

(* the invariant between calls becomes that of the driver when the flag is
   set and nothing but the regions W is written *)
let S2N_NEGW_OBL_FL1_STMT =
  mk_imp(list_mk_conj [negw_ant; negw_heap_h (negw_V "h") negw_s;
                       negw_inv_tm negw_s;
                       negw_win_ag negw_s negw_s';
                       negw_flagv "s'" "1"],
         negw_drv_inv_tm negw_s');;

(* the parts of the invariant after the call of the driver become those of
   the invariant between calls when the flag is cleared and nothing but the
   regions W is written *)
let S2N_NEGW_OBL_FL2_STMT =
  mk_imp(list_mk_conj [negw_ant; negw_heap_h negw_h' negw_s;
         negw_parts "s2n_negw_dparts" negw_oc negw_s;
         negw_win_ag negw_s negw_s';
         negw_flagv "s'" "0"],
         negw_parts "s2n_negw_sparts" negw_oc negw_s');;

(* the structures that the events of a connection that has completed the
   handshake read are as s2n_negw_ev says *)
let S2N_NEGW_OBL_EV_R_STMT =
  mk_imp(list_mk_conj [negw_ant; negw_heap_h negw_h' negw_s;
         negw_parts "s2n_negw_dparts" `OcDone` negw_s;
         parse_term "tls_step P cfg fair_r fair_w g g' OcDone";
         parse_term "tls_head_ok P cfg g'";
         negw_win_ag negw_s negw_s';
         parse_term "aligned_bytes_loaded s' (word pc) \
                     s2n_tls_libs2n_gcc13_O2_mc"],
    `s2n_negw_ev pc conn stackpointer tlsb eloc s'`);;


let S2N_NEGW_OBL_CFGSEP = assume_spec S2N_NEGW_OBL_CFGSEP_STMT;;
let S2N_NEGW_OBL_FL1 = assume_spec S2N_NEGW_OBL_FL1_STMT;;
let S2N_NEGW_OBL_FL2 = assume_spec S2N_NEGW_OBL_FL2_STMT;;
let S2N_NEGW_OBL_EV_R = assume_spec S2N_NEGW_OBL_EV_R_STMT;;

(* ------------------------------------------------------------------------- *)
(* Tactics of the pieces: the frames (the frame of a narrow lemma is in      *)
(* the frame of the statement; the agreement outside the regions of a        *)
(* frame), the lift of a narrow lemma, and the facts of the invariant.       *)
(* ------------------------------------------------------------------------- *)

(* contained goals of the frames *)
let negw_contained_tac =
  FIRST [MATCH_ACCEPT_TAC CONTAINED_REFL;
         MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF2 THEN CONV_TAC NUM_REDUCE_CONV;
         MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
         FIRST_ASSUM ACCEPT_TAC];;

let rec negw_ex_tac g =
  FIRST [negw_contained_tac THEN NO_TAC;
         DISJ1_TAC THEN negw_contained_tac THEN NO_TAC;
         DISJ2_TAC THEN negw_ex_tac] g;;

(* the rightmost leaf of a frame *)
let rec negw_last_leaf t =
  match t with
    Comb(Comb(Const(",,",_),_),b) -> negw_last_leaf b
  | _ -> t;;

(* s2n_negw_agree (s2n_negw_win ..) s s' from the frame of a narrow lemma
   (an assumption) whose last leaf lists the regions that it writes *)
let negw_agree_tac =
  W(fun (asl,w) ->
    let s = rand(rator w) and s' = rand w in
    let cth = snd(find (is_frame_between s s' o snd) asl) in
    let c' = rator(rator(concl cth)) in
    let ml = negw_last_leaf c' in
    let comps = dest_list (rand ml) in
    let ws = map (fun c -> rand(rand c)) comps in
    let wlist = mk_list(ws, `:int64#num`) in
    let ag = ISPECL [wlist; s; s'] S2N_NEGW_FRAME_AGREE in
    let ag' = REWRITE_RULE[MAP] ag in
    let agth = MP ag' cth in
    MATCH_MP_TAC S2N_NEGW_AGREE_MONO THEN EXISTS_TAC wlist THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ALL; s2n_negw_win] THEN REPEAT CONJ_TAC THEN
      REWRITE_TAC[EX] THEN negw_ex_tac;
      ACCEPT_TAC agth]);;

(* the frame of the stage from the frame of the narrow lemma (an assumption):
   the stack region is widened to the window, then ALLOC_SUBSUMED_TAC; the
   regions inside the connection are in the regions of the allocator *)
let negw_subsumed_tm =
  `(subsumed):(armstate->armstate->bool)->(armstate->armstate->bool)->bool`;;

let negw_mk_sub a b = mk_comb(mk_comb(negw_subsumed_tm,a),b);;

let negw_widen_stack c =
  subst [`(word_sub (stackpointer:int64) (word (sk + 131072)),sk + 131072)`,
         `(word_sub (stackpointer:int64) (word 448),448)`] c;;

let negw_widen_tac =
  REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
          [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC]) THEN
  REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    MATCH_MP_TAC S2N_NEGW_STACK_SUB THEN
    MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
    MATCH_ACCEPT_TAC SUBSUMED_REFL];;

let negw_is_conn_pair p =
  match fst(dest_pair p) with
    Comb(Comb(Const("word_add",_),Var("conn",_)),_) -> true
  | _ -> false;;

let negw_frame_tac idem =
  W(fun (asl,w) ->
    let s = rand(rator w) and s' = rand w in
    let cth = snd(find (is_frame_between s s' o snd) asl) in
    let c' = rator(rator(concl cth)) and fc = rator(rator w) in
    let comps = dest_list (rand (negw_last_leaf c')) in
    let pairs = map (fun c -> rand(rand c)) comps in
    let conn_pairs = filter negw_is_conn_pair pairs in
    let cwin = negw_widen_stack c' in
    let add_ex p =
      SUBGOAL_THEN
       (mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                        mk_comb(`contained:int64#num->int64#num->bool`,p)),
                `regions:(int64#num)list`)) ASSUME_TAC THENL
       [MATCH_MP_TAC S2N_NEGW_EX_CONTAINED_SUB THEN
        EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
        ASM_REWRITE_TAC[] THEN negw_contained_tac;
        ALL_TAC] in
    MAP_EVERY add_ex conn_pairs THEN
    W(fun (asl,w) ->
      let sub1 =
        if cwin = c' then ISPEC c' SUBSUMED_REFL
        else TAC_PROOF((asl,negw_mk_sub c' cwin),negw_widen_tac) in
      let sub2 =
        TAC_PROOF((asl,negw_mk_sub cwin fc),ALLOC_SUBSUMED_TAC idem) in
      ACCEPT_TAC(MATCH_MP S2N_NEGW_SUBSUME_APPLY
        (CONJ (MATCH_MP S2N_NEGW_SUBSUME_APPLY (CONJ cth sub1)) sub2))));;

let NEGW_CC_IDEM = S2N_NEGW_FRAME_IDEMPOT_RULE negw_Cc;;

(* the frame of the call of s2n_negotiate_impl is inside the frame of
   s2n_negotiate: only its window is narrower *)
let negw_impl_frame_tac idem =
  W(fun (asl,w) ->
    let s = rand(rator w) and s' = rand w in
    let cth = snd(find (is_frame_between s s' o snd) asl) in
    let c' = rator(rator(concl cth)) and fc = rator(rator w) in
    let sub = TAC_PROOF((asl,negw_mk_sub c' fc),
      REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
              [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC]) THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
        MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
          MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
          REWRITE_TAC[GSYM contained] THEN
          MATCH_MP_TAC S2N_NEGW_WINDOW_SUB THEN ASM_REWRITE_TAC[];
          MATCH_ACCEPT_TAC SUBSUMED_REFL];
        MATCH_ACCEPT_TAC SUBSUMED_REFL]) in
    ACCEPT_TAC(MATCH_MP S2N_NEGW_SUBSUME_APPLY (CONJ cth sub)));;

(* the saved registers X23 to X28 are kept by the frame of a narrow lemma *)
let negw_narrow_regs_tac s s' =
  W(fun (asl,w) ->
    let cth = snd(find (is_frame_between s s' o snd) asl) in
    let c' = rator(rator(concl cth)) in
    let ml = negw_last_leaf c' in
    let comps = dest_list (rand ml) in
    let ws = map (fun c -> rand(rand c)) comps in
    let wlist = mk_list(ws, `:int64#num`) in
    let kp = ISPECL [wlist; s; s'] S2N_NEGW_NARROW_REGS_KEEP in
    let kp' = REWRITE_RULE[MAP] kp in
    STRIP_ASSUME_TAC(MP kp' cth));;


(* tactic helpers of the stages *)
let negw_lift_tac th (asl,w) =
  let step,pre,post,frame =
    match snd(strip_comb w) with
      [a;b;c;d] -> a,b,c,d | _ -> failwith "negw_lift_tac: not an ensures" in
  let a = lhand(concl th) and e = rand(concl th) in
  let _,p',q',c' =
    match snd(strip_comb e) with
      [a;b;c;d] -> a,b,c,d | _ -> failwith "negw_lift_tac: not an ensures" in
  let lth =
    ISPECL [step; pre; p'; a; post; q'; frame; c'] S2N_NEGW_LIFT in
  (MATCH_MP_TAC lth THEN CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) (asl,w);;


(* the parts of the invariant between calls as assumptions *)
let negw_inv_parts_tac =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_inv" th then
      let ths = CONJUNCTS (REWRITE_RULE[s2n_srv_inv] th) in
      let mem_th = find (negw_has_head "s2n_srv_mem") ths in
      let heap_th = find (negw_has_head "s2n_srv_heap") ths in
      let memel = CONJUNCTS (REWRITE_RULE[s2n_srv_mem] mem_th) in
      let env_th = find (negw_has_head "s2n_srv_env") memel in
      let cfgok_th = find (negw_has_head "s2n_cfg_ok") memel in
      let memb_th = hd (CONJUNCTS (REWRITE_RULE[s2n_srv_heap] heap_th)) in
      let abs_th = find (negw_has_head "tls_inv_abs") ths in
      let is_tie name c =
        is_eq(concl c) &&
        (match lhs(concl c) with
           Comb(Var(n,_),_) -> n = name | _ -> false) in
      let in_th = find (is_tie "inpf") ths in
      let out_th = find (is_tie "outpf") ths in
      MAP_EVERY ASSUME_TAC
        [mem_th; env_th; cfgok_th; memb_th; abs_th; in_th; out_th]
    else NO_TAC);;

(* the contracts of the callees from the environment of the statement *)
let negw_env_tac =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_env_hyp" th then
      let ths = CONJUNCTS (REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_stack;
        s2n_srv_env_lib; s2n_srv_apart_stack; s2n_srv_apart_fixed] th) in
      let tga_th = find (negw_has_head "tls_get_addr_contract") ths in
      let prims_th = find (negw_has_head "s2n_lib_prims") ths in
      let pths =
        CONJUNCTS (REWRITE_RULE[s2n_lib_prims; s2n_lib_libc] prims_th) in
      let clk_th = find (negw_has_head
        "s2n_default_monotonic_clock_clock_gettime_contract") pths in
      let stf_th = find (negw_has_head
        "s2n_connection_get_key_exchange_group_strcmp_contract") pths in
      let am_th = find (negw_has_head "allocator_model") ths in
      let sk_th = find (fun c ->
        concl c = `sk + 131072 <= val (stackpointer:int64)`) ths in
      MAP_EVERY ASSUME_TAC [tga_th; clk_th; stf_th; am_th; sk_th]
    else NO_TAC);;

(* the geometry of the regions: given heap_repr h s and the connection as a
   live block *)
let negw_geom_tac s =
  MP_TAC(SPECL (wr_vs @ [s]) S2N_NEGW_GEOM_OF_ENV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC];;

(* the regions that the wrapper writes (given the state s with heap_repr h s
   and the connection a live block) *)
let negw_static_tac s =
  MP_TAC(SPECL (wr_vs @ [s]) S2N_NEGW_STATIC_OF_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[s2n_negw_static] THEN STRIP_TAC];;

(* the allocator's state after a change confined to the regions W *)
let negw_heap_keep_tac hh s s' =
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                negw_V "heap_repr"; negw_V "live"; negw_V "alloc";
                negw_V "free"; hh; s; s';
                `s2n_negw_win stackpointer conn tlsb eloc`]
         S2N_NEGW_HEAP_KEEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;
