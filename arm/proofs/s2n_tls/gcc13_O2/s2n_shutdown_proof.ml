(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_shutdown_spec.ml: the error reports for NULL  *)
(* arguments, s2n_shutdown_send (by S2N_SD_SEND, a corollary of its theorem  *)
(* with its failures merged), the tests that close the connection without    *)
(* waiting (s2n_atomic_flag_test, the 16-bit load of the pending alerts,     *)
(* s2n_handshake_is_complete, the QUIC flag and the delay) and               *)
(* s2n_connection_set_closed, and the head of the loop: s2n_atomic_flag_test *)
(* of close_notify_received and s2n_read_full_record on a stream that does   *)
(* not hold a whole record (by S2N_SD_READ, a corollary of its theorem whose *)
(* result is then -1). The paths are split by the NULL tests and the tests   *)
(* before the loop.                                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_shutdown_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SHUTDOWN_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_shutdown"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the records of an appended list of fragments; sublists; the two   *)
(* bytes of the pending alerts as one 16-bit load; the weakening of a        *)
(* postcondition.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_RECORDS_APPEND = prove
 (`!rcd nxt (l1:(byte#byte list)list) l2 sv.
     s2n_records_gcc13_O2 rcd nxt sv (APPEND l1 l2) =
     APPEND (s2n_records_gcc13_O2 rcd nxt sv l1)
            (s2n_records_gcc13_O2 rcd nxt
              (s2n_record_state_gcc13_O2 nxt sv l1) l2)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; s2n_records_gcc13_O2; s2n_record_state_gcc13_O2] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`h:byte#byte list`,`h:byte#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[APPEND; s2n_records_gcc13_O2; s2n_record_state_gcc13_O2;
                  APPEND_ASSOC]);;

let S2N_SD_SUB_LIST_APPEND_LEN = prove
 (`!(l:A list) r. SUB_LIST(0,LENGTH l) (APPEND l r) = l`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; SUB_LIST_CLAUSES]);;

let S2N_SD_BYTES16 = prove
 (`!(a:int64) (x:byte) (y:byte) s.
     read (memory :> bytes8 a) s = x /\
     read (memory :> bytes8 (word_add a (word 1))) s = y
     ==> read (memory :> bytes16 a) s = word_join y x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_SD_JOIN0 = prove
 (`(!(x:byte) (y:byte).
       word_zx(word_zx(word_join y x:int16):int32):int64 = word 0 <=>
       x = word 0 /\ y = word 0) /\
   (!(x:byte) (y:byte).
       word_zx(word_join y x:int16):int64 = word 0 <=>
       x = word 0 /\ y = word 0) /\
   (!(x:byte) (y:byte).
       word_zx(word_join y x:int16):int32 = word 0 <=>
       x = word 0 /\ y = word 0)`,
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_SD_POST_MONO = prove
 (`!(step:A->A->bool) (P:A->bool) (C:A->A->bool) (Q:A->bool) (Q':A->bool).
     (!x. Q x ==> Q' x) ==> ensures step P Q C ==> ensures step P Q' C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* s2n_shutdown_send for a connection and a status that are not NULL, with a *)
(* send callback, with its failures merged into one outcome: the result is  *)
(* -1 after some prefix of the bytes due has been sent.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_SEND_POST =
 `\s. read PC s = (returnaddress:int64) /\
      read (memory :> bytes32(word_add (conn:int64)
             (word s2n_connection__write_closed))) s = word 1 /\
      (read X0 s = word 0 /\
       read (memory :> bytes32 conn) s = (cfl:int32) /\
       (outp:num->byte list)(read (memory :> bytes(io:int64,iol:num)) s) =
       APPEND (outp (st:num))
        (APPEND (p:byte list)
          (s2n_records_gcc13_O2 (rcd:num->byte->byte list->byte list)
            (nxt:num->byte->byte list->num) (sv:num)
            (s2n_shutdown_send_fragments_gcc13_O2
              (bit 2 cfl \/ bit 1 (fflags:byte)) (ear:int32) (asent:byte)
              (wrn:byte) (w:byte) (r:byte)))) \/
       read X0 s = word 0xffffffff /\
       (?m. m <= LENGTH p +
                 LENGTH(s2n_records_gcc13_O2 rcd nxt sv
                         (s2n_shutdown_send_fragments_gcc13_O2
                           (bit 2 cfl \/ bit 1 fflags) ear asent wrn w r)) /\
            outp(read (memory :> bytes(io,iol)) s) =
            APPEND (outp st)
             (SUB_LIST(0,m)
               (APPEND p
                 (s2n_records_gcc13_O2 rcd nxt sv
                   (s2n_shutdown_send_fragments_gcc13_O2
                     (bit 2 cfl \/ bit 1 fflags) ear asent wrn w r))))))`;;

let S2N_SD_SEND_STMT =
  let vs,bod =
    strip_forall S2N_SHUTDOWN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let hyp,ens = dest_imp bod in
  let hyp' = list_mk_conj [hyp; `~(conn:int64 = word 0)`;
                           `~(blocked:int64 = word 0)`;
                           `~(sendf:int64 = word 0)`] in
  let f,args = strip_comb ens in
  let ens' = list_mk_comb(f,[el 0 args; el 1 args; S2N_SD_SEND_POST;
                             el 3 args]) in
  list_mk_forall(vs,mk_imp(hyp',ens'));;

let () = if frees S2N_SD_SEND_STMT <> [] then failwith "S2N_SD_SEND_STMT";;

let S2N_SD_SEND = prove
 (S2N_SD_SEND_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (SPEC_ALL S2N_SHUTDOWN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) o
    CONJUNCT1) THEN
  MATCH_MP_TAC S2N_SD_POST_MONO THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  X_GEN_TAC `s:armstate` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  TRY(EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  W(fun (asl,w) ->
    let _,bod = dest_exists w in
    let x = rand(rand(lhs(rand bod))) in
    EXISTS_TAC (mk_binop `(+):num->num->num` `LENGTH(p:byte list)`
                 (mk_comb(`LENGTH:byte list->num`,x)))) THEN
  REWRITE_TAC[s2n_shutdown_send_fragments_gcc13_O2; S2N_SD_RECORDS_APPEND;
              LENGTH_APPEND] THEN
  (CONJ_TAC THENL [ARITH_TAC; ALL_TAC]) THEN
  AP_TERM_TAC THEN REWRITE_TAC[APPEND_ASSOC; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[S2N_SD_SUB_LIST_APPEND_LEN]);;

(* ------------------------------------------------------------------------- *)
(* s2n_read_full_record when in_status is not 1 and the stream does not hold *)
(* a whole record: the result is -1, after m bytes of the input of the       *)
(* receive callback have been consumed.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_READ_POST =
 `\s. read PC s = (returnaddress:int64) /\ read X0 s = word 0xffffffff /\
      ?m. m <= LENGTH((inp:num->byte list) (st:num)) /\
          inp(read (memory :> bytes(io:int64,iol:num)) s) =
          SUB_LIST(m,LENGTH(inp st) - m) (inp st)`;;

let S2N_SD_READ_STMT =
  let vs,bod =
    strip_forall S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let hyp,ens = dest_imp bod in
  let hyp' = list_mk_conj
   [hyp; `~(isv:int32 = word 1)`; `LENGTH(hb:byte list) = val(hwc:int32)`;
    `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`;
    `LENGTH(APPEND (hb:byte list) (APPEND ub ((inp:num->byte list) st))) <
     5 + val(len:int16)`] in
  let f,args = strip_comb ens in
  let ens' = list_mk_comb(f,[el 0 args; el 1 args; S2N_SD_READ_POST;
                             el 3 args]) in
  list_mk_forall(vs,mk_imp(hyp',ens'));;

let () = if frees S2N_SD_READ_STMT <> [] then failwith "S2N_SD_READ_STMT";;

let S2N_SD_READ = prove
 (S2N_SD_READ_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (SPEC_ALL S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) o
    CONJUNCT1) THEN
  MATCH_MP_TAC S2N_SD_POST_MONO THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  X_GEN_TAC `s:armstate` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  (SUBGOAL_THEN
    `val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m <
     5 + val(len:int16)`
   ASSUME_TAC THENL
   [UNDISCH_TAC
     `LENGTH(APPEND (hb:byte list) (APPEND ub ((inp:num->byte list) st))) <
      5 + val(len:int16)` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN
    UNDISCH_TAC `m <= LENGTH((inp:num->byte list) st)` THEN ARITH_TAC;
    ALL_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The frame addresses that are not NULL (the record type at sp - 5 and      *)
(* isSSLv2 at sp - 4).                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_SD_FRAME_NONZERO = prove
 (`!sp:int64 k. 4400 <= val sp /\ k < 80
                ==> ~(word_add (word_sub sp (word 80)) (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD_SUB_CASES; VAL_WORD;
              DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `4400 <= x ==> 80 <= x`] THEN
  SUBGOAL_THEN `k MOD 18446744073709551616 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(sp:int64) - 80 + k) MOD 18446744073709551616 = val sp - 80 + k`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_SD_NONZERO_TAC k =
  let th = SPECL [`stackpointer:int64`; mk_small_numeral k]
                 (REWRITE_RULE[IMP_CONJ] S2N_SD_FRAME_NONZERO) in
  let th' = MP th (ASSUME `4400 <= val(stackpointer:int64)`) in
  ASSUME_TAC(MP (CONV_RULE(LAND_CONV NUM_REDUCE_CONV) th') TRUTH);;

(* The length of a list read from memory, from the fact read ... s = l       *)

let S2N_SD_LENGTH_TAC v =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && rand c = v && is_comb(lhand c) &&
       can (find_term (fun t -> try fst(dest_const t) = "bytelist"
                                with Failure _ -> false)) (lhand c)
    then ASSUME_TAC(CONJUNCT1(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th))
    else failwith "S2N_SD_LENGTH_TAC");;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SHUTDOWN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SHUTDOWN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SHUTDOWN_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ss = sim S2N_SD_SEND
  and ft = sim S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and hc = sim S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sc = sim S2N_CONNECTION_SET_CLOSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rd = sim S2N_SD_READ in
  let state k = mk_var("s"^string_of_int k,`:armstate`) in
  let value asl t =
    rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = t) asl))) in
  let sscall k =
    ss [`conn:int64`; `blocked:int64`; `cfl:int32`; `cfg:int64`;
        `fflags:byte`; `clk:int64`; `cctx:int64`; `sendf:int64`;
        `recvf:int64`; `ctx:int64`; `wrn:byte`; `w:byte`; `r:byte`;
        `asent:byte`; `ear:int32`; `time0:int64`; `delay:int64`;
        `odata:int64`; `osize:int32`; `orc:int32`; `owc:int32`;
        `p:byte list`; `wbo:int64`; `cv1:num`; `cv2:num`; `cv3a:num`;
        `cv3b:num`; `mx:num`; `rcd:num->byte->byte list->byte list`;
        `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`; `sv:num`;
        `st:num`; `fr:int64`; `frl:num`; `pc:num`; `read X30 s`;
        `read SP s`; `tga:int64`; `errf:int64`; `eloc:int64`; `mmf:int64`;
        `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
        `io:int64`; `iol:num`; `outp:num->byte list`; `intr:num->num`] k
  and ftcall k =
    W(fun (asl,w) ->
      let x0 = value asl (mk_comb(`read X0:armstate->int64`,state(k-1))) in
      let v = if x0 = `word_add conn (word 1860):int64` then `ear:int32`
              else `cnr:int32` in
      ft [x0; v; `pc:num`; `read X30 s`] k)
  and hccall k =
    hc [`conn:int64`; `cfl:int32`; `sm:int32`; `htype:int32`; `mn:int32`;
        `hs12:num`; `sm12:num`; `pc:num`; `read X30 s`] k
  and sccall k =
    sc [`conn:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k
  and rdcall k =
    rd [`conn:int64`; `read X1 s`; `read X2 s`; `cfl:int32`; `isv:int32`;
        `hwc:int32`; `hb:byte list`; `bdata:int64`; `bsize:int32`;
        `brc:int32`; `bwc:int32`; `bhwm:int32`; `ub:byte list`;
        `idata:int64`; `isize:int32`; `ic:int32`; `ifl:byte`;
        `recvf:int64`; `rctx:int64`; `wb:int64`; `rcl:int32`; `est:byte`;
        `apv:byte`; `eds:int32`; `mode:int32`; `sm:int32`; `htype:int32`;
        `mn:int32`; `hs12:num`; `t:byte`; `v:int16`; `len:int16`;
        `pt:byte list`; `sa:int64`; `sl:num`; `rst:num`; `pc:num`;
        `read X30 s`; `read SP s`; `tga:int64`; `errf:int64`;
        `eloc:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
        `el:num`; `ev:num`; `rio:int64`; `riol:num`;
        `inp:num->byte list`; `rintr:num->num`] k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_shutdown_send", sscall;
    layout "s2n_atomic_flag_test", ftcall;
    layout "s2n_handshake_is_complete", hccall;
    layout "s2n_connection_set_closed", sccall;
    layout "s2n_read_full_record", rdcall]) in
  let pcres =
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64; BIT_WORD_ZX;
               BIT_WORD_0; BIT_WORD_1; BIT_WORD; DIMINDEX_8; DIMINDEX_16;
               DIMINDEX_32; DIMINDEX_64; ARITH; WORD_ZX_0; VAL_WORD_0;
               S2N_SD_JOIN0] in
  let rec go n =
    if n = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = value asl pct in
      if v = `returnaddress:int64` then ALL_TAC
      else pcres THEN go (n - 1)) in
  let start =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    MAP_EVERY S2N_SD_NONZERO_TAC [75; 76] THEN
    TRY(S2N_SD_LENGTH_TAC `hb:byte list`) THEN
    TRY(S2N_SD_LENGTH_TAC `ub:byte list`) THEN
    TRY(MP_TAC(SPECL [`word_add conn (word 1856):int64`; `w:byte`; `r:byte`;
                      `s0:armstate`] S2N_SD_BYTES16) THEN
        REWRITE_TAC[WORD_RULE
         `word_add (word_add conn (word 1856)) (word 1):int64 =
          word_add conn (word 1857)`] THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC])
  and final =
    S2N_FINAL_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    TRY(EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `m:num` THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `m:num` THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) in
  let path n = ASM_REWRITE_TAC[] THEN start THEN go n THEN final in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `4320 <= val(word_sub stackpointer (word 80):int64) /\
                4192 <= val(word_sub stackpointer (word 80):int64)`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[ARITH_RULE `4400 <= x ==> 80 <= x`] THEN
    UNDISCH_TAC `4400 <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THENL [path 2; ALL_TAC] THEN
  ASM_CASES_TAC `blocked:int64 = word 0` THENL [path 3; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_conj(lhand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (ASM_CASES_TAC `ear:int32 = word 0` THENL [ALL_TAC; path 4]) THEN
  (ASM_CASES_TAC `w:byte = word 0` THENL [ALL_TAC; path 4]) THEN
  (ASM_CASES_TAC `r:byte = word 0` THENL [ALL_TAC; path 4]) THEN
  (ASM_CASES_TAC
    `s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val(htype:int32))
       (val(mn:int32)) \/ bit 20 (cfl:int32)` THENL [ALL_TAC; path 5]) THEN
  (ASM_CASES_TAC `bit 2 (cfl:int32)` THENL [path 6; ALL_TAC]) THEN
  (ASM_CASES_TAC `delay:int64 = word 0` THENL [ALL_TAC; path 7]) THEN
  ASM_CASES_TAC `cnr:int32 = word 0` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `cnr:int32 = word 0`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN path 8;
    path 8]);;
