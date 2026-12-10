(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_read_full_record_prefix_spec.ml: the prefix   *)
(* of s2n_read_full_record, from its entry to the point s2n_read_full_record *)
(* + 88 at which the 5 bytes of the record header are in header_in, for the  *)
(* states of the heap-aware statement of s2n_read_full_record_heap_spec.ml   *)
(* (buffer_in empty or an owned block of the allocator of the drivers), with *)
(* no assumption on the length that the header will give.                    *)
(*                                                                           *)
(* The proof is of a statement with more at the point (S2N_RFH_PFX_STMT: the *)
(* stack pointer, X19 to X21 and the words that the function saved on its    *)
(* stack) and a frame that lists the fields of the connection that the paths *)
(* write; the theorem of the file follows by weakening of the postcondition  *)
(* (the label of the file is a conjunct of that of the proof:                *)
(* s2n_rfh_post_impl proves the implication by recursion on the shapes of    *)
(* the two terms) and of the frame.                                          *)
(*                                                                           *)
(* The paths: in_status 1 (the function returns at once with the record type *)
(* 23); the 5 bytes of the header already in header_in (hwc = 5: the point   *)
(* is reached with nothing received); the missing bytes of the header        *)
(* already in buffer_in (case Z: the call of s2n_recv_buffer_in finds        *)
(* nothing to receive); and the receive of the missing bytes (N): the        *)
(* allocation of buffer_in fails (S2N_ERR_ALLOC), or buffer_in was empty     *)
(* (shape A: the receive allocates its block of 16384 bytes) or an owned     *)
(* block (shape B), and the receive completes the header, or the callback    *)
(* reports the end of the input, or blocks, or fails. The call of            *)
(* s2n_recv_buffer_in goes through the theorem of                            *)
(* s2n_recv_buffer_in_heap_spec.ml, with the cursors after its compaction    *)
(* made existential (S2N_RFH_RBI_EX), and the heap tactics of                *)
(* utils/alloc_call.ml (the allocator snapshot is kept for the live blocks   *)
(* other than the block of buffer_in).                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_prefix_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_heap_cbw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_codes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;


(* ------------------------------------------------------------------------- *)
(* Helpers copied from s2n_read_full_record_codes_proof.ml (the lemmas and   *)
(* tactics of the proof of the statement of the codes file that this proof   *)
(* uses, with the prefix S2N_RFK_ in place of S2N_RFC_).                     *)
(* ------------------------------------------------------------------------- *)


let S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_read_full_record"; "s2n_stuffer_rewind_read";
                         "s2n_connection_apply_error_blinding";
                         "plt_tls_get_addr"];;

let S2N_RFK_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RFK_VAL5 = prove
 (`val(word 5:int32) = 5`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Chains of zero extensions *)

let S2N_RFK_WORD_ZX_ZX = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> word_zx(word_zx x:N word):P word = word_zx x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:M word` VAL_BOUND) THEN
  MATCH_MP_TAC(ARITH_RULE `a <= b ==> x < a ==> x < b`) THEN
  ASM_REWRITE_TAC[LE_EXP] THEN ARITH_TAC);;

let S2N_RFK_ZX_CONV =
  SIMP_CONV[WORD_ZX_ZX; S2N_RFK_WORD_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8;
            DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

(* The csel of the smaller of two 32-bit values a and b *)

let S2N_RFK_CSEL32_LE = prove
 (`!a b:int32.
     val b <= val a
     ==> (if ~(&(val a) - &(val b):int = &(val(word_sub a b)) /\
              ~(val(word_sub a b) = 0))
          then a else b) = b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_sub a b:int32) = val a - val b` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC);;

let S2N_RFK_CSEL32_LT = prove
 (`!a b:int32.
     val a < val b
     ==> (if ~(&(val a) - &(val b):int = &(val(word_sub a b)) /\
              ~(val(word_sub a b) = 0))
          then a else b) = a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(&(val(a:int32)) - &(val(b:int32)):int =
                  &(val(word_sub a b)))`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(INT_ARITH `x < y /\ &0 <= z ==> ~(x - y:int = z)`) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; INT_POS]);;

(* Subregions of a region and a pointer into a blob *)

let S2N_RFK_NONOVERLAPPING_SUB = prove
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

let S2N_RFK_SUB_LIST_APPEND_RIGHT = prove
 (`!(l1:A list) l2 i n.
     SUB_LIST(LENGTH l1 + i,n) (APPEND l1 l2) = SUB_LIST(i,n) l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_RFK_SUB_LIST_APPEND_LEFT = prove
 (`!(l:A list) m p q.
     p + q <= LENGTH l ==> SUB_LIST(p,q) (APPEND l m) = SUB_LIST(p,q) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND] THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THENL
   [INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC] THEN
    DISCH_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES; LE_SUC] THEN
    ASM_SIMP_TAC[]]);;

let S2N_RFK_SUB_LIST_APPEND_0 = prove
 (`!(l1:A list) l2 n.
     SUB_LIST(0,LENGTH l1 + n) (APPEND l1 l2) = APPEND l1 (SUB_LIST(0,n) l2)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_RFK_LENGTH_BYTELIST = prove
 (`!(a:int64) n s. LENGTH(read (memory :> bytelist(a,n)) s) = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_RFK_BYTELIST_APPEND = prove
 (`!(a:int64) m n l1 l2 s.
     read (memory :> bytelist(a,m)) s = l1 /\
     read (memory :> bytelist(word_add a (word m),n)) s = l2
     ==> read (memory :> bytelist(a,m + n)) s = APPEND l1 l2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(l1:byte list) = m /\ LENGTH(l2:byte list) = n`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[S2N_RFK_LENGTH_BYTELIST]; ALL_TAC] THEN
  MP_TAC(INST [`a:int64`,`pc:int64`; `read memory s`,`s:int64->byte`]
          (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; GSYM READ_COMPONENT_COMPOSE]);;

let S2N_RFK_BYTELIST_SPLIT = prove
 (`!(a:int64) m n l s.
     read (memory :> bytelist(a,m + n)) s = l
     ==> read (memory :> bytelist(a,m)) s = SUB_LIST(0,m) l /\
         read (memory :> bytelist(word_add a (word m),n)) s =
         SUB_LIST(m,n) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`a:int64`; `m:num`; `n:num`;
                 `read (memory :> bytelist(a:int64,m)) s`;
                 `read (memory :> bytelist(word_add (a:int64) (word m),n)) s`;
                 `s:armstate`] S2N_RFK_BYTELIST_APPEND) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `m:num`; `s:armstate`]
                S2N_RFK_LENGTH_BYTELIST) THEN
  MP_TAC(ISPECL [`word_add (a:int64) (word m)`; `n:num`; `s:armstate`]
                S2N_RFK_LENGTH_BYTELIST) THEN
  SPEC_TAC(`read (memory :> bytelist(word_add (a:int64) (word m),n)) s`,
           `l2:byte list`) THEN
  SPEC_TAC(`read (memory :> bytelist(a:int64,m)) s`,`l1:byte list`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THENL
   [SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH];
    MP_TAC(ISPECL [`l1:byte list`; `l2:byte list`; `0`;
                   `LENGTH(l2:byte list)`]
                  S2N_RFK_SUB_LIST_APPEND_RIGHT) THEN
    REWRITE_TAC[ADD_CLAUSES; SUB_LIST_LENGTH] THEN SIMP_TAC[]]);;

let S2N_RFK_BYTES_OF_LIST = prove
 (`!(a:int64) n k l s.
     read (memory :> bytelist(a,n)) s = l /\ k <= n
     ==> read (memory :> bytes(a,k)) s = num_of_bytelist(SUB_LIST(0,k) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP S2N_RFK_BYTELIST_SPLIT) THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN SIMP_TAC[]);;

let S2N_RFK_LIST_OF_BYTES = prove
 (`!(a:int64) l s.
     read (memory :> bytes(a,LENGTH l)) s = num_of_bytelist l
     ==> read (memory :> bytelist(a,LENGTH l)) s = l`,
  SIMP_TAC[READ_BYTELIST_EQ_BYTES]);;

(* The 5 header bytes: hb, then the first k bytes of the stream after it *)

let S2N_RFK_HEADER_LEMMA = prove
 (`!(hb:byte list) ub l m h k t v len.
     LENGTH hb = h /\ h <= 5 /\ k = 5 - h /\ k <= LENGTH ub + m /\
     m <= LENGTH l /\
     (5 <= LENGTH(APPEND hb (APPEND ub l))
      ==> SUB_LIST(0,5) (APPEND hb (APPEND ub l)) =
          CONS t (APPEND (tls_u16 v) (tls_u16 len)))
     ==> APPEND hb (SUB_LIST(0,k) (APPEND ub (SUB_LIST(0,m) l))) =
         CONS t (APPEND (tls_u16 v) (tls_u16 len))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `SUB_LIST(0,k) (APPEND ub (SUB_LIST(0,m) l)) =
                SUB_LIST(0,k) (APPEND (ub:byte list) l)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`APPEND (ub:byte list) (SUB_LIST(0,m) l)`;
                   `SUB_LIST(m,LENGTH l - m) (l:byte list)`; `0`; `k:num`]
                  S2N_RFK_SUB_LIST_APPEND_LEFT) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; SUB_LIST_TOPSPLIT; ADD_CLAUSES;
                LENGTH_APPEND; LENGTH_SUB_LIST] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUB_0; ARITH_RULE `m <= n ==> MIN m n = m`] THEN
      ASM_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`hb:byte list`; `APPEND (ub:byte list) l`; `k:num`]
                S2N_RFK_SUB_LIST_APPEND_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `h + 5 - h = 5` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC);;

let S2N_RFK_PEER_SUB = prove
 (`!mode (p:int64) a b n (x:int64) k.
     a + n <= s2n_crypto_parameters_size /\
     b + n <= s2n_crypto_parameters_size /\
     nonoverlapping (p,s2n_crypto_parameters_size) (x,k)
     ==> nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode p a b,n) (x,k) /\
         nonoverlapping (x,k) (s2n_record_parse_peer_gcc13_O2 mode p a b,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  MATCH_MP_TAC S2N_RFK_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `s2n_crypto_parameters_size:num` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RFK_PEER_ADD = prove
 (`!mode (p:int64) a b c.
     word_add (s2n_record_parse_peer_gcc13_O2 mode p a b) (word c) =
     s2n_record_parse_peer_gcc13_O2 mode p (a + c) (b + c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let S2N_RFK_COPY =
  let th0 = SPEC_ALL S2N_STUFFER_COPY_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 = INST [`word_add conn (word 1632):int64`,`to:int64`;
                  `word_add conn (word 1624):int64`,`tdata:int64`;
                  `word 5:int32`,`tsize:int32`] th0 in
  let th2 = REWRITE_RULE[S2N_RFK_VAL5] th1 in
  let th = GENL [`conn:int64`; `from:int64`; `len:int32`; `fdata:int64`;
                 `frc:int32`; `fwc:int32`; `x:num`; `twc:int32`;
                 `thwm:int32`; `tfl:byte`; `pc:num`; `returnaddress:int64`;
                 `stackpointer:int64`; `tga:int64`; `mmf:int64`;
                 `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
                 `e0:int32`] th2 in
  let vs,body = strip_forall(concl th) in
  let p,ens = dest_imp body in
  let c' = `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
            MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144)]
            ,,
            MAYCHANGE [memory :> bytes(word_add from (word 24),4);
                       memory :> bytes(word_add (word_add conn (word 1632))
                                                (word 28),8);
                       memory :> bytes(word_add (word_add conn (word 1624))
                                                (word(val(twc:int32))),
                                       val(len:int32));
                       memory :> bytes(tlsb,libs2n_tls_size)]` in
  let ens' = mk_comb(rator ens,c') in
  prove(list_mk_forall(vs,mk_imp(p,ens')),
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC (rand ens) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      TRY COND_CASES_TAC THEN SUBSUMED_MAYCHANGE_TAC;
      FIRST_X_ASSUM(fun pth -> ACCEPT_TAC(MP (SPECL vs th) pth))]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the calls: S2N_RFC_AT t k is t at the state sk; S2N_RFC_SIM   *)
(* calls an image function by its theorem, S2N_RFC_NSIM by its theorem with  *)
(* the arguments named by the theorem's variables; S2N_RFC_CONTRACT_TAC lab  *)
(* args k calls by the contract labelled lab (args at the state of the call, *)
(* before the step k); S2N_RFC_COND_TAC splits on the condition of a         *)
(* conditional assumption left by a callee; S2N_RFC_WREG_TAC proves a fact   *)
(* about a W register from those about the X registers.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_RFK_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

let S2N_RFK_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, th);;

(* The postcondition of an EK variant (success ==> the code is as before,    *)
(* with the code abbreviated before the call) is resolved at the call, as    *)
(* its antecedent holds there and the next step would lose it                *)

let S2N_RFK_EK_RESOLVE_TAC k =
  let errk = S2N_RFK_AT `read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s` k in
  TRY(FIRST_X_ASSUM(fun th ->
        let c = concl th in
        if is_imp c && is_eq(rand c) && lhand(rand c) = errk then
          SUBGOAL_THEN (rand c) ASSUME_TAC THENL
           [MP_TAC th THEN ASM_REWRITE_TAC[]; ALL_TAC]
        else failwith "S2N_RFC_EK_RESOLVE_TAC"));;

let S2N_RFK_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_cond(concl th) then
      let p,_ = dest_cond(concl th) in
      ASM_CASES_TAC p THENL
       [MP_TAC(REWRITE_RULE[ASSUME p] th);
        MP_TAC(REWRITE_RULE[ASSUME(mk_neg p)] th)] THEN
      STRIP_TAC
    else failwith "S2N_RFC_COND_TAC");;

(* ------------------------------------------------------------------------- *)
(* S2N_RFC_RUN_TAC stops: S2N_RUN_TAC of common.ml, stopping also at the     *)
(* offsets in stops (the calls of the error blinding, which the entry does). *)
(* ------------------------------------------------------------------------- *)

let S2N_RFK_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RFC_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_RFC_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RFC_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) stops ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match (try pc_offset (value asl pcread s) with Failure _ -> None) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_RFC_RUN_TAC: TLS variable")
              | None -> failwith "S2N_RFC_RUN_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* The regions of the fields of the peer in p (the IV at ivp, the MAC state  *)
(* at mac, the sequence number at seqp and the AEAD context at key + 8) are  *)
(* disjoint from each region that p is disjoint from: S2N_RFC_PEER_FACTS_TAC *)
(* adds those facts for the nonoverlapping assumptions about p.              *)
(* ------------------------------------------------------------------------- *)

let S2N_RFK_PEER_FACTS_TAC =
  let pp = `p:int64,952` in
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
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_RFK_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      MAP_EVERY (fun rth ->
        let r = rand(concl rth) in
        let th = SPECL [mode; `p:int64`; a; b; n; fst(dest_pair r);
                        snd(dest_pair r)] S2N_RFK_PEER_SUB in
        let th1 = REWRITE_RULE[eqth] th in
        let th2 = MP th1 (CONJ (le a n) (CONJ (le b n) rth)) in
        STRIP_ASSUME_TAC th2) regths in
    MAP_EVERY one fields);;

let S2N_RFK_NOWRAP = prove
 (`!(a:int64) n.
     nonoverlapping (a,n) (word 0,1) /\ 0 < n /\ n <= 2 EXP 64
     ==> val a + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`2 EXP 64 - val(a:int64)`; `0`]) THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`; WORD_ADD_0] THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64;
              VAL_WORD_0] THEN
  SUBGOAL_THEN `(2 EXP 64 - val(a:int64)) MOD 2 EXP 64 = 2 EXP 64 - val a`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(a:int64) + (2 EXP 64 - val a) = 2 EXP 64`
  SUBST1_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]);;

(* The goals about the code of a receive that failed *)

let S2N_RFK_CODES_TAC =
  FIRST
   [ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_REDUCE_CONV) THEN
    TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        TRY(CONV_TAC WORD_REDUCE_CONV) THEN REWRITE_TAC[]) THEN
    REWRITE_TAC[] THEN NO_TAC;
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) &&
      can (find_term ((=) `fair:bool`)) (lhand(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC];;

let S2N_RFK_REREAD_TAC k =
  S2N_RFK_SIM S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add conn (word 1632):int64`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] k;;

(* ------------------------------------------------------------------------- *)
(* The call of the contract of the error blinding: as S2N_RFC_CONTRACT_TAC,  *)
(* with the implications of its precondition (the facts about the data of in *)
(* and the configuration hold when these are not NULL) introduced.           *)
(* ------------------------------------------------------------------------- *)

let S2N_RFK_CONTRACT2_TAC lab args k =
  REMOVE_THEN lab (fun th ->
    MP_TAC(SPECL (map (fun t -> S2N_RFK_AT t (k - 1)) args) th) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[ALL; ALLPAIRS; NONOVERLAPPING_CLAUSES] THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT(CONJ_TAC ORELSE DISCH_TAC) THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC; ALL_TAC] THEN
    ARM_BIGSTEP_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC
     ("s"^string_of_int k) THEN
    LABEL_TAC lab th);;

let S2N_RFK_MAIN_BLIND_TAC k =
  ABBREV_TAC
   (mk_eq(`ebl:int32`,
          S2N_RFK_AT `read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s` (k-1))) THEN
  S2N_RFK_CONTRACT2_TAC "bl"
   [`word_add (word_sub (stackpointer:int64) (word 96)) (word 88)`;
    `read X30 s`; `read SP s`; `ebl:int32`;
    `read (memory :> bytes64(word_add (conn:int64) (word 1712))) s`;
    `read (memory :> bytes32(word_add (conn:int64) (word 1744))) s`;
    `read (memory :> bytes8(word_add (conn:int64) (word 1748))) s`;
    `read (memory :> bytes32(cfg:int64)) s`;
    `read (memory :> bytes32(word_add (cfg:int64)
                              (word s2n_config__max_blinding))) s`;
    `read (memory :> bytes32(word_add (conn:int64)
                              (word s2n_connection__blinding))) s`;
    `read (memory :> bytes(ka:int64,kl:num)) s`] k;;

let s2n_rfk_main_subs =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  [layout "s2n_calculate_stacktrace",
   (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_stuffer_reread", S2N_RFK_REREAD_TAC;
   layout "s2n_connection_apply_error_blinding", S2N_RFK_MAIN_BLIND_TAC];;

let S2N_RFK_MAIN_RUN_TAC =
  S2N_RFK_RUN_TAC
   (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC,s2n_rfk_main_subs) [];;

(* Before S2N_RFC_HDR after the copy (state k): the 5 header bytes, the     *)
(* cursors of header_in and buffer_in, and the bytes of buffer_in after its *)
(* new read cursor, for the stream x of buffer_in from brc (nx bytes: ub or *)
(* APPEND ub (SUB_LIST(0,m) (inp st)), m received) and its write cursor wcv *)

let S2N_RFK_PREHDR_TAC (m,x,nx,wcv) k =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  let at t = vsubst [s,`s:armstate`] t in
  let l = vsubst [x,`x:byte list`]
           `SUB_LIST(0,5 - val(hwc:int32)) (x:byte list)` in
  SUBGOAL_THEN (vsubst [l,`l:byte list`]
                 `LENGTH(l:byte list) = 5 - val(hwc:int32)`)
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST; LENGTH_APPEND; SUB_0] THEN
    TRY(REWRITE_TAC[LENGTH_SUB_LIST; SUB_0]) THEN
    REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN TRY REFL_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[MIN] THEN
    TRY COND_CASES_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   (at (vsubst [l,`l:byte list`]
     `read (memory :> bytelist(word_add conn (word(1624 + val(hwc:int32))),
                               5 - val hwc)) s = (l:byte list)`))
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add conn (word(1624 + val(hwc:int32))):int64`;
                   l; s] S2N_RFK_LIST_OF_BYTES) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN (at `read (memory :> bytelist(word_add conn (word 1624),5)) s =
                    CONS t (APPEND (tls_u16 v) (tls_u16 len))`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add conn (word 1624):int64`; `val(hwc:int32)`;
                   `5 - val(hwc:int32)`; `hb:byte list`; l; s]
                  S2N_RFK_BYTELIST_APPEND) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `val(hwc:int32) + 5 - val hwc = 5` SUBST1_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`hb:byte list`; `ub:byte list`; `inp(st:num):byte list`;
                   m; `val(hwc:int32)`; `5 - val(hwc:int32)`; `t:byte`;
                   `v:int16`; `len:int16`] S2N_RFK_HEADER_LEMMA) THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) =
    at `read (memory :> bytes32(word_add conn (word 1660))) s`)) THEN
  REWRITE_TAC[WORD_RULE `word_add x (word_sub y x):int32 = y`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `word_add brc (word_sub (word 5) hwc):int32 =
                word((val brc + 5) - val hwc) /\
                val(word((val(brc:int32) + 5) - val(hwc:int32)):int32) =
                (val brc + 5) - val hwc`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RFK_VAL_WORD32 THEN
      MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32] THEN S2N_VAL_ARITH_TAC;
      DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
      ASM_REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN
      SUBGOAL_THEN
       `val(brc:int32) + 5 - val(hwc:int32) = (val brc + 5) - val hwc`
      SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32] THEN S2N_VAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) =
    at `read (memory :> bytes32(word_add conn (word 1696))) s`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   (at (vsubst [wcv,`wcv:num`; nx,`nx:num`; x,`x:byte list`]
     `read (memory :> bytelist(word_add bdata
         (word((val(brc:int32) + 5) - val(hwc:int32))),
         wcv - ((val brc + 5) - val hwc))) s =
      SUB_LIST(5 - val hwc,nx - (5 - val hwc)) (x:byte list)`))
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add bdata (word(val(brc:int32))):int64`;
                   `5 - val(hwc:int32)`;
                   vsubst [nx,`nx:num`] `nx - (5 - val(hwc:int32))`;
                   x; s] S2N_RFK_BYTELIST_SPLIT) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       (vsubst [nx,`nx:num`]
         `(5 - val(hwc:int32)) + (nx - (5 - val hwc)) = nx`)
      SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    SUBGOAL_THEN
     `val(brc:int32) + 5 - val(hwc:int32) = (val brc + 5) - val hwc`
    SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [wcv,`wcv:num`; nx,`nx:num`]
       `wcv - ((val(brc:int32) + 5) - val(hwc:int32)) =
        nx - (5 - val hwc)`)
    SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The paths with hwc < 5. With enough bytes in buffer_in for the header     *)
(* (S2N_RFC_ENOUGH_TAC) nothing is received for it; otherwise                *)
(* s2n_recv_buffer_in receives m bytes (S2N_RFC_RECV_OK_TAC if they complete *)
(* the header, S2N_RFC_RECV_FAIL_TAC otherwise, for its two outcomes of      *)
(* read_closed). The ends abbreviate the values of hwc, len and the cursors  *)
(* of buffer_in (for the frame), and give the m of the statement: the bytes  *)
(* received for the header, plus those m' received for the fragment.         *)
(* ------------------------------------------------------------------------- *)

(* The high water mark of header_in after the copy of the missing header   *)
(* bytes: 5                                                                *)

let S2N_RFK_HWM5 = prove
 (`!h:int32. val h <= 5 ==> (if 5 <= val h then h else word 5) = word 5`,
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let S2N_RFK_HWM5_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_add x (word_sub y x):int32 = y`;
                              S2N_RFK_VAL5]) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `val(hhwm:int32) <= 5`
    then RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_RFK_HWM5 th])
    else NO_TAC);;

(* Linear arithmetic with the assumptions about numbers whose variables    *)
(* all occur in the goal (fast with many assumptions)                       *)

let S2N_RFK_ARITH_TAC =
  let numty = `:num` in
  let is_num_relop tm =
    exists (fun op -> is_binary op tm &&
                      (let x,_ = dest_binary op tm in type_of x = numty))
           ["=";"<";"<=";">";">="] in
  let ok tm = is_num_relop tm || (is_neg tm && is_num_relop (dest_neg tm)) in
  W(fun (asl,w) ->
    let vs = frees w in
    let sel = filter (fun (_,th) -> let c = concl th in
                ok c && subset (frees c) vs) asl in
    MAP_EVERY (MP_TAC o snd) sel THEN CONV_TAC ARITH_RULE);;
(* the terms of the case splits of the proof *)
let S2N_RFH_Z_TM = `~(bdata:int64 = word 0) /\ 5 - val(hwc:int32) <=
  val(bwc:int32) - val(brc:int32)`;;
let S2N_RFH_NZ_TM = `bdata:int64 = word 0 /\ pb:int64 = word 0`;;


let S2N_RFH_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_RFH_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_RFH_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_RFH_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_RFH_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_RFH_STACK_BOUND = prove
 (`!(sp:int64) sk k a n.
     nonoverlapping (word_sub sp (word sk),sk + k) (a,n) /\ ~(n = 0)
     ==> sk + k <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `sk + k = 0` THEN
  ASM_REWRITE_TAC[LE_0] THEN
  MP_TAC(ISPECL [`2 EXP 64`; `val(word_sub sp (word sk):int64)`;
                 `sk + k:num`; `val(a:int64)`; `n:num`]
                NONOVERLAPPING_IMP_SMALL_2) THEN
  ASM_REWRITE_TAC[GSYM DIMINDEX_64; GSYM nonoverlapping] THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

(* word_sub (word_add x (word c)) (word(y + k)) for numerals c >= k, as      *)
(* word_sub (word_add x (word(c - k))) (word y) or word_sub x (word y)       *)

let S2N_RFH_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;


let S2N_RFH_ALL_FILTER = prove
 (`!(P:A->bool) Q l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; FILTER] THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[ALL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_RFH_SNAPSHOT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hr = el 2 (snd(strip_comb(concl model_th)))
    and lv = el 3 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lth =
      if is_comb blocks && rator blocks = lv &&
         rand blocks = rand(rator(concl hth))
      then [CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth))]
      else
        (match blocks with
           Comb(Comb(Const("FILTER",_),q),l) ->
             (try
                let cth =
                  if is_comb l && rator l = lv &&
                     rand l = rand(rator(concl hth))
                  then CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE
                                  (CONJ model_th hth))
                  else snd(find (fun (_,th) -> match concl th with
                    Comb(Comb(Const("ALL",_),
                              Abs(b,Comb(Comb(Const("EX",_),
                                Comb(Const("contained",_),b')),_))),l') ->
                      b' = b && l' = l
                  | _ -> false) asl) in
                [MP (ISPECL [rand(rator(concl cth)); q; l]
                       S2N_RFH_ALL_FILTER) cth]
              with Failure _ -> [])
         | _ -> []) in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_RFH_SIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_RFH_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_RFH_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_RFH_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_RFH_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_RFH_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* Frames: a copy of the tactics of alloc_call.ml that show that a range is  *)
(* contained in a region of the frame, with ALLOC_CONTAINED_TAC extended to  *)
(* an address that is the sum of the base of the region and a symbolic       *)
(* offset (word_add b0 (word(c + e)) in the region at word_add b0 (word c))  *)

let S2N_RFH_CONTAINED_TAC =
  let plus = `(+):num->num->num` in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t =
          if a = b then `0` else
          match a with
            Comb(Comb(Const("word_add",_),b'),Comb(Const("word",_),j))
              when b' = b -> j
          | Comb(Comb(Const("word_add",_),b0),
                 Comb(Const("word",_),Comb(Comb(Const("+",_),c'),e)))
              when (match b with
                      Comb(Comb(Const("word_add",_),b0'),
                           Comb(Const("word",_),c)) ->
                        b0' = b0 && is_numeral c && c' = c
                    | _ -> false) -> e
          | _ ->
            let sp,wsk = (match b with
                Comb(Comb(Const("word_sub",_),sp),wsk) -> sp,wsk
              | _ -> failwith "S2N_RFH_CONTAINED_TAC") in
            let sk = rand wsk in
            match a with
              _ when a = sp -> sk
            | Comb(Comb(Const("word_add",_),sp'),Comb(Const("word",_),j))
                when sp' = sp -> mk_binop plus sk j
            | Comb(Comb(Const("word_sub",_),
                        Comb(Comb(Const("word_add",_),sp'),
                             Comb(Const("word",_),j))),wsk')
                when sp' = sp && wsk' = wsk -> j
            | _ -> failwith "S2N_RFH_CONTAINED_TAC" in
        let nty = hd(snd(dest_type(type_of a))) in
        let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                              mk_comb(mk_const("word",[nty,`:N`]),t)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [t; t] (INST_TYPE [nty,`:N`] VAL_WORD_LE))) THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num`))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_RFH_CONTAINED_TAC");;

let S2N_RFH_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_RFH_CONTAINED_TAC in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_RFH_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_RFH_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_RFH_FINAL_STATE_TAC sv =
  S2N_RFH_IDEMPOT_TAC THEN
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_RFH_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* The snapshot gives ALL P l; the goal may want ALL P (FILTER Q l): add   *)
(* the instances of S2N_RFH_ALL_FILTER that the goal wants                  *)

let S2N_RFH_FILTER_FACTS_TAC =
  W(fun (asl,w) ->
    let is_allfilter t =
      match t with
        Comb(Comb(Const("ALL",_),_),Comb(Comb(Const("FILTER",_),_),_)) -> true
      | _ -> false in
    let fts = find_terms is_allfilter w in
    MAP_EVERY (fun t ->
      let p = rand(rator t) and fl = rand t in
      let q = rand(rator fl) and l = rand fl in
      let want = mk_comb(mk_comb(rator(rator t),p),l) in
      match (try Some(snd(find (fun (_,th) -> aconv (concl th) want) asl))
             with Failure _ -> None) with
        Some th -> ASSUME_TAC(MP (ISPECL [p;q;l] S2N_RFH_ALL_FILTER) th)
      | None -> ALL_TAC) fts);;

(* The fields of the parameters p that the code reads or writes (the keys,  *)
(* the sequence number, the MAC state) are apart from the regions of the    *)
(* allocator, if p is: the calls carry the facts about them only if they    *)
(* can show that                                                            *)

let S2N_RFH_ALL_PEER = prove
 (`!mode (p:int64) a b n (regions:(int64#num)list).
     a + n <= s2n_crypto_parameters_size /\
     b + n <= s2n_crypto_parameters_size /\
     ALL (nonoverlapping (p,s2n_crypto_parameters_size)) regions
     ==> ALL (nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode p a b,n))
             regions`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int64`; `k:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x:int64,k:num)` o
    REWRITE_RULE[GSYM ALL_MEM] o
    check (fun th -> can (term_match []
      `ALL (nonoverlapping (p:int64,s2n_crypto_parameters_size)) regions`)
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`mode:int32`; `p:int64`; `a:num`; `b:num`; `n:num`; `x:int64`;
                `k:num`] S2N_RFK_PEER_SUB) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_RFH_PEER_ALL_TAC =
  let pp = `p:int64,952` in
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
    let allp = snd(find (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),l)),r) ->
          l = pp && type_of r = `:(int64#num)list` &&
          (match r with Var _ -> true | _ -> false)
      | _ -> false) asl) in
    let regs = rand(concl allp) in
    let one (x,(a,b,n)) =
      let eqth =
        match x with
          Comb(Comb(Const("word_add",_),key),_) ->
            let th = peq asl key in
            let th1 = AP_THM (AP_TERM `word_add:int64->int64->int64` th)
                        `word 8:int64` in
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_RFK_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      let th = SPECL [mode; `p:int64`; a; b; n; regs] S2N_RFH_ALL_PEER in
      let th1 = REWRITE_RULE[eqth] th in
      ASSUME_TAC(MP th1 (CONJ (le a n) (CONJ (le b n) allp))) in
    MAP_EVERY one fields);;

(* The corollary of the heap theorem of s2n_recv_buffer_in in which the     *)
(* cursors after the shift and its test (brc1, bwc1, sh) are existential    *)
(* in the postcondition: variables of the proof of a caller                 *)

let S2N_RFH_ENS_WEAK = prove
 (`!(step:A->A->bool) P (Q:A->bool) (Q':A->bool) C.
     (!s. Q s ==> Q' s) ==> ensures step P Q C ==> ensures step P Q' C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[]);;

(* The callee statement with its window skh + 192 + cbw written as sw + 448 *)
(* for a variable sw with skh + cbw = sw + 256 (the stack region of the *)
(* statements of the proofs has the window variable sw) *)

let S2N_RFH_RBI_SW =
  let th = S2N_RECV_BUFFER_IN_HEAP_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs,bod = strip_forall(concl th) in
  let hyp,ens = dest_imp bod in
  let win = rfc_map (fun t -> t = `skh + 192 + cbw`) (fun _ -> `sw + 448`) in
  let stmt = list_mk_forall(vs @ [`sw:num`],
    mk_imp(mk_conj(win hyp,`skh + cbw = sw + 256`),win ens)) in
  prove(stmt,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun hth ->
      let h,e = CONJ_PAIR hth in
      let weq = MP (ARITH_RULE `skh + cbw = sw + 256
                                ==> skh + 192 + cbw = sw + 448`) e in
      ACCEPT_TAC(MP (REWRITE_RULE[weq] (SPEC_ALL th)) h)));;

let S2N_RFH_RBI_EX =
  let th = S2N_RFH_RBI_SW in
  let vs,bod = strip_forall(concl th) in
  let hyp,ens = dest_imp bod in
  let hcs = conjuncts hyp in
  let is_def v t = is_eq t && lhand t = v in
  let shc = find (is_def `sh:bool`) hcs
  and brcc = find (is_def `brc1:int32`) hcs
  and bwcc = find (is_def `bwc1:int32`) hcs in
  let hcs' = filter (fun t -> t <> shc && t <> brcc && t <> bwcc) hcs in
  let form = rand shc in
  let sub t = vsubst [form,`sh:bool`] t in
  let brct = sub (rand brcc) and bwct = sub (rand bwcc) in
  let c,args = strip_comb ens in
  let q = el 2 args in
  let s,qb = dest_abs q in
  let qb' = list_mk_exists([`brc1:int32`;`bwc1:int32`;`sh:bool`],
             list_mk_conj [shc; brcc; bwcc; qb]) in
  let q' = mk_abs(s,qb') in
  let ens' = list_mk_comb(c,[el 0 args; el 1 args; q'; el 3 args]) in
  let vs' = filter (fun v -> not(mem v [`brc1:int32`;`bwc1:int32`;`sh:bool`]))
            vs in
  let stmt = list_mk_forall(vs',mk_imp(list_mk_conj hcs',ens')) in
  let insts = map (fun v ->
      if v = `brc1:int32` then brct else if v = `bwc1:int32` then bwct
      else if v = `sh:bool` then form else v) vs in
  prove(stmt,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL insts th) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC S2N_RFH_ENS_WEAK THEN
    X_GEN_TAC `s:armstate` THEN BETA_TAC THEN DISCH_TAC THEN
    EXISTS_TAC brct THEN EXISTS_TAC bwct THEN EXISTS_TAC form THEN
    ASM_REWRITE_TAC[]);;

let S2N_RFH_FINAL_TAC =
  W(fun (asl,w) -> S2N_RFH_FINAL_STATE_TAC (rand w)) THEN
  S2N_RFH_FILTER_FACTS_TAC THEN ASM_REWRITE_TAC[];;
let S2N_RFH_STACKWORD_TAC =
  CONV_TAC S2N_STACK_ADDR_CONV THEN ASM_REWRITE_TAC[];;

(* The block of buffer_in (or its empty region when it has no data) is      *)
(* disjoint from what is disjoint from all the regions                      *)

let S2N_RFH_BLOCK_NONOV = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H) s
    (bdata:int64) (bsize:int32) (ball:int32) (xa:int64) (xn:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     (bdata = word 0 ==> bsize = word 0) /\
     (~(bdata = word 0) ==> MEM (bdata,val ball) (live h) /\
                            val bsize <= val ball) /\
     ALL (nonoverlapping (xa,xn)) regions
     ==> nonoverlapping (bdata,val bsize) (xa,xn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `bdata:int64 = word 0` THENL
   [MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ1_TAC THEN
    SUBGOAL_THEN `bsize:int32 = word 0` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[VAL_WORD_0]];
    SUBGOAL_THEN `MEM (bdata:int64,val(ball:int32)) (live (h:H)) /\
                  val(bsize:int32) <= val ball` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ
      (ASSUME `allocator_model regions align (heap_repr:H->armstate->bool)
                live alloc free`)
      (ASSUME `(heap_repr:H->armstate->bool) (h:H) s`))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(bdata:int64,val(ball:int32))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `nonoverlapping (bdata:int64,val(ball:int32))
      (xa:int64,xn:num)` ASSUME_TAC
    THENL
     [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(bdata:int64,val(ball:int32))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
      REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ASM_ARITH_TAC;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]]]);;

let S2N_RFH_LABEL_BYTES = prove
 (`!(hb:byte list) ub l h m.
     LENGTH hb = h /\ h <= 5 /\ 5 - h <= LENGTH ub + m
     ==> SUB_LIST(5,(h + LENGTH ub + m) - 5)
                 (APPEND hb (APPEND ub (SUB_LIST(0,m) l))) =
         SUB_LIST(5 - h,(LENGTH ub + m) - (5 - h))
                 (APPEND ub (SUB_LIST(0,m) l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`hb:byte list`;
                 `APPEND (ub:byte list) (SUB_LIST(0,m) (l:byte list))`;
                 `5 - h`; `(h + LENGTH(ub:byte list) + m) - 5`]
                S2N_RFK_SUB_LIST_APPEND_RIGHT) THEN
  SUBGOAL_THEN `LENGTH(hb:byte list) + (5 - h) = 5` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(h + LENGTH(ub:byte list) + m) - 5 =
                (LENGTH ub + m) - (5 - h)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let S2N_RFH_VAL_ADD = prove
 (`!(a:int64) k. val a + k < 2 EXP 64
                 ==> val(word_add a (word k)) = val a + k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RFH_NZ_ADD = prove
 (`!(a:int64) k. 0 < k /\ val a + k < 2 EXP 64
                 ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN
  MP_TAC(SPECL [`a:int64`; `k:num`] S2N_RFH_VAL_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_RFH_SHAPE_SUM_TAC =
  SUBGOAL_THEN `val(bdata:int64) + val(bsize:int32) <= 2 EXP 64` ASSUME_TAC
  THENL
   [ASM_CASES_TAC `bdata:int64 = word 0` THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `bdata:int64 = word 0`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~(bdata:int64 = word 0)`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC `val(bdata:int64) + val(bsize:int32) < 2 EXP 64` THEN
      ARITH_TAC];
    ALL_TAC];;

let S2N_RFH_HWCLT5_FACTS_TAC =
  SUBGOAL_THEN `val(hwc:int32) < 5` ASSUME_TAC THENL
   [UNDISCH_TAC `~(val(hwc:int32) = 5)` THEN
    UNDISCH_TAC `val(hwc:int32) <= val(hhwm:int32)` THEN
    UNDISCH_TAC `val(hhwm:int32) <= 5` THEN ARITH_TAC; ALL_TAC] THEN
  (* brc = hwc is kept as two inequalities, and the implication is removed: *)
  (* an equation val brc = val hwc among the assumptions rewrites the facts  *)
  (* that the calls need (their preconditions are about brc) *)
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `val(hwc:int32) < 5` &&
       rand(concl th) = `val(brc:int32) = val(hwc:int32)`
    then
      (let c = MATCH_MP (ARITH_RULE `x:num = y ==> y <= x /\ x <= y`)
                 (MP th (ASSUME `val(hwc:int32) < 5`)) in
       ASSUME_TAC(CONJUNCT1 c) THEN ASSUME_TAC(CONJUNCT2 c))
    else failwith "HWCLT5: brc = hwc") THEN
  SUBGOAL_THEN `val(hwc:int32) <= 5` ASSUME_TAC THENL
   [UNDISCH_TAC `val(hwc:int32) < 5` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (word 5) hwc:int32) = 5 - val hwc`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES; S2N_RFK_VAL5]; ALL_TAC] THEN
  SUBGOAL_THEN `5 - val(hwc:int32) < 2 EXP 32 /\ 5 - val(hwc:int32) < 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `val(hwc:int32) < 5` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word(5 - val(hwc:int32)):int64) = 5 - val hwc`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_RFH_SHAPE_SUM_TAC THEN
  SUBGOAL_THEN `val(bwc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
    UNDISCH_TAC `val(bhwm:int32) <= val(bsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub bwc brc:int32) = val bwc - val brc`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN `val(bdata:int64) + val(bwc:int32) <= 2 EXP 64` ASSUME_TAC
  THENL
   [UNDISCH_TAC `val(bdata:int64) + val(bsize:int32) <= 2 EXP 64` THEN
    UNDISCH_TAC `val(bwc:int32) <= val(bsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(5 < val(hwc:int32) + (5 - val hwc)) /\
                val(hwc:int32) + (5 - val hwc) <= 5`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `val(hwc:int32) < 5` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add conn (word 1624):int64) = val conn + 1624`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFH_VAL_ADD THEN
    UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1624):int64 = word 0) /\
                val(word_add conn (word 1624):int64) + 5 <= 2 EXP 64 /\
                ~(word_add conn (word 1672):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RFH_NZ_ADD THEN
      UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      MATCH_MP_TAC S2N_RFH_NZ_ADD THEN
      UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
    `val(word_add conn (word 1624):int64) = val conn + 1624`)) THEN
  SUBGOAL_THEN
   `~(&(val(hwc:int32)) - &4:int = &(val(word_sub hwc (word 4))) /\
      ~(val(word_sub hwc (word 4):int32) = 0))`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `4 <= val(hwc:int32)` THENL
     [SUBGOAL_THEN `val(word_sub hwc (word 4):int32) = 0`
       (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `val(hwc:int32) < 5` THEN
      UNDISCH_TAC `4 <= val(hwc:int32)` THEN ARITH_TAC;
      MATCH_MP_TAC(TAUT `~p ==> ~(p /\ q)`) THEN
      MATCH_MP_TAC(INT_ARITH `x < y /\ &0 <= z ==> ~(x - y:int = z)`) THEN
      REWRITE_TAC[INT_OF_NUM_LT; INT_POS] THEN
      UNDISCH_TAC `~(4 <= val(hwc:int32))` THEN ARITH_TAC];
    ALL_TAC];;

(* Drop the facts about the state that the paths of the prefix do not use   *)
(* (the paths that return after a receive keep the regions cr0 to cr9, the  *)
(* pointers cp and spp, the sequence number seq and the state am of AWS-LC)  *)
let s2n_rfh_dropvars =
  ["nsf"; "rpf"; "mdf"; "szf"; "fnf"; "xff"; "cpf"; "duf"; "opf";
   "hs12"; "sm12"; "ihwm"; "ifl"; "isize"; "idata";
   "ip"; "mn"; "htype"; "sm"; "mode"; "eds"; "apv"; "est"; "clk";
   "cctx"; "cs"; "ra"; "c"; "flg"; "decf"; "ivb"; "actx"];;

let s2n_rfh_dropconsts =
  ["pc + 1017784"; "pc + 230320"; "pc + 205392"; "pc + 203940";
   "pc + 203728"];;

let S2N_RFH_DROP_TAC =
  let contains s sub =
    let ls = String.length s and lsub = String.length sub in
    let rec f i = i + lsub <= ls && (String.sub s i lsub = sub || f (i+1)) in
    f 0 in
  W(fun (asl,w) ->
    let cur = rand w in
    let droppable th =
      let c = concl th in
      can (find_term (fun t -> t = cur)) c &&
      (if is_eq c then
         (let l = lhand c and r = rand c in
          is_comb l && is_comb(rator l) && rator(rator l) =
            `read:(armstate,int64->byte)component->armstate->(int64->byte)`
          ||
          true) &&
         (let l = lhand c in
          (match l with
             Comb(Comb(Const("read",_),cmp),_) ->
               can (find_term (fun t -> t =
                 `memory:(armstate,int64->byte)component`)) cmp
           | _ -> false) &&
          (let r = rand c in
           (is_var r && mem (fst(dest_var r)) s2n_rfh_dropvars) ||
           (let sr = string_of_term r in
            exists (contains sr) ("num_of_wordlist" :: s2n_rfh_dropconsts))))
      else if is_imp c then
        can (find_term (fun t -> match t with
          Const("read",_) -> true | _ -> false)) c &&
        (can (find_term (fun t -> t = `c:int64`)) (lhand c) ||
         can (find_term (fun t -> t = `cs:int64`)) (lhand c))
      else false) in
    MAP_EVERY (fun (n,th) ->
      if droppable th then
        (fun g -> (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl
          th))) g)
      else ALL_TAC) asl);;

let S2N_RFH_FLIP_TAC v =
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = v then ASSUME_TAC(SYM th)
    else failwith "S2N_RFH_FLIP_TAC");;

let S2N_RFH_RBI_ARGS =
  [`conn:int64`; `word(5 - val(hwc:int32)):int64`; `bdata:int64`;
   `bsize:int32`; `brc:int32`; `bwc:int32`; `bhwm:int32`; `bfl:byte`;
   `ball:int32`; `bg:byte`; `ub:byte list`; `cfl:int32`; `recvf:int64`;
   `ctx:int64`; `wb:int64`; `rcl:int32`; `st:num`; `bd:int64`;
   `bsize1:int32`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
   `cont:int64#num->num`; `pb:int64`; `h1:H`; `fm:int64`; `ff:int64`;
   `msf:int64`; `mmf:int64`; `skh:num`; `pc:num`; `read X30 s`;
   `read SP s`; `tga:int64`; `errf:int64`; `eloc:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`; `io:int64`; `iol:num`;
   `inp:num->byte list`; `intr:num->num`; `outp:num->byte list`;
   `fair:bool`; `cbw:num`; `sw:num`];;

let S2N_RFH_RBI_TAC k =
  SUBGOAL_THEN (S2N_RFK_AT `read X1 s = word(5 - val(hwc:int32)):int64`
                 (k-1)) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV S2N_RFK_ZX_CONV) THEN
    REWRITE_TAC[WORD_ADD_0; WORD_SUB_0] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `5 - val(hwc:int32) < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = S2N_RFK_AT `read X1 s` (k-1) &&
    not(rand(concl th) = `word(5 - val(hwc:int32)):int64`))) THEN
  S2N_RFH_SUB_TAC
   (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, S2N_RFH_RBI_EX)
   S2N_RFH_RBI_ARGS k;;

(* The facts that the block of buffer_in is disjoint from the regions that *)
(* the regions are disjoint from, at the state sv (s0)                     *)

let S2N_RFH_BLOCK_FACTS_TAC sv =
  SUBGOAL_THEN `bdata:int64 = word 0 ==> bsize:int32 = word 0` ASSUME_TAC
  THENL
   [FIRST_ASSUM(fun th -> if is_imp(concl th) &&
      lhand(concl th) = `bdata:int64 = word 0` then MP_TAC th
      else failwith "BLOCK_FACTS1") THEN CONV_TAC TAUT; ALL_TAC] THEN
  SUBGOAL_THEN `~(bdata:int64 = word 0)
                ==> MEM (bdata,val(ball:int32)) (live (h:H)) /\
                    val(bsize:int32) <= val ball` ASSUME_TAC
  THENL
   [FIRST_ASSUM(fun th -> if is_imp(concl th) &&
      lhand(concl th) = `~(bdata:int64 = word 0)` then MP_TAC th
      else failwith "BLOCK_FACTS2") THEN CONV_TAC TAUT; ALL_TAC] THEN
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = mk_comb(`(heap_repr:H->armstate->bool)
      (h:H)`,sv)) in
    let i1 = find_th (fun c -> c = `bdata:int64 = word 0 ==> bsize:int32 = word
      0`) in
    let i2 = find_th (fun c -> c = `~(bdata:int64 = word 0)
                ==> MEM (bdata,val(ball:int32)) (live (h:H)) /\
                    val(bsize:int32) <= val ball`) in
    let regs = el 0 (snd(strip_comb(concl model))) in
    let facts = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),
                                      Comb(Comb(Const(",",_),_),_))),r) ->
          r = regs
      | _ -> false) asl in
    let lem = SPECL [el 0 (snd(strip_comb(concl model)));
                     el 1 (snd(strip_comb(concl model)));
                     el 2 (snd(strip_comb(concl model)));
                     el 3 (snd(strip_comb(concl model)));
                     el 4 (snd(strip_comb(concl model)));
                     el 5 (snd(strip_comb(concl model)));
                     `h:H`; sv; `bdata:int64`; `bsize:int32`; `ball:int32`]
                    S2N_RFH_BLOCK_NONOV in
    MAP_EVERY (fun (_,fth) ->
      let a,n = dest_pair(rand(rand(rator(concl fth)))) in
      ignore(a,n);
      let th = SPECL [a;n] lem in
      ASSUME_TAC(MP th (CONJ model (CONJ hr (CONJ i1 (CONJ i2 fth))))))
     facts);;

(* After the call in the case Z (no shift: sh false, bdata not NULL)       *)
let S2N_RFH_Z_SUBST_TAC =
  FIRST_ASSUM(fun zth -> if concl zth = S2N_RFH_Z_TM then
    let nb = EQF_INTRO(CONJUNCT1 zth) in
    let nsh = EQF_INTRO(ASSUME `~sh`) in
    MAP_EVERY (fun v ->
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = v
        then SUBST_ALL_TAC(REWRITE_RULE[nsh; COND_CLAUSES] th)
        else failwith "Z_SUBST1")) [`brc1:int32`; `bwc1:int32`] THEN
    MAP_EVERY (fun v ->
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && rand(concl th) = v
        then SUBST_ALL_TAC(SYM(REWRITE_RULE[nb; COND_CLAUSES] th))
        else failwith "Z_SUBST2")) [`bd:int64`; `bsize1:int32`]
  else failwith "Z_SUBST0");;

(* The facts of the block of buffer_in in the case Z *)
let S2N_RFH_SHAPEB_TAC =
  FIRST_ASSUM(fun zth -> if concl zth = S2N_RFH_Z_TM then
    FIRST_ASSUM(fun th -> if is_imp(concl th) &&
        lhand(concl th) = `~(bdata:int64 = word 0)` &&
        can (find_term ((=) `5 <= val(bsize:int32)`)) (rand(concl th))
      then STRIP_ASSUME_TAC (MP th (CONJUNCT1 zth)) else failwith "shapeb2")
    else failwith "shapeb1") THEN
  SUBGOAL_THEN `5 - val(hwc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `5 <= val(bsize:int32)` THEN ARITH_TAC; ALL_TAC];;

(* The two implications on the shape of buffer_in that the call needs when   *)
(* buffer_in may be empty or an owned block                                  *)
let S2N_RFH_SHAPE_IMPS_TAC =
  SUBGOAL_THEN
   `bdata:int64 = word 0
    ==> bsize:int32 = word 0 /\ ball:int32 = word 0 /\ ~bit 2 (bfl:byte) /\
        bit 1 bfl /\ 5 - val(hwc:int32) <= 16384` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if is_imp(concl th) &&
        lhand(concl th) = `bdata:int64 = word 0` &&
        can (find_term ((=) `val(hwc:int32) < 5`)) (rand(concl th))
      then STRIP_ASSUME_TAC(MP th (ASSUME `bdata:int64 = word 0`))
      else failwith "SHAPE_IMPS1") THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(bdata:int64 = word 0)
    ==> MEM (bdata,val(ball:int32)) (live (h:H)) /\
        val(bsize:int32) <= val ball /\ val bdata + val bsize < 2 EXP 64 /\
        5 - val(hwc:int32) <= val bsize` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if is_imp(concl th) &&
        lhand(concl th) = `~(bdata:int64 = word 0)` &&
        can (find_term ((=) `5 <= val(bsize:int32)`)) (rand(concl th))
      then STRIP_ASSUME_TAC(MP th (ASSUME `~(bdata:int64 = word 0)`))
      else failwith "SHAPE_IMPS2") THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `5 <= val(bsize:int32)` THEN ARITH_TAC;
    ALL_TAC];;

(* The allocation fails: buffer_in is empty, its fields are 0 *)
let S2N_RFH_ALLOC_SUBST_TAC =
  FIRST_X_ASSUM(fun th -> if concl th = S2N_RFH_NZ_TM then STRIP_ASSUME_TAC th
                          else failwith "ALLOC_SUBST0") THEN
  SUBGOAL_THEN `bsize:int32 = word 0 /\ ball:int32 = word 0` STRIP_ASSUME_TAC
  THENL
   [FIRST_ASSUM(fun th -> if is_imp(concl th) &&
        lhand(concl th) = `bdata:int64 = word 0` &&
        can (find_term ((=) `16384`)) (rand(concl th))
      then MP_TAC(MP th (ASSUME `bdata:int64 = word 0`)) else failwith "AS1")
        THEN
    CONV_TAC TAUT; ALL_TAC] THEN
  SUBGOAL_THEN `brc:int32 = word 0 /\ bwc:int32 = word 0 /\ bhwm:int32 = word
    0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0] THEN
    UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN
    UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
    UNDISCH_TAC `val(bhwm:int32) <= val(bsize:int32)` THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun v ->
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = v &&
                              rand(concl th) = `word 0:int32`
                  then SUBST_ALL_TAC th else failwith "AS2"))
   [`bsize:int32`; `ball:int32`; `brc:int32`; `bwc:int32`; `bhwm:int32`] THEN
  FIRST_X_ASSUM(fun th -> if concl th = `bdata:int64 = word 0`
                          then SUBST_ALL_TAC th else failwith "AS3") THEN
  FIRST_X_ASSUM(fun th -> if concl th = `pb:int64 = word 0`
                          then SUBST_ALL_TAC th else failwith "AS4");;

let S2N_RFH_NOV0 = prove
 (`!(a:int64) (x:int64) n. nonoverlapping (a,0) (x,n)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN
  DISJ1_TAC THEN REFL_TAC);;

let S2N_RFH_COPY0 =
  let th = SPECL [`conn:int64`; `word_add conn (word 1672):int64`;
                  `word 0:int32`; `word 0:int64`; `word 0:int32`;
                  `word 0:int32`; `0`] S2N_RFK_COPY in
  REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; ADD_CLAUSES; LE_0; LE_REFL; ALL;
               S2N_RFH_NOV0; LT_REFL] th;;

(* The copy of no bytes from the empty buffer_in (after a failed allocation) *)

let S2N_RFH_ACOPY_TAC k =
  SUBGOAL_THEN (S2N_RFK_AT `read (memory :> bytes(word 0:int64,0)) s = 0`
                  (k-1)) ASSUME_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(5 < val(hwc:int32))` ASSUME_TAC THENL
   [UNDISCH_TAC `val(hwc:int32) < 5` THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   (mk_eq(`ecopy:int32`,
          S2N_RFK_AT `read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s` (k-1))) THEN
  S2N_RFK_SIM S2N_RFH_COPY0
   [`hwc:int32`;
    `read (memory :> bytes32(word_add conn (word 1664))) s`;
    `read (memory :> bytes8(word_add conn (word 1668))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `ecopy:int32`] k THEN
  S2N_RFK_EK_RESOLVE_TAC k;;

(* The W2 argument of the copy after the failed allocation: 0 *)
let S2N_RFH_AW2_TAC k =
  SUBGOAL_THEN (S2N_RFK_AT `read W2 s = word 0:int32` (k-1)) ASSUME_TAC
  THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC S2N_RFK_ZX_CONV THEN
    MP_TAC(REWRITE_RULE[VAL_WORD_0] (ISPECL [`word 0:int32`;
      `word_sub (word 5) hwc:int32`] S2N_RFK_CSEL32_LT)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `val(hwc:int32) < 5` THEN ARITH_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_RFH_HCOPY_TAC (kk,kv,fwcv,bf,nwit,x) k =
  SUBGOAL_THEN (S2N_RFK_AT (mk_eq(`read W2 s:int32`,kk)) (k-1)) ASSUME_TAC
  THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC S2N_RFK_ZX_CONV THEN
    FIRST [MATCH_MP_TAC S2N_RFK_CSEL32_LE; MATCH_MP_TAC S2N_RFK_CSEL32_LT]
    THEN ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (S2N_RFK_AT bf (k-1)) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFK_BYTES_OF_LIST THEN EXISTS_TAC nwit THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   (vsubst [kv,`kv:num`; fwcv,`fwcv:num`]
     `val(brc:int32) + kv <= fwcv /\ ~(fwcv < val brc + kv) /\
      val(bdata:int64) + fwcv <= 2 EXP 64 /\
      ~(5 < val(hwc:int32) + kv) /\ val hwc + kv <= 5`)
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun (x,k) ->
    MP_TAC(SPECL [`bdata:int64`; `val(bsize:int32)`; `val(brc:int32)`;
                  kv; x; k] S2N_RFK_NONOVERLAPPING_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC ORELSE
        (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
        S2N_VAL_ARITH_TAC];
      STRIP_TAC])
   [`word_sub stackpointer (word sw):int64`,`sw + 4624`;
    `tlsb:int64`,`36`; `conn:int64`,`4280`] THEN
  SUBGOAL_THEN
   (vsubst [kk,`kk:int32`]
     `nonoverlapping (word_add (word_add conn (word 1624):int64)
                        (word(val(hwc:int32))),val(kk:int32))
                     (tlsb:int64,36)`)
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = vsubst [kk,`kk:int32`] `val(kk:int32)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    MP_TAC(SPECL [`conn:int64`; `4280`; `1624 + val(hwc:int32)`; kv;
                  `tlsb:int64`; `36`] S2N_RFK_NONOVERLAPPING_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [(ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
         FIRST_ASSUM ACCEPT_TAC) ORELSE FIRST_ASSUM ACCEPT_TAC;
        S2N_VAL_ARITH_TAC];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  ABBREV_TAC
   (mk_eq(`ecopy:int32`,
          S2N_RFK_AT `read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s` (k-1))) THEN
  S2N_RFK_SIM S2N_RFK_COPY
   [`conn:int64`; `word_add conn (word 1672):int64`; kk; `bdata:int64`;
    `brc:int32`; `read (memory :> bytes32(word_add conn (word 1700))) s`;
    x; `hwc:int32`;
    `read (memory :> bytes32(word_add conn (word 1664))) s`;
    `read (memory :> bytes8(word_add conn (word 1668))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `ecopy:int32`] k THEN
  S2N_RFK_EK_RESOLVE_TAC k;;

let S2N_RFH_COND_ON p th =
  match concl th with
    Comb(Comb(Comb(Const("COND",_),p'),_),_) -> p' = p
  | _ -> false;;

let S2N_RFH_EXPAND_COND_TAC p truth =
  FIRST_X_ASSUM(fun th ->
    if S2N_RFH_COND_ON p th
    then STRIP_ASSUME_TAC(REWRITE_RULE[truth] th)
    else failwith "EXPAND_COND");;

let S2N_RFH_P5_TM = `5 - val(hwc:int32) <= val(bwc:int32) - val(brc:int32)`;;

(* In the case of a receive (not Z, no failed allocation): the bytes of     *)
(* buffer_in are fewer than the missing bytes of the header                 *)

let S2N_RFH_N1_TAC =
  SUBGOAL_THEN `~(5 - val(hwc:int32) <= val(bwc:int32) - val(brc:int32))`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `bdata:int64 = word 0` THENL
     [FIRST_ASSUM(fun th -> if is_imp(concl th) &&
         lhand(concl th) = `bdata:int64 = word 0` &&
         can (find_term ((=) `16384`)) (rand(concl th))
       then STRIP_ASSUME_TAC(MP th (ASSUME `bdata:int64 = word 0`))
       else failwith "N1a") THEN
      UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN
      UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
      UNDISCH_TAC `val(bhwm:int32) <= val(bsize:int32)` THEN
      UNDISCH_TAC `val(hwc:int32) < 5` THEN
      ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
      FIRST_ASSUM(fun th -> if concl th = mk_neg S2N_RFH_Z_TM then
        MP_TAC th else failwith "N1b") THEN
      UNDISCH_TAC `~(bdata:int64 = word 0)` THEN CONV_TAC TAUT];
    ALL_TAC] THEN
  S2N_RFH_EXPAND_COND_TAC S2N_RFH_P5_TM (EQF_INTRO(ASSUME
    `~(5 - val(hwc:int32) <= val(bwc:int32) - val(brc:int32))`));;

(* The nonoverlapping facts of a block (a,n), for its containment in the    *)
(* regions: with EX (contained (a,n)) regions among the assumptions, those  *)
(* of the ALL (nonoverlapping (x,k)) regions that are assumptions           *)

let S2N_RFH_REGION_FACTS_TAC (a,n) =
  W(fun (asl,w) ->
    let eth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("EX",_),Comb(Const("contained",_),
              Comb(Comb(Const(",",_),a'),n'))),_) -> a' = a && n' = n
      | _ -> false) asl) in
    let regs = rand(concl eth) in
    let facts = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),
                                      Comb(Comb(Const(",",_),_),_))),r) ->
          r = regs
      | _ -> false) asl in
    MAP_EVERY (fun (_,fth) ->
      let xp = rand(rand(rator(concl fth))) in
      let th = ISPECL [mk_pair(a,n); xp; regs] EX_CONTAINED_NONOVERLAPPING in
      ASSUME_TAC(MP th (CONJ eth fth))) facts);;

(* Shape A: no data (bdata = 0) and the new block pb (the allocator's
   result) *)

let S2N_RFH_NA_A_TAC =
  FIRST_ASSUM(fun th -> if is_imp(concl th) &&
      lhand(concl th) = `bdata:int64 = word 0` &&
      can (find_term ((=) `16384`)) (rand(concl th))
    then STRIP_ASSUME_TAC(MP th (ASSUME `bdata:int64 = word 0`))
    else failwith "NA_A1") THEN
  SUBGOAL_THEN `~(pb:int64 = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = mk_neg S2N_RFH_NZ_TM then MP_TAC th
                          else failwith "NA_A2") THEN
    UNDISCH_TAC `bdata:int64 = word 0` THEN CONV_TAC TAUT; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> match concl th with
      Comb(Comb(Const("==>",_),a),_) when a = `~(pb:int64 = word 0)` ->
        STRIP_ASSUME_TAC(MP th (ASSUME `~(pb:int64 = word 0)`))
    | _ -> failwith "NA_A3") THEN
  S2N_RFH_EXPAND_COND_TAC `bdata:int64 = word 0`
    (EQT_INTRO(ASSUME `bdata:int64 = word 0`)) THEN
  S2N_RFH_REGION_FACTS_TAC (`pb:int64`,`16384`) THEN
  SUBGOAL_THEN `val(pb:int64) + 16384 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFK_NOWRAP THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC];;

(* Shape A, second part: the new block is bd; bsize1 is 16384; the fields   *)
(* of the old (empty) buffer_in are 0                                        *)

let S2N_RFH_NA_A2_TAC =
  (* bd and bsize1 *)
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `bd:int64`
      then ASSUME_TAC(REWRITE_RULE[ASSUME `bdata:int64 = word 0`; COND_CLAUSES]
        th)
      else failwith "A2a") THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `bsize1:int32`
      then ASSUME_TAC(REWRITE_RULE[ASSUME `bdata:int64 = word 0`; COND_CLAUSES]
        th)
      else failwith "A2b") THEN
  SUBGOAL_THEN `val(bsize1:int32) = 16384` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `word 16384:int32 = bsize1`
      then SUBST1_TAC(SYM th) else failwith "A2c") THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* brc = bwc = bhwm = 0 *)
  SUBGOAL_THEN `brc:int32 = word 0 /\ bwc:int32 = word 0 /\ bhwm:int32 = word
    0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0] THEN
    UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN
    UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
    UNDISCH_TAC `val(bhwm:int32) <= val(bsize:int32)` THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC; ALL_TAC] THEN
  (* the nonoverlapping facts of (bd, val bsize1) *)
  FIRST_ASSUM(fun th -> if concl th = `pb:int64 = bd`
                        then SUBST_ALL_TAC th else failwith "A2d") THEN
  W(fun (asl,w) ->
    let veq = snd(find (fun (_,th) -> concl th = `val(bsize1:int32) = 16384`)
      asl) in
    MAP_EVERY (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),
                  Comb(Comb(Const(",",_),a),n)),_)
          when a = `bd:int64` && n = `16384` ->
            ASSUME_TAC(SUBS[SYM veq] th)
      | _ -> ALL_TAC) asl) THEN
  SUBGOAL_THEN `~(bd:int64 = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `~(bd:int64 = word 0)` then ACCEPT_TAC
     th
                          else failwith "A2e"); ALL_TAC];;

(* Arithmetic with a list of facts (those that are assumptions are used)  *)
(* and the numeric assumptions whose variables occur in the goal            *)
let S2N_RFH_ARITH_FACTS_TAC facts =
  W(fun (asl,w) ->
    let cs = map (concl o snd) asl in
    MAP_EVERY (fun f -> if mem f cs then UNDISCH_TAC f else ALL_TAC) facts THEN
    S2N_RFK_ARITH_TAC);;

(* The cursors after the shift in the case of a receive: facts, without the *)
(* equations that define them (which would rewrite them away)               *)

let S2N_RFH_SHIFT_FACTS_TAC =
  (* while the header is incomplete, brc = hwc and the room is at least 5:  *)
  (* there is no compaction (and brc1 = brc = 0 in shape A)                  *)
  SUBGOAL_THEN
   `val(hwc:int32) < 5
    ==> val(brc1:int32) <= val(brc:int32) /\ val brc <= val brc1`
  ASSUME_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `sh:bool` THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        lhand(concl th) = `sh:bool`)) THEN
      ASM_REWRITE_TAC[] THEN
      S2N_RFH_ARITH_FACTS_TAC
       [`val(hwc:int32) <= val(brc:int32)`; `val(brc:int32) <= val(hwc:int32)`;
        `val(hwc:int32) < 5`;
        `5 <= val(bsize1:int32)`; `val(bsize1:int32) = 16384`];
      FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
        lhand(concl th) = `sh:bool`)) THEN
      ASM_REWRITE_TAC[COND_CLAUSES; COND_ID; LE_REFL]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th =
       `val(hwc:int32) < 5
        ==> val(brc1:int32) <= val(brc:int32) /\ val brc <= val brc1`
    then STRIP_ASSUME_TAC(MP th (ASSUME `val(hwc:int32) < 5`))
    else failwith "SHIFT_FACTS: brc1") THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = `sh:bool`)) THEN
  SUBGOAL_THEN
   `val(brc1:int32) <= val(bwc1:int32) /\
    val(bwc:int32) - val(brc:int32) = val bwc1 - val brc1 /\
    val bwc1 <= val(bsize1:int32)` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `sh:bool` THEN
    ASM_REWRITE_TAC[COND_CLAUSES; VAL_WORD_0; WORD_SUB_0; WORD_SUB_REFL] THEN
    UNDISCH_TAC `val(bwc:int32) <= val(bsize1:int32)` THEN
    UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ub:byte list) = val(bwc1:int32) - val(brc1:int32)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th =
        `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`
      then REWRITE_TAC[th] else failwith "SHIFT_FACTS1") THEN
    FIRST_ASSUM(fun th -> if concl th =
        `val(bwc:int32) - val(brc:int32) = val(bwc1:int32) - val(brc1:int32)`
      then REWRITE_TAC[th] else failwith "SHIFT_FACTS2");
    ALL_TAC] THEN
  MAP_EVERY (fun v ->
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = v))) [`brc1:int32`; `bwc1:int32`];;

(* Shape A, third part: the fields of the old buffer_in are 0 *)

let S2N_RFH_NA_A3_TAC =
  SUBGOAL_THEN `val(bwc:int32) <= val(bsize1:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
    UNDISCH_TAC `val(bhwm:int32) <= val(bsize:int32)` THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_RFH_SHIFT_FACTS_TAC;;

(* Shape A, last part: substitute the fields of the old (empty) buffer_in *)
let S2N_RFH_NA_A4_TAC =
  SUBGOAL_THEN `val(bhwm:int32) <= val(bsize1:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `val(bhwm:int32) <= val(bsize:int32)` THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun v ->
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = v &&
                              rand(concl th) = `word 0:int32`
                  then SUBST_ALL_TAC th else failwith "A4a"))
   [`bsize:int32`; `ball:int32`; `brc:int32`; `bwc:int32`; `bhwm:int32`] THEN
  FIRST_X_ASSUM(fun th -> if concl th = `bdata:int64 = word 0`
                          then SUBST_ALL_TAC th else failwith "A4b") THEN
  TRY(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `bd:int64 =
    bd`)));;

let S2N_RFH_NHCOPY_TAC (kk,kv,fwcv,bf,nwit,x) k =
  SUBGOAL_THEN (S2N_RFK_AT (mk_eq(`read W2 s:int32`,kk)) (k-1)) ASSUME_TAC
  THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC S2N_RFK_ZX_CONV THEN
    FIRST [MATCH_MP_TAC S2N_RFK_CSEL32_LE; MATCH_MP_TAC S2N_RFK_CSEL32_LT]
    THEN ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (S2N_RFK_AT bf (k-1)) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFK_BYTES_OF_LIST THEN EXISTS_TAC nwit THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   (vsubst [kv,`kv:num`; fwcv,`fwcv:num`]
     `val(brc1:int32) + kv <= fwcv /\ ~(fwcv < val brc1 + kv) /\
      val(bd:int64) + fwcv <= 2 EXP 64 /\
      ~(5 < val(hwc:int32) + kv) /\ val hwc + kv <= 5`)
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun (x,k) ->
    MP_TAC(SPECL [`bd:int64`; `val(bsize1:int32)`; `val(brc1:int32)`;
                  kv; x; k] S2N_RFK_NONOVERLAPPING_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC ORELSE
        (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
        S2N_VAL_ARITH_TAC];
      STRIP_TAC])
   [`word_sub stackpointer (word sw):int64`,`sw + 4624`;
    `tlsb:int64`,`36`; `conn:int64`,`4280`] THEN
  SUBGOAL_THEN
   (vsubst [kk,`kk:int32`]
     `nonoverlapping (word_add (word_add conn (word 1624):int64)
                        (word(val(hwc:int32))),val(kk:int32))
                     (tlsb:int64,36)`)
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = vsubst [kk,`kk:int32`] `val(kk:int32)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    MP_TAC(SPECL [`conn:int64`; `4280`; `1624 + val(hwc:int32)`; kv;
                  `tlsb:int64`; `36`] S2N_RFK_NONOVERLAPPING_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [(ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
         FIRST_ASSUM ACCEPT_TAC) ORELSE FIRST_ASSUM ACCEPT_TAC;
        S2N_VAL_ARITH_TAC];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  ABBREV_TAC
   (mk_eq(`ecopy:int32`,
          S2N_RFK_AT `read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s` (k-1))) THEN
  S2N_RFK_SIM S2N_RFK_COPY
   [`conn:int64`; `word_add conn (word 1672):int64`; kk; `bd:int64`;
    `brc1:int32`; `read (memory :> bytes32(word_add conn (word 1700))) s`;
    x; `hwc:int32`;
    `read (memory :> bytes32(word_add conn (word 1664))) s`;
    `read (memory :> bytes8(word_add conn (word 1668))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `ecopy:int32`] k THEN
  S2N_RFK_EK_RESOLVE_TAC k;;

let S2N_RFH_NPREHDR_TAC (m,x,nx,wcv) k =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  let at t = vsubst [s,`s:armstate`] t in
  let l = vsubst [x,`x:byte list`]
           `SUB_LIST(0,5 - val(hwc:int32)) (x:byte list)` in
  SUBGOAL_THEN (vsubst [l,`l:byte list`]
                 `LENGTH(l:byte list) = 5 - val(hwc:int32)`)
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST; LENGTH_APPEND; SUB_0] THEN
    TRY(REWRITE_TAC[LENGTH_SUB_LIST; SUB_0]) THEN
    REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN TRY REFL_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[MIN] THEN
    TRY COND_CASES_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   (at (vsubst [l,`l:byte list`]
     `read (memory :> bytelist(word_add conn (word(1624 + val(hwc:int32))),
                               5 - val hwc)) s = (l:byte list)`))
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add conn (word(1624 + val(hwc:int32))):int64`;
                   l; s] S2N_RFK_LIST_OF_BYTES) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN (at `read (memory :> bytelist(word_add conn (word 1624),5)) s =
                    CONS t (APPEND (tls_u16 v) (tls_u16 len))`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add conn (word 1624):int64`; `val(hwc:int32)`;
                   `5 - val(hwc:int32)`; `hb:byte list`; l; s]
                  S2N_RFK_BYTELIST_APPEND) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `val(hwc:int32) + 5 - val hwc = 5` SUBST1_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`hb:byte list`; `ub:byte list`; `inp(st:num):byte list`;
                   m; `val(hwc:int32)`; `5 - val(hwc:int32)`; `t:byte`;
                   `v:int16`; `len:int16`] S2N_RFK_HEADER_LEMMA) THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) =
    at `read (memory :> bytes32(word_add conn (word 1660))) s`)) THEN
  REWRITE_TAC[WORD_RULE `word_add x (word_sub y x):int32 = y`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `word_add brc1 (word_sub (word 5) hwc):int32 =
                word((val brc1 + 5) - val hwc) /\
                val(word((val(brc1:int32) + 5) - val(hwc:int32)):int32) =
                (val brc1 + 5) - val hwc`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RFK_VAL_WORD32 THEN
      MP_TAC(ISPEC `bsize1:int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32] THEN S2N_VAL_ARITH_TAC;
      DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
      ASM_REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN
      SUBGOAL_THEN
       `val(brc1:int32) + 5 - val(hwc:int32) = (val brc1 + 5) - val hwc`
      SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `bsize1:int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32] THEN S2N_VAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) =
    at `read (memory :> bytes32(word_add conn (word 1696))) s`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   (at (vsubst [wcv,`wcv:num`; nx,`nx:num`; x,`x:byte list`]
     `read (memory :> bytelist(word_add bd
         (word((val(brc1:int32) + 5) - val(hwc:int32))),
         wcv - ((val brc1 + 5) - val hwc))) s =
      SUB_LIST(5 - val hwc,nx - (5 - val hwc)) (x:byte list)`))
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add bd (word(val(brc1:int32))):int64`;
                   `5 - val(hwc:int32)`;
                   vsubst [nx,`nx:num`] `nx - (5 - val(hwc:int32))`;
                   x; s] S2N_RFK_BYTELIST_SPLIT) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       (vsubst [nx,`nx:num`]
         `(5 - val(hwc:int32)) + (nx - (5 - val hwc)) = nx`)
      SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    SUBGOAL_THEN
     `val(brc1:int32) + 5 - val(hwc:int32) = (val brc1 + 5) - val hwc`
    SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [wcv,`wcv:num`; nx,`nx:num`]
       `wcv - ((val(brc1:int32) + 5) - val(hwc:int32)) =
        nx - (5 - val hwc)`)
    SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC];;

let S2N_RFH_NRECV_FACTS_TAC =
  SUBGOAL_THEN `val(word(val(bwc1:int32) + m):int32) = val bwc1 + m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFK_VAL_WORD32 THEN
    MP_TAC(ISPEC `bsize1:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `val(bwc1:int32) + m <= val(bsize1:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(brc1:int32) <= val(bwc1:int32) + m /\
    val(word_sub (word(val(bwc1:int32) + m)) brc1:int32) =
    (val bwc1 + m) - val(brc1:int32)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `val(brc1:int32) <= val(bwc1:int32) + m` ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]];
    ALL_TAC];;

let S2N_RFH_NRECVBYTES_TAC k =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  let at t = vsubst [s,`s:armstate`] t in
  SUBGOAL_THEN
   (at `read (memory :> bytelist(word_add bd (word(val(brc1:int32))),
                                 (val(bwc1:int32) - val brc1) + m)) s =
        APPEND ub (SUB_LIST(0,m) (inp(st:num)))`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFK_BYTELIST_APPEND THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    SUBGOAL_THEN `val(brc1:int32) + val(bwc1:int32) - val brc1 = val bwc1`
    SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC];;

let S2N_RFH_NRECV_OK_HEAD_TAC =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let x = `APPEND (ub:byte list) (SUB_LIST(0,m) ((inp:num->byte list) st))`
  in
  S2N_RFH_NRECVBYTES_TAC 30 THEN ARM_STEPS_TAC ex (31--39) THEN
  S2N_RFH_NHCOPY_TAC
   (`word_sub (word 5) hwc:int32`, `5 - val(hwc:int32)`,
    `val(bwc1:int32) + m`,
    vsubst [x,`x:byte list`]
     `read (memory :> bytes(word_add bd (word(val(brc1:int32))),
                            5 - val(hwc:int32))) s =
      num_of_bytelist(SUB_LIST(0,5 - val hwc) x)`,
    `(val(bwc1:int32) - val(brc1:int32)) + m`,
    vsubst [x,`x:byte list`]
     `num_of_bytelist(SUB_LIST(0,5 - val(hwc:int32)) x)`) 40 THEN
  ARM_STEPS_TAC ex (41--43) THEN
  S2N_RFH_NPREHDR_TAC
   (`m:num`, x, `(val(bwc1:int32) - val(brc1:int32)) + m`,
    `val(bwc1:int32) + m`) 43 THEN
  S2N_RFK_HWM5_TAC;;

let S2N_RFH_NRECV_FAIL_HEAD_TAC =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let x = `APPEND (ub:byte list) (SUB_LIST(0,m) ((inp:num->byte list) st))`
  in
  S2N_RFH_NRECVBYTES_TAC 30 THEN ARM_STEPS_TAC ex (31--39) THEN
  S2N_RFH_NHCOPY_TAC
   (`word_sub (word(val(bwc1:int32) + m)) brc1:int32`,
    `(val(bwc1:int32) + m) - val(brc1:int32)`, `val(bwc1:int32) + m`,
    vsubst [x,`x:byte list`]
     `read (memory :> bytes(word_add bd (word(val(brc1:int32))),
                            (val(bwc1:int32) + m) - val brc1)) s =
      num_of_bytelist(SUB_LIST(0,(val bwc1 + m) - val brc1) x)`,
    `(val(bwc1:int32) - val(brc1:int32)) + m`,
    vsubst [x,`x:byte list`]
     `num_of_bytelist(SUB_LIST(0,(val(bwc1:int32) + m) - val(brc1:int32))
                       x)`) 40 THEN
  S2N_RFK_MAIN_RUN_TAC;;

let S2N_RFH_NFAIL_PRE_TAC =
  SUBGOAL_THEN
   `LENGTH(APPEND (ub:byte list) (SUB_LIST(0,m) ((inp:num->byte list) st))) =
    (val(bwc1:int32) + m) - val(brc1:int32)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN m n = m`] THEN
    S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
    let s = rand w in
    let at t = vsubst [s,`s:armstate`] t in
    SUBGOAL_THEN (at
     `read (memory :> bytelist(word_add conn (word 1624),
        val(hwc:int32) + (val(bwc1:int32) + m) - val(brc1:int32))) s =
      APPEND hb (APPEND ub (SUB_LIST(0,m) ((inp:num->byte list) st)))`)
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_RFK_BYTELIST_APPEND THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        lhand(concl th) = at
         `read (memory :> bytes(word_add conn
            (word(1624 + val(hwc:int32))),
            (val(bwc1:int32) + m) - val(brc1:int32))) s`)) THEN
      FIRST_ASSUM(fun th ->
        if concl th =
           `LENGTH(APPEND (ub:byte list) (SUB_LIST(0,m)
              ((inp:num->byte list) st))) =
            (val(bwc1:int32) + m) - val(brc1:int32)`
        then REWRITE_TAC[GSYM th] else failwith "") THEN
      REWRITE_TAC[SUB_LIST_LENGTH] THEN
      DISCH_THEN(MP_TAC o MATCH_MP S2N_RFK_LIST_OF_BYTES) THEN SIMP_TAC[];
      ALL_TAC]);;


let s2n_rfh_n_facts =
 [`val(brc1:int32) + 5 - val(hwc:int32) <= val(bwc1:int32) + m`;
  `val(brc1:int32) <= val(bwc1:int32)`; `val(hwc:int32) < 5`;
  `val(bwc1:int32) + m <= val(bsize1:int32)`; `val(bsize1:int32) = 16384`;
  `val(bhwm:int32) <= val(bsize1:int32)`; `m <= LENGTH(inp(st:num):byte list)`;
  `5 - val(hwc:int32) <= 16384`; `val(brc1:int32) <= val(brc:int32)`;
  `val(brc:int32) <= val(brc1:int32)`;
  `val(hwc:int32) <= val(brc:int32)`; `val(brc:int32) <= val(hwc:int32)`;
  (* shape A: brc is the word 0 *)
  `val(brc1:int32) <= val(word 0:int32)`; `val(word 0:int32) <= val brc1`;
  `val(hwc:int32) <= val(word 0:int32)`; `val(word 0:int32) <= val hwc`];;

let S2N_RFH_NARITH_TAC =
  REWRITE_TAC[VAL_WORD_0; MAX; LE_0] THEN
  TRY COND_CASES_TAC THEN S2N_RFH_ARITH_FACTS_TAC s2n_rfh_n_facts;;

(* The label after a receive that completes the header (both shapes) *)
let S2N_RFH_NOK_END_TAC =
  EXISTS_TAC `m:num` THEN EXISTS_TAC `0` THEN
  SUBGOAL_THEN `~(val(hwc:int32) + val(bwc1:int32) - val(brc1:int32) + m < 5)`
   (fun th -> REWRITE_TAC[th]) THENL
   [S2N_RFH_ARITH_FACTS_TAC s2n_rfh_n_facts; ALL_TAC] THEN
  REWRITE_TAC[LE_REFL] THEN REPEAT CONJ_TAC;;

(* The bytes of buffer_in after the header, in the form of the label       *)
let S2N_RFH_NLABEL_BYTES_TAC =
  MP_TAC(ISPECL [`hb:byte list`; `ub:byte list`; `inp(st:num):byte list`;
                 `val(hwc:int32)`; `m:num`] S2N_RFH_LABEL_BYTES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    S2N_RFH_ARITH_FACTS_TAC
     [`val(hwc:int32) < 5`;
      `val(brc1:int32) + 5 - val(hwc:int32) <= val(bwc1:int32) + m`;
      `val(brc1:int32) <= val(bwc1:int32)`];
    ALL_TAC] THEN
  FIRST_ASSUM(fun lth ->
    if concl lth = `LENGTH(ub:byte list) = val(bwc1:int32) - val(brc1:int32)`
    then DISCH_THEN(fun th -> ASSUME_TAC(REWRITE_RULE[lth] th))
    else failwith "NLABEL_BYTES") THEN
  ASM_REWRITE_TAC[];;

(* The leaf about the cursors of buffer_in after a failing receive: the     *)
(* witness val bwc1 + m of the common cursor equals val bwc + m, as brc1 =  *)
(* brc while the header is incomplete (no compaction), and then bwc1 = bwc  *)
(* from bwc - brc = bwc1 - brc1 (in shape A brc and bwc are the word 0)     *)
let S2N_RFH_BWC_LEAF_TAC =
  W(fun (asl,w) ->
    if is_eq w && lhand w = `val(bwc1:int32) + m` then
      let cs = map (concl o snd) asl in
      MAP_EVERY (fun f -> if mem f cs then UNDISCH_TAC f else ALL_TAC)
       [`val(brc1:int32) <= val(brc:int32)`;
        `val(brc:int32) <= val(brc1:int32)`;
        `val(brc:int32) <= val(bwc:int32)`;
        `val(brc1:int32) <= val(bwc1:int32)`;
        `val(bwc:int32) - val(brc:int32) = val(bwc1:int32) - val(brc1:int32)`;
        (* shape A: brc and bwc are the word 0 *)
        `val(brc1:int32) <= val(word 0:int32)`;
        `val(word 0:int32) <= val(brc1:int32)`;
        `val(word 0:int32) - val(word 0:int32) =
         val(bwc1:int32) - val(brc1:int32)`] THEN
      REWRITE_TAC[VAL_WORD_0] THEN S2N_RFK_ARITH_TAC THEN NO_TAC
    else NO_TAC);;

(* The leaves of the end of a failing receive (hwc + the bytes < 5)         *)
let S2N_RFH_NFAIL_LEAF_TAC =
  FIRST
   [ASM_REWRITE_TAC[] THEN NO_TAC;
    CONV_TAC WORD_RULE THEN NO_TAC;
    (* header_in write cursor *)
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    S2N_RFH_ARITH_FACTS_TAC
     [`~(val(brc1:int32) + 5 - val(hwc:int32) <= val(bwc1:int32) + m)`;
      `val(brc1:int32) <= val(bwc1:int32)`; `val(hwc:int32) < 5`] THEN
    NO_TAC;
    (* the bytes of header_in *)
    SUBGOAL_THEN `val(hwc:int32) + val(bwc1:int32) - val(brc1:int32) + m =
                  val hwc + (val bwc1 + m) - val brc1` SUBST1_TAC THENL
     [S2N_RFH_ARITH_FACTS_TAC
       [`val(brc1:int32) <= val(bwc1:int32)`]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    (* the cursors of buffer_in, w = bwc + m: no compaction took place *)
    (* (brc1 = brc while the header is incomplete, hence bwc1 = bwc)    *)
    S2N_RFH_BWC_LEAF_TAC;
    (* the fair clause *)
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_comb(lhand(concl th)) &&
      fst(dest_const(rator(lhand(concl th)))) = "word")) THEN
    CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* The existential outcomes of the failing receive: the high water mark of  *)
(* header_in (the larger of the old one and the bytes there are now) and    *)
(* that of buffer_in (the larger of the old one and the bytes received)     *)

let S2N_RFH_NFAIL_HH_TAC =
  EXISTS_TAC `MAX (val(hhwm:int32))
                  (val(hwc:int32) + val(bwc1:int32) - val(brc1:int32) + m)`
                    THEN
  SUBGOAL_THEN
   `word_add (hwc:int32) (word_sub (word(val(bwc1:int32) + m)) brc1) =
    word(val hwc + val bwc1 - val brc1 + m)`
  ASSUME_TAC THENL [S2N_RFH_NFAIL_LEAF_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(hwc:int32) + val(bwc1:int32) - val(brc1:int32) + m < 5`
  ASSUME_TAC THENL
   [S2N_RFH_ARITH_FACTS_TAC
     [`~(val(brc1:int32) + 5 - val(hwc:int32) <= val(bwc1:int32) + m)`;
      `val(brc1:int32) <= val(bwc1:int32)`; `val(hwc:int32) < 5`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    S2N_RFH_ARITH_FACTS_TAC [`val(hhwm:int32) <= 5`];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `val(word(val(hwc:int32) + val(bwc1:int32) - val(brc1:int32)
                           + m):int32) =
                  val hwc + val bwc1 - val brc1 + m` SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_RFK_VAL_WORD32 THEN
      UNDISCH_TAC `val(hwc:int32) + val(bwc1:int32) - val(brc1:int32) + m < 5`
      THEN ARITH_TAC;
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `n <= x ==> MAX x n = x`; WORD_VAL];
      ASM_SIMP_TAC[ARITH_RULE `~(n <= x) ==> MAX x n = n`]]];;

let S2N_RFH_NFAIL_HQ_TAC =
  W(fun (asl,w) ->
    let v,b = dest_exists w in
    let last = last(conjuncts b) in
    EXISTS_TAC (rand(lhand last))) THEN
  REPEAT CONJ_TAC THENL
   [S2N_RFH_NARITH_TAC; S2N_RFH_NARITH_TAC; REFL_TAC];;

let S2N_RFH_NFAIL_LEAF2_TAC =
  FIRST
   [S2N_RFH_NFAIL_LEAF_TAC;
    W(fun (asl,w) ->
      if is_exists w then
        (match fst(dest_var(fst(dest_exists w))) with
           "hh" -> S2N_RFH_NFAIL_HH_TAC
         | "hq" -> S2N_RFH_NFAIL_HQ_TAC
         | _ -> NO_TAC)
      else NO_TAC)];;

(* Shape B: an owned block (bdata <> 0) without enough bytes for the header *)

let S2N_RFH_NB_TAC =
  FIRST_ASSUM(fun th -> if is_imp(concl th) &&
      lhand(concl th) = `~(bdata:int64 = word 0)` &&
      can (find_term ((=) `5 - val(hwc:int32) <= val(bsize:int32)`))
        (rand(concl th))
    then STRIP_ASSUME_TAC(MP th (ASSUME `~(bdata:int64 = word 0)`))
    else failwith "NB1") THEN
  S2N_RFH_EXPAND_COND_TAC `bdata:int64 = word 0`
    (EQF_INTRO(ASSUME `~(bdata:int64 = word 0)`)) THEN
  (* bd = bdata, bsize1 = bsize *)
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `bd:int64`
      then ASSUME_TAC(REWRITE_RULE[ASSUME `~(bdata:int64 = word 0)`;
        COND_CLAUSES] th)
      else failwith "NB2") THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `bsize1:int32`
      then ASSUME_TAC(REWRITE_RULE[ASSUME `~(bdata:int64 = word 0)`;
        COND_CLAUSES] th)
      else failwith "NB3") THEN
  (* the block facts for (bd, val bsize1) from those for (bdata, val bsize) *)
  W(fun (asl,w) ->
    let heq = snd(find (fun (_,th) -> concl th = `bdata:int64 = bd`) asl)
    and seq = snd(find (fun (_,th) -> concl th = `bsize:int32 = bsize1`) asl)
      in
    MAP_EVERY (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),
                  Comb(Comb(Const(",",_),a),Comb(Const("val",_),n))),_)
          when a = `bdata:int64` && n = `bsize:int32` ->
            ASSUME_TAC(SUBS[heq; seq] th)
      | _ -> ALL_TAC) asl) THEN
  SUBGOAL_THEN `~(bd:int64 = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `bdata:int64 = bd` then
      SUBST1_TAC(SYM th) else failwith "NB4") THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(bd:int64) + val(bsize1:int32) <= 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `bdata:int64 = bd` then
      SUBST1_TAC(SYM th) else failwith "NB5") THEN
    FIRST_ASSUM(fun th -> if concl th = `bsize:int32 = bsize1` then
      SUBST1_TAC(SYM th) else failwith "NB6") THEN
    UNDISCH_TAC `val(bdata:int64) + val(bsize:int32) < 2 EXP 64` THEN
      ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(bwc:int32) <= val(bsize1:int32) /\
                val(bhwm:int32) <= val(bsize1:int32)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `bsize:int32 = bsize1` then
      SUBST1_TAC(SYM th) else failwith "NB7") THEN
    UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
    UNDISCH_TAC `val(bhwm:int32) <= val(bsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  (* the room of the block for the header: 5 <= bsize1 (from the hypothesis  *)
  (* on the owned block, which the derived 5 - hwc <= bsize does not give) *)
  SUBGOAL_THEN `5 <= val(bsize1:int32)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `bsize:int32 = bsize1` then
                  SUBST1_TAC(SYM th) else failwith "NB7c") THEN
    FIRST_ASSUM(fun th -> if is_imp(concl th) &&
        lhand(concl th) = `~(bdata:int64 = word 0)` &&
        can (find_term ((=) `5 <= val(bsize:int32)`)) (rand(concl th))
      then STRIP_ASSUME_TAC(MP th (ASSUME `~(bdata:int64 = word 0)`))
      else failwith "NB7d") THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  S2N_RFH_SHIFT_FACTS_TAC THEN
  FIRST_X_ASSUM(fun th -> if concl th = `bdata:int64 = bd`
                          then SUBST_ALL_TAC th else failwith "NB8") THEN
  FIRST_X_ASSUM(fun th -> if concl th = `bsize:int32 = bsize1`
                          then SUBST_ALL_TAC th else failwith "NB9");;

(* The leaf about the unbuffered receive: the bytes received are those that *)
(* the header lacked (the implication of the callee, with its antecedent    *)
(* ~bit 21 cfl, gives the cursors)                                           *)
let S2N_RFH_BIT21_LEAF_TAC =
  W(fun (asl,w) ->
    if is_imp w && can (find_term ((=) `bit 21 (cfl:int32)`)) (lhand w) then
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        can (find_term ((=) `bit 21 (cfl:int32)`)) (lhand(concl th)))) THEN
      ASM_REWRITE_TAC[] THEN
      S2N_RFH_ARITH_FACTS_TAC s2n_rfh_n_facts
    else NO_TAC);;

(* The label after a receive that completes the header: all the leaves *)
let S2N_RFH_NEX_TAC =
  W(fun (asl,w) ->
    let vs,bod = strip_exists w in
    let cs = conjuncts bod in
    let c3 = el 2 cs in
    let hf = rand(lhand c3) in
    EXISTS_TAC `(val(brc1:int32) + 5) - val(hwc:int32)` THEN
    EXISTS_TAC `val(bwc1:int32) + m` THEN EXISTS_TAC hf) THEN
  REPEAT CONJ_TAC THEN TRY(REFL_TAC) THEN TRY S2N_RFH_BIT21_LEAF_TAC THEN
  TRY S2N_RFH_NARITH_TAC THEN TRY S2N_RFH_NLABEL_BYTES_TAC;;

let S2N_RFH_NOK_LEAF_TAC =
  FIRST
   [ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[ARITH] THEN NO_TAC;
    S2N_RFH_STACKWORD_TAC THEN NO_TAC;
    S2N_RFH_NEX_TAC];;

(* The whole of the path of a receive that completes the header *)
let S2N_RFH_NOK_TAC =
  S2N_RFH_NRECV_FACTS_TAC THEN S2N_RFH_NRECV_OK_HEAD_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  S2N_RFH_FINAL_TAC THEN S2N_RFH_NOK_END_TAC THEN S2N_RFH_NOK_LEAF_TAC;;

(* The whole of the path of a receive that does not complete it *)
let S2N_RFH_NFAIL_END1_TAC =
  EXISTS_TAC `m:num` THEN EXISTS_TAC `val(bwc1:int32) + m` THEN
  SUBGOAL_THEN `val(hwc:int32) + val(bwc1:int32) - val(brc1:int32) + m < 5`
   (fun th -> REWRITE_TAC[th]) THENL
   [S2N_RFH_ARITH_FACTS_TAC
     [`~(val(brc1:int32) + 5 - val(hwc:int32) <= val(bwc1:int32) + m)`;
      `val(brc1:int32) <= val(bwc1:int32)`; `val(hwc:int32) < 5`];
    ALL_TAC] THEN
  REWRITE_TAC[LE_REFL] THEN REPEAT CONJ_TAC;;

let S2N_RFH_NFAIL_TAC =
  S2N_RFH_NRECV_FACTS_TAC THEN S2N_RFH_NRECV_FAIL_HEAD_TAC THEN
  S2N_RFH_NFAIL_PRE_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  S2N_RFH_FINAL_TAC THEN S2N_RFH_NFAIL_END1_TAC THEN
  FIRST [S2N_RFH_NFAIL_LEAF2_TAC; S2N_RFK_CODES_TAC];;

(* The end of the path hwc = 5: nothing was received (m = 0), the label has *)
(* the cursors of buffer_in as they are                                     *)

let S2N_RFH_HWC5_BYTES_TAC =
  W(fun (asl,w) ->
    let find_asm c = snd(find (fun (_,th) -> concl th = c) asl) in
    let hbeq = find_asm `hb:byte list = CONS t (APPEND (tls_u16 v) (tls_u16
      len))`
    and hblen = find_asm `LENGTH(hb:byte list) = 5`
    and ublen = find_asm `LENGTH(ub:byte list) = val(bwc:int32) -
      val(brc:int32)` in
    let cons5 = `CONS (t:byte) (APPEND (tls_u16 v) (tls_u16 len))` in
    let len5 = REWRITE_RULE[hbeq] hblen in
    let lem = ISPECL [cons5; `ub:byte list`; `0`; `LENGTH(ub:byte list)`]
                     S2N_RFK_SUB_LIST_APPEND_RIGHT in
    let lem' = REWRITE_RULE[len5; ADD_CLAUSES; SUB_LIST_LENGTH] lem in
    SUBGOAL_THEN `(5 + val(bwc:int32) - val(brc:int32)) - 5 = LENGTH(ub:byte
      list)`
      SUBST1_TAC THENL
     [REWRITE_TAC[ublen] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[lem'] THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_RFH_HWC5_LEAF_TAC =
  FIRST
   [REWRITE_TAC[SUB_0; SUB_LIST_LENGTH] THEN NO_TAC;
    REWRITE_TAC[ARITH] THEN NO_TAC;
    S2N_RFH_STACKWORD_TAC THEN NO_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ARITH_TAC;
    S2N_RFH_HWC5_BYTES_TAC;
    (* the existential of the cursors *)
    EXISTS_TAC `val(brc:int32)` THEN EXISTS_TAC `val(bwc:int32)` THEN
    EXISTS_TAC `val(bhwm:int32)` THEN
    REWRITE_TAC[WORD_VAL; LE_REFL] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC; S2N_RFH_HWC5_BYTES_TAC]];;

let S2N_RFH_HWC5_EX_TAC =
  EXISTS_TAC `0` THEN EXISTS_TAC `0` THEN
  SUBGOAL_THEN `~(5 + (val(bwc:int32) - val(brc:int32)) + 0 < 5)`
   (fun th -> REWRITE_TAC[th]) THENL
   [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LE_0; SUB_LIST_CLAUSES; APPEND_NIL; SUB_LIST_LENGTH;
              ADD_CLAUSES; WORD_ADD_0] THEN
  REPEAT CONJ_TAC THEN S2N_RFH_HWC5_LEAF_TAC;;

let S2N_RFH_HWC5_END_TAC =
  W(fun (asl,w) ->
    if is_conj w then
      CONJ_TAC THENL [S2N_RFH_HWC5_EX_TAC; ALL_TAC]
    else S2N_RFH_HWC5_EX_TAC);;

(* The paths with hwc = 5 (the header is complete in header_in): nothing is *)
(* received; buffer_in is an owned block (the shape A has hwc < 5)          *)

let S2N_RFH_HWC5_TAC =
  SUBGOAL_THEN `~(bdata:int64 = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if is_imp(concl th) &&
        lhand(concl th) = `bdata:int64 = word 0` &&
        can (find_term ((=) `val(hwc:int32) < 5`)) (rand(concl th))
      then STRIP_ASSUME_TAC(MP th (ASSUME `bdata:int64 = word 0`))
      else failwith "HWC5_0") THEN
    UNDISCH_TAC `val(hwc:int32) < 5` THEN
    UNDISCH_TAC `val(hwc:int32) = 5` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_imp(concl th) &&
      lhand(concl th) = `~(bdata:int64 = word 0)` &&
      can (find_term ((=) `5 <= val(bsize:int32)`)) (rand(concl th))
    then STRIP_ASSUME_TAC(MP th (ASSUME `~(bdata:int64 = word 0)`))
    else failwith "HWC5_1") THEN
  SUBGOAL_THEN `hwc:int32 = word 5` SUBST_ALL_TAC THENL
   [ONCE_REWRITE_TAC[GSYM WORD_VAL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RFK_VAL5]) THEN
  REWRITE_TAC[S2N_RFK_VAL5] THEN
  SUBGOAL_THEN `hhwm:int32 = word 5` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `5 <= val(hhwm:int32)` THEN
    UNDISCH_TAC `val(hhwm:int32) <= 5` THEN ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RFH_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_RFH_BLOCK_FACTS_TAC `s0:armstate` THEN
  SUBGOAL_THEN `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      `read (memory :> bytelist(word_add bdata (word(val(brc:int32))),
                                val(bwc:int32) - val brc)) s0`)) THEN
    REWRITE_TAC[S2N_RFK_LENGTH_BYTELIST]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(hb:byte list) = 5` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      `read (memory :> bytelist(word_add conn (word 1624),5)) s0`)) THEN
    REWRITE_TAC[S2N_RFK_LENGTH_BYTELIST]; ALL_TAC] THEN
  SUBGOAL_THEN `hb = CONS t (APPEND (tls_u16 v) (tls_u16 len))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `tls_u16 len`)) (concl th))) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      `read (memory :> bytelist(word_add conn (word 1624),5)) s0`)) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  S2N_RFH_DROP_TAC THEN
  S2N_RFK_MAIN_RUN_TAC THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
  S2N_RFK_MAIN_RUN_TAC THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_RFK_RUN_TAC (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC,
                   s2n_rfk_main_subs) [513704] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  S2N_RFH_FINAL_TAC THEN S2N_RFH_HWC5_END_TAC;;

(* The path Z: buffer_in is an owned block with the bytes of the header *)

let S2N_RFH_Z_LEAF_TAC =
  FIRST
   [REWRITE_TAC[SUB_0; SUB_LIST_LENGTH] THEN NO_TAC;
    REWRITE_TAC[ARITH] THEN NO_TAC;
    S2N_RFH_STACKWORD_TAC THEN NO_TAC;
    (* the existential of the cursors *)
    EXISTS_TAC `(val(brc:int32) + 5) - val(hwc:int32)` THEN
    EXISTS_TAC `val(bwc:int32)` THEN EXISTS_TAC `val(bhwm:int32)` THEN
    REWRITE_TAC[WORD_VAL; LE_REFL] THEN
    MP_TAC(ISPECL [`hb:byte list`; `ub:byte list`; `inp(st:num):byte list`;
                   `val(hwc:int32)`; `0`] S2N_RFH_LABEL_BYTES) THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL; ADD_CLAUSES] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `val(hwc:int32) < 5` THEN
      UNDISCH_TAC `5 - val(hwc:int32) <= val(bwc:int32) - val(brc:int32)` THEN
      ARITH_TAC;
      DISCH_THEN(fun th -> FIRST_ASSUM(fun lth ->
        if concl lth =
           `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`
        then SUBST1_TAC(REWRITE_RULE[lth] th) else failwith "len"))] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `5 - val(hwc:int32) <= val(bwc:int32) - val(brc:int32)` THEN
    UNDISCH_TAC `val(hwc:int32) < 5` THEN
    UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN
    UNDISCH_TAC `val(hwc:int32) <= val(brc:int32)` THEN
    UNDISCH_TAC `val(brc:int32) <= val(hwc:int32)` THEN
    ARITH_TAC];;

let S2N_RFH_Z_EX_TAC =
  EXISTS_TAC `0` THEN EXISTS_TAC `0` THEN
  SUBGOAL_THEN `~(val(hwc:int32) + val(bwc:int32) - val(brc:int32) + 0 < 5)`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `5 - val(hwc:int32) <= val(bwc:int32) - val(brc:int32)` THEN
    UNDISCH_TAC `val(hwc:int32) < 5` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LE_0; SUB_LIST_CLAUSES; APPEND_NIL; SUB_LIST_LENGTH;
              ADD_CLAUSES; WORD_ADD_0] THEN
  REPEAT CONJ_TAC THEN S2N_RFH_Z_LEAF_TAC;;

let S2N_RFH_Z_END_TAC =
  W(fun (asl,w) ->
    if is_conj w then
      CONJ_TAC THENL
       [S2N_RFH_Z_EX_TAC;
        SUBGOAL_THEN `~(word 0:int64 = word 4294967295)`
          (fun th -> REWRITE_TAC[th]) THEN CONV_TAC WORD_REDUCE_CONV]
    else S2N_RFH_Z_EX_TAC);;

let S2N_RFH_Z_TAC = (
  S2N_RFH_SHAPEB_TAC THEN S2N_RFH_RBI_TAC 30 THEN S2N_RFH_Z_SUBST_TAC THEN
  FIRST_ASSUM(fun zth -> if concl zth = S2N_RFH_Z_TM then STRIP_ASSUME_TAC zth
                         else failwith "Z_TAC") THEN
  ARM_STEPS_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC (31--39) THEN
  S2N_RFH_HCOPY_TAC
   (`word_sub (word 5) hwc:int32`, `5 - val(hwc:int32)`, `val(bwc:int32)`,
    `read (memory :> bytes(word_add bdata (word(val(brc:int32))),
                           5 - val(hwc:int32))) s =
     num_of_bytelist(SUB_LIST(0,5 - val hwc) ub)`,
    `val(bwc:int32) - val(brc:int32)`,
    `num_of_bytelist(SUB_LIST(0,5 - val(hwc:int32)) ub)`) 40 THEN
  ARM_STEPS_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC (41--43) THEN
  S2N_RFK_PREHDR_TAC
   (`0`, `ub:byte list`, `val(bwc:int32) - val(brc:int32)`,
    `val(bwc:int32)`) 43 THEN
  S2N_RFK_HWM5_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  S2N_RFH_FINAL_TAC THEN S2N_RFH_Z_END_TAC);;

(* The path of a failed allocation (bdata = 0, pb = 0) *)

let S2N_RFH_ALLOC_TAC = (
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),p),_),_) when p = S2N_RFH_NZ_TM ->
        STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME S2N_RFH_NZ_TM] th)
    | _ -> failwith "ALLOC_TAC") THEN
  S2N_RFH_SNAPSHOT_TAC `s30:armstate` THEN
  S2N_RFH_ALLOC_SUBST_TAC THEN
  ARM_STEPS_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC (31--39) THEN
  S2N_RFH_AW2_TAC 40 THEN S2N_RFH_ACOPY_TAC 40 THEN
  S2N_RFK_MAIN_RUN_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  S2N_RFH_FINAL_TAC);;

(* The paths of a receive after the call *)

let S2N_RFH_NRECV_OUTCOMES_TAC (pre:string) =
  S2N_RFH_SNAPSHOT_TAC `s30:armstate` THEN
  S2N_RFK_COND_TAC THENL
   [S2N_RFH_NOK_TAC;
    S2N_RFH_NFAIL_TAC;
    S2N_RFH_NFAIL_TAC];;

let S2N_RFH_NA_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),p),_),_) when p = S2N_RFH_NZ_TM ->
        STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME(mk_neg S2N_RFH_NZ_TM)] th)
    | _ -> failwith "NA_TAC") THEN
  S2N_RFH_N1_TAC THEN
  ASM_CASES_TAC `bdata:int64 = word 0` THENL
   [(S2N_RFH_NA_A_TAC THEN S2N_RFH_NA_A2_TAC THEN
                              S2N_RFH_NA_A3_TAC THEN S2N_RFH_NA_A4_TAC) THEN
    S2N_RFH_NRECV_OUTCOMES_TAC "A";
    S2N_RFH_NB_TAC THEN
    S2N_RFH_NRECV_OUTCOMES_TAC "B"];;

let S2N_RFH_N_TAC =
  S2N_RFH_SHAPE_IMPS_TAC THEN S2N_RFH_RBI_TAC 30 THEN
  ASM_CASES_TAC S2N_RFH_NZ_TM THENL [S2N_RFH_ALLOC_TAC; S2N_RFH_NA_TAC];;

(* The proof of the prefix *)

let S2N_RFH_PFX_PREP1_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4624):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sw + 4624 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFH_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  S2N_RFK_PEER_FACTS_TAC THEN S2N_RFH_PEER_ALL_TAC;;

let S2N_RFH_PFX_INTRO_TAC =
  REPEAT GEN_TAC THEN
  SPEC_TAC(`stackpointer:int64`,`stackpointer:int64`) THEN
  WORD_FORALL_OFFSET_TAC 4624 THEN X_GEN_TAC `stackpointer:int64` THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest);;

(* in_status = 1 *)
let S2N_RFH_ISV1_TAC =
  S2N_RFH_PFX_PREP1_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X29` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X19` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X20` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X21` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X22` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X23` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RFH_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_RFK_MAIN_RUN_TAC THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
  S2N_RFK_MAIN_RUN_TAC THEN S2N_RFH_FINAL_TAC;;

let S2N_RFH_NZ1632_TAC =
  SUBGOAL_THEN `~(word_add conn (word 1632):int64 = word 0) /\
                ~(val(conn:int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RFH_NZ_ADD THEN
      UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      REWRITE_TAC[VAL_EQ_0] THEN
      UNDISCH_TAC `~(conn:int64 = word 0)` THEN REWRITE_TAC[]];
    ALL_TAC];;

let S2N_RFH_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RFH_SNAPSHOT_TAC `s0:armstate` THEN
  ALLOC_RESULT_TAC `alloc (h:H) 16384 = (pb:int64,h1:H)` THEN
  S2N_RFH_BLOCK_FACTS_TAC `s0:armstate`;;

let S2N_RFH_LENS_TAC =
  SUBGOAL_THEN `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
       `read (memory :> bytelist(word_add bdata (word(val(brc:int32))),
                                 val(bwc:int32) - val brc)) s0`)) THEN
    REWRITE_TAC[S2N_RFK_LENGTH_BYTELIST]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(hb:byte list) = val(hwc:int32)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
       `read (memory :> bytelist(word_add conn (word 1624),
                                 val(hwc:int32))) s0`)) THEN
    REWRITE_TAC[S2N_RFK_LENGTH_BYTELIST]; ALL_TAC];;

let S2N_RFH_RUNS_TAC =
  S2N_RFK_MAIN_RUN_TAC THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
  S2N_RFK_MAIN_RUN_TAC THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_RFK_MAIN_RUN_TAC THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0];;

let S2N_RFH_NOTISV1_TAC =
  S2N_RFH_PFX_PREP1_TAC THEN S2N_RFH_NZ1632_TAC THEN
  ASM_CASES_TAC `val(hwc:int32) = 5` THENL
   [S2N_RFH_HWC5_TAC;
    S2N_RFH_HWCLT5_FACTS_TAC THEN S2N_RFH_INIT_TAC THEN S2N_RFH_LENS_TAC THEN
    S2N_RFH_DROP_TAC THEN S2N_RFH_RUNS_TAC THEN
    S2N_RFH_FLIP_TAC `bd:int64` THEN S2N_RFH_FLIP_TAC `bsize1:int32` THEN
    ARM_STEPS_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC (24--29) THEN
    REWRITE_TAC[GSYM SEQ_ASSOC; GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
      THEN
    ASM_CASES_TAC S2N_RFH_Z_TM THENL [S2N_RFH_Z_TAC; S2N_RFH_N_TAC]];;

let S2N_RFH_PFX_TAC =
  S2N_RFH_PFX_INTRO_TAC THEN
  ASM_CASES_TAC `isv:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [S2N_RFH_ISV1_TAC; S2N_RFH_NOTISV1_TAC];;
(* ------------------------------------------------------------------------- *)
(* The statement that the proof proves: the statement of the prefix with the *)
(* full label (the state at the point and the words saved on the stack) and  *)
(* the frame of the fields that the paths write.                             *)
(* ------------------------------------------------------------------------- *)

(* the label of the proof: the state that the header lemma needs *)
let rfp_full_label (s1:term) (m:term) : term =
  mk_conj(rfp_min_label s1 m,
   rfh_at s1
   `read SP s = word_sub stackpointer (word 96) /\
    read X19 s = conn /\ read X20 s = ssl2 /\ read X21 s = rt /\
    read X23 s = x23_0 /\
    read (memory :> bytes64(word_sub stackpointer (word 96))) s = x29_0 /\
    read (memory :> bytes64(word_add (word_sub stackpointer (word 96))
                              (word 8))) s = returnaddress /\
    read (memory :> bytes64(word_add (word_sub stackpointer (word 96))
                              (word 16))) s = x19_0 /\
    read (memory :> bytes64(word_add (word_sub stackpointer (word 96))
                              (word 24))) s = x20_0 /\
    read (memory :> bytes64(word_add (word_sub stackpointer (word 96))
                              (word 32))) s = x21_0 /\
    read (memory :> bytes64(word_add (word_sub stackpointer (word 96))
                              (word 40))) s = x22_0`);;

(* the frame of the proof: the fields of the connection that the paths write *)
let rfp_full_frame (f:term) : term =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
  (if isv:int32 = word 1
   then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),96);
                   memory :> bytes(rt,1); memory :> bytes(ssl2,4)]
   else (MAYCHANGE [X19; X20; X21; X22; X23; X29; X30; SP] ,,
        MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4624),4624);
                   memory :> bytes(tlsb,libs2n_tls_size);
                   memory :> bytes(word_add conn
                     (word s2n_connection__header_in_data),5);
                   memory :> bytes(word_add conn
                     (word s2n_connection__header_in__read_cursor),4);
                   memory :> bytes(word_add conn
                     (word s2n_connection__header_in__write_cursor),8);
                   memory :> bytes(word_add conn
                     (word s2n_connection__buffer_in),40);
                   memory :> bytes(word_add conn
                     (word s2n_connection__wire_bytes_in),8);
                   memory :> bytes(word_add conn
                     (word s2n_connection__read_closed),4);
                   memory :> bytes(io,iol); memory :> bytes(eloc,4);
                   memory :> bytes(ssl2,4)])) ,,
  MAYCHANGE (MAP (\r. memory :> bytes r) regions)`;;

(* The statements of the proof have a window variable sw for the stack      *)
(* region (sw + 4624 bytes), with skh + cbw <= sw + 256: the statements of   *)
(* the files are the case sw = skh + cbw - 256 (the region skh + 4368 + cbw) *)

let s2n_rfh_internal (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let old_r = `(word_sub (stackpointer:int64) (word(skh + 4368 + cbw)),
                skh + 4368 + cbw)` in
  let new_r = `(word_sub (stackpointer:int64) (word(sw + 4624)),sw + 4624)` in
  let f = rfc_map (fun t -> t = old_r) (fun _ -> new_r) in
  list_mk_forall(vs @ [`sw:num`],
    mk_imp(list_mk_conj(conjuncts(f hyp) @ [`skh + cbw = sw + 256`]),
           f ens));;

let S2N_RFH_PFX_STMT0 = rfp_build rfp_full_label rfp_full_frame;;
let S2N_RFH_PFX_STMT = s2n_rfh_internal S2N_RFH_PFX_STMT0;;
let () = if frees S2N_RFH_PFX_STMT <> [] then failwith "PFX frees";;

let S2N_RFH_PFX = prove(S2N_RFH_PFX_STMT, S2N_RFH_PFX_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theorem of the statement of the prefix: the weakening of the theorem  *)
(* of the proof.                                                             *)
(* ------------------------------------------------------------------------- *)

(* The theorem of the statement of the prefix of
   s2n_read_full_record_prefix_ *)
(* spec.ml from that of the proof (whose label and frame have more)          *)

let S2N_RFH_ENS_WEAK2 = prove
 (`!(step:A->A->bool) P (Q:A->bool) (Q':A->bool) C C'.
     (!s. Q s ==> Q' s) /\ C subsumed C'
     ==> ensures step P Q C ==> ensures step P Q' C'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC `C:A->A->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC `Q:A->bool` THEN
  ASM_REWRITE_TAC[]);;

(* The weakening of the postcondition of the proof of the prefix to that of *)
(* the statement of the prefix: the two differ only in the label (the one   *)
(* of the statement is a conjunct of the one of the proof), so that the     *)
(* implication follows by the monotonicity of the connectives, by           *)
(* recursion on the shape of the two terms.                                 *)

let S2N_RFH_MONO_COND = prove
 (`!c a1 a2 b1 b2. (a1 ==> b1) /\ (a2 ==> b2)
     ==> ((if c then a1 else a2) ==> (if c then b1 else b2))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC TAUT);;

let S2N_RFH_MONO_AND = prove
 (`!a1 a2 b1 b2. (a1 ==> b1) /\ (a2 ==> b2) ==> (a1 /\ a2 ==> b1 /\ b2)`,
  CONV_TAC TAUT);;

let S2N_RFH_MONO_EX = prove
 (`!(P:A->bool) Q. (!x. P x ==> Q x) ==> ((?x. P x) ==> (?x. Q x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(X_CHOOSE_TAC `x:A`) THEN
  EXISTS_TAC `x:A` THEN ASM_MESON_TAC[]);;

let rec s2n_rfh_mono (a:term) (b:term) : thm =
  if a = b then SPEC a (TAUT `!p. p ==> p`)
  else if is_conj a && fst(dest_conj a) = b then
    DISCH a (CONJUNCT1 (ASSUME a))
  else if is_conj a && is_conj b then
    let a1,a2 = dest_conj a and b1,b2 = dest_conj b in
    MP (SPECL [a1;a2;b1;b2] S2N_RFH_MONO_AND)
       (CONJ (s2n_rfh_mono a1 b1) (s2n_rfh_mono a2 b2))
  else if is_cond a && is_cond b then
    let c,(a1,a2) = dest_cond a and c',(b1,b2) = dest_cond b in
    if c <> c' then failwith "s2n_rfh_mono: conditions" else
    MP (SPECL [c;a1;a2;b1;b2] S2N_RFH_MONO_COND)
       (CONJ (s2n_rfh_mono a1 b1) (s2n_rfh_mono a2 b2))
  else if is_exists a && is_exists b then
    let x,a1 = dest_exists a and y,b1 = dest_exists b in
    let b1' = vsubst [x,y] b1 in
    let th = s2n_rfh_mono a1 b1' in
    let pa = mk_abs(x,a1) and qb = mk_abs(x,b1') in
    let imp = ISPECL [pa; qb] S2N_RFH_MONO_EX in
    let imp' = CONV_RULE(DEPTH_CONV BETA_CONV) imp in
    MP imp' (GEN x th)
  else failwith "s2n_rfh_mono: shapes";;

(* |- !s. Q s ==> Q' s for two postconditions given as lambda terms *)

let s2n_rfh_post_impl (q:term) (q':term) : thm =
  let s,qb = dest_abs q and s',qb' = dest_abs q' in
  GEN s (s2n_rfh_mono qb (vsubst [s,s'] qb'));;

(* The theorem of the statement of the prefix from that of the proof (which  *)
(* has the window variable sw): the weakening of the label and of the frame, *)
(* then the case sw = skh + cbw - 256                                        *)

let S2N_RFH_T2P_INT_STMT =
  s2n_rfh_internal
    S2N_READ_FULL_RECORD_PREFIX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_RFH_T2P_POST_IMPL =
  let q_of stmt =
    let _,bod = strip_forall stmt in
    let _,ens = dest_imp bod in
    el 2 (snd(strip_comb ens)) in
  s2n_rfh_post_impl (q_of S2N_RFH_PFX_STMT) (q_of S2N_RFH_T2P_INT_STMT);;

let S2N_RFH_T2P_FRAME_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ASM_CASES_TAC `isv:int32 = word 1` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  W(fun (asl,w) ->
    S2N_RFH_SUBSUMED_TAC (S2N_RFH_FRAME_IDEMPOT_RULE (rand w)));;

let S2N_RFH_T2P_INT_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun hth -> MP_TAC(MP (SPEC_ALL S2N_RFH_PFX) hth)) THEN
  MATCH_MP_TAC S2N_RFH_ENS_WEAK2 THEN CONJ_TAC THENL
   [CONV_TAC(DEPTH_CONV BETA_CONV) THEN ACCEPT_TAC S2N_RFH_T2P_POST_IMPL;
    S2N_RFH_T2P_FRAME_TAC];;

let S2N_RFH_T2P_INT = prove(S2N_RFH_T2P_INT_STMT,S2N_RFH_T2P_INT_TAC);;

let S2N_RFH_T2P_FINAL_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hth ->
    let c256 = find (fun th -> concl th = `256 <= cbw`) (CONJUNCTS hth) in
    let lem = MP (ARITH_RULE `256 <= cbw
                  ==> (skh + cbw - 256) + 4624 = skh + 4368 + cbw`) c256
    and lem2 = MP (ARITH_RULE `256 <= cbw
                   ==> skh + cbw = (skh + cbw - 256) + 256`) c256 in
    let vs,_ = strip_forall(concl S2N_RFH_T2P_INT) in
    let inst = SPECL (map (fun v ->
      if v = `sw:num` then `skh + cbw - 256` else v) vs) S2N_RFH_T2P_INT in
    ACCEPT_TAC(MP (REWRITE_RULE[lem] inst)
                  (end_itlist CONJ (CONJUNCTS hth @ [lem2]))));;

let S2N_READ_FULL_RECORD_PREFIX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_READ_FULL_RECORD_PREFIX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_RFH_T2P_FINAL_TAC);;
