(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Part 6 of 10 of the tactics and the lemmas for the proofs of the paths of *)
(* the loop of s2n_handshake_message_process (see s2n_mp_lib_01.ml).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_05.ml";;

(* ------------------------------------------------------------------------- *)
(* The tail of a pass that has consumed the record: the call of              *)
(* s2n_record_wipe and the return, from the invariant inside the function    *)
(* with nothing left in `in` (s2n_drv_inv_mid for the bytes hb left in       *)
(* handshake.io and d = []). The exits of the function that leave the record *)
(* consumed (the empty `in` of the entry, the end of the processing of a *)
(* message, the incomplete message) come back to it: at the offset 708 (the *)
(* epilogue shared by the entry and the end of the loop, where the registers *)
(* x21, x22, x25 and x26 have their values of the entry) and at the offset *)
(* 204 (the epilogue of the paths that copy: they restore those registers *)
(* from the stack after the call). *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_tail_stmt_text = "
 !pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg g (hb:byte list) x29_0 x19_0 x20_0 x21_0
     x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0.
     s2n_srv_env_hyp pc imp sk 130720 cbw stackpointer tlsb ea el ev ka kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\\
     cbw <= 120000 /\\ s2n_drv_t12 hs12 sm12 /\\
     tls_inv_abs P cfg g /\\ tls_head_ok P cfg g /\\
     tls_g_S g = tls_g_wire P g /\\ tls_hs_incomplete hb /\\
     s2n_mp_room hb [] /\\
     (~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2) \\/ hb = [])
     ==> ensures arm
          (\\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\\
               read PC s = word(pc + s2n_handshake_message_process + @OFF@) /\\
               read SP s = word_sub stackpointer (word 96) /\\
               read X29 s = word_sub stackpointer (word 96) /\\
               read X19 s = conn /\\ @REGS@
               @W23@
               read X27 s = x27_0 /\\ read X28 s = x28_0 /\\
               read (memory :> bytes64 (word_sub stackpointer (word 96))) s =
                 x29_0 /\\
               read (memory :> bytes64 (word_sub stackpointer (word 88))) s =
                 returnaddress /\\
               read (memory :> bytes64 (word_sub stackpointer (word 80))) s =
                 x19_0 /\\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s =
                 x20_0 /\\
               @SLOTS@
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s =
                 x23_0 /\\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s =
                 x24_0 /\\
               read (memory :> bytes(ea,el)) s = ev /\\
               heap_repr h s /\\
               s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                 cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h g hb [] s /\\
               s2n_srv_pos_ok conn s)
          (\\s. read PC s = returnaddress /\\ read SP s = stackpointer /\\
               read X29 s = x29_0 /\\ read X30 s = returnaddress /\\
               read X19 s = x19_0 /\\ read X20 s = x20_0 /\\
               read X21 s = x21_0 /\\ read X22 s = x22_0 /\\
               read X23 s = x23_0 /\\ read X24 s = x24_0 /\\
               read X25 s = x25_0 /\\ read X26 s = x26_0 /\\
               read X27 s = x27_0 /\\ read X28 s = x28_0 /\\
               read X0 s = word 0 /\\ heap_repr h s /\\
               s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g
                 s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130720)),sk + 130720);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\\r. memory :> bytes r) regions))";;

(* the epilogue at 708: x21, x22, x25, x26 are those of the entry; the one *)
(* at 204: they are loaded from the stack after the call *)

let s2n_mp_replace (s:string) (pat:string) (rep:string) =
  let n = String.length pat in
  let b = Buffer.create (String.length s) in
  let i = ref 0 in
  while !i < String.length s do
    if !i + n <= String.length s && String.sub s !i n = pat
    then (Buffer.add_string b rep; i := !i + n)
    else (Buffer.add_char b s.[!i]; incr i)
  done;
  Buffer.contents b;;

let s2n_mp_tail_stmt off =
  let regs708 = "read X21 s = x21_0 /\\ read X22 s = x22_0 /\\
               read X25 s = x25_0 /\\ read X26 s = x26_0 /\\" in
  let slots204 = "read (memory :> bytes64 (word_sub stackpointer (word 64))) \
    s =
                 x21_0 /\\
               read (memory :> bytes64 (word_sub stackpointer (word 56))) s =
                 x22_0 /\\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s =
                 x25_0 /\\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s =
                 x26_0 /\\" in
  let w23 = "read W2 s = read (memory :> bytes32 (word_add conn
                 (word 1740))) s /\\
               read W3 s = read (memory :> bytes32 (word_add conn
                 (word 1736))) s /\\" in
  let x0 = "read X0 s = word 0 /\\" in
  let text = s2n_mp_tail_stmt_text in
  let text = s2n_mp_replace text "@OFF@" (string_of_int off) in
  let text = s2n_mp_replace text "@REGS@" (if off = 708 then regs708 else "")
    in
  let text = s2n_mp_replace text "@SLOTS@" (if off = 708 then "" else slots204)
    in
  let text = s2n_mp_replace text "@W23@" (if off = 680 then x0 else w23) in
  parse_term text;;

let S2N_MP_TAIL708_STMT = s2n_mp_tail_stmt 708;;
let S2N_MP_TAIL204_STMT = s2n_mp_tail_stmt 204;;
let S2N_MP_TAIL680_STMT = s2n_mp_tail_stmt 680;;

(* Deduce a MAYCHANGE goal between two states from the accumulated frame     *)
(* (MONOTONE_MAYCHANGE_TAC picks the first frame assumption, whatever its *)
(* states are) *)

let S2N_MP_MONO_PTH = prove
 (`R s s' ==> R subsumed R' ==> R' s s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let S2N_MP_MONO_TAC =
  W(fun (asl,w) ->
    let s' = rand w and s = rand(rator w) in
    FIRST_ASSUM(fun th ->
      if maychange_term(concl th) && rand(concl th) = s' &&
         rand(rator(concl th)) = s
      then (MATCH_MP_TAC(MATCH_MP S2N_MP_MONO_PTH th) THEN
            REWRITE_TAC[ETA_AX] THEN SUBSUMED_MAYCHANGE_TAC)
      else NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* After s2n_finish_read: the record is consumed, so the cursors of `in` are *)
(* equal (the test of the loop at the offset 692).                           *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_INREC_EQ = prove
 (`!(conn:int64) ri (s:armstate).
     s2n_drv_in_rec conn ri [] s
     ==> read (memory :> bytes32 (word_add conn (word 1736))) s =
         read (memory :> bytes32 (word_add conn (word 1740))) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_in_rec; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val(read (memory :> bytes32 (word_add conn (word 1740))) s) -
    val(read (memory :> bytes32 (word_add conn (word 1736))) s) = 0`
   ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if (match concl th with
            Comb(Comb(Const("=",_),_),Const("NIL",_)) -> true
          | _ -> false) then
        MP_TAC(AP_TERM `LENGTH:byte list->num` th) else NO_TAC) THEN
    REWRITE_TAC[S2N_HSL_LENGTH_BYTELIST; LENGTH];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The lemmas and tactics that close the tails of a pass that consumes the *)
(* record (S2N_MP_TAIL708): the in-blob is inside a live block, prefixes of *)
(* regions that are apart are apart. *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_at (se:term) (tm:term) = vsubst [se,`s9:armstate`] tm;;

let S2N_MP_PREFIX_APART2 = prove
 (`!(a:int64) m n (b:int64) p q.
     m <= n /\ n <= 2 EXP 64 /\ p <= q /\ q <= 2 EXP 64 /\
     nonoverlapping (a,n) (b,q)
     ==> nonoverlapping (a,m) (b,p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_MP_PREFIX_APART THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
  MATCH_MP_TAC S2N_MP_PREFIX_APART THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN ASM_REWRITE_TAC[]);;

let S2N_MP_INBLOB_LIVE = prove
 (`!(conn:int64) (idata:int64) (isize:int32) (ihwm:int32) (bdata:int64)
    (bsz:int32) (live:(int64#num)list).
    (idata = word 0 ==> ihwm = word 0) /\ val ihwm <= val isize /\
    (idata = word 0 \/ idata = word_add bdata (word 5) /\
                       val isize + 5 <= val bsz) /\
    (bdata = word 0 ==> bsz = word 0) /\
    (bdata = word 0 \/ MEM (bdata,val bsz) live) /\
    MEM (conn,4280) live
    ==> EX (contained (idata,val ihwm)) live`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[GSYM EX_MEM] THEN
  ASM_CASES_TAC `idata:int64 = word 0` THENL
   [SUBGOAL_THEN `ihwm:int32 = word 0` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `(conn:int64,4280)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONTAINED; VAL_WORD_0; LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `idata = word_add (bdata:int64) (word 5) /\
                val(isize:int32) + 5 <= val(bsz:int32)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(bdata:int64 = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `val(bsz:int32) = 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[VAL_WORD_0]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (bdata:int64,val(bsz:int32)) live` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(bdata:int64,val(bsz:int32))` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `word_sub (word_add (bdata:int64) (word 5)) bdata = word 5`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_ARITH_TAC);;

(* the frame fact for the regions w (an explicit list) from the entry state *)
(* of the accumulated frame to the state s' (a term) *)

let S2N_MP_FRAME_FACT_TO_TAC w s' =
  let fr1,fr2,eqth = s2n_mp_frames w in
  let idem = S2N_HSL_FRAME_IDEMPOT_RULE fr2 in
  W(fun (asl,g) ->
    let tr = snd(find (fun (_,th) ->
      maychange_term (concl th) && rand (concl th) = s' &&
      not (has_const_named "MAP" (concl th))) asl) in
    let s = rand(rator(concl tr)) in
    SUBGOAL_THEN (mk_comb(mk_comb(fr1,s),s')) ASSUME_TAC THENL
     [GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV) [GSYM eqth] THEN
      MATCH_MP_TAC MONOTONE_FRAME THEN
      EXISTS_TAC (rator(rator(concl tr))) THEN
      CONJ_TAC THENL [ACCEPT_TAC tr; ALLOC_SUBSUMED_TAC idem];
      ALL_TAC]);;

(* the blob of `in` up to its high water mark is inside a live block (the    *)
(* blob of buffer_in, or the connection when it is empty)                    *)

let S2N_MP_INBLOB_LIVE_TAC =
  W(fun (asl,g) ->
    let th = ISPECL [`conn:int64`; `idata:int64`; `isize:int32`;
                     `ihwm:int32`; `bdata:int64`; `bsz:int32`; rand g]
                    S2N_MP_INBLOB_LIVE in
    MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_MP_INBLOB_WIN_TAC = DISJ2_TAC THEN S2N_MP_INBLOB_LIVE_TAC;;

(* S2N_MP_HEAP_KEEP_TAC with the regions of the frame treated by wintac      *)

let S2N_MP_HEAP_KEEP_W wintac =
  W(fun (asl,g) ->
    let hrv,args = strip_comb g in
    let h = hd args and s' = hd(tl args) in
    let find_asm p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let am = find_asm (fun c ->
      try fst(dest_const(fst(strip_comb c))) = "allocator_model"
      with Failure _ -> false) in
    let rec last_leaf tm =
      match tm with
        Comb(Comb(Const(",,",_),_),b) -> last_leaf b
      | _ -> tm in
    let map_w c =
      try (match last_leaf (rator(rator c)) with
             Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),w)) -> Some
               w
           | _ -> None)
      with Failure _ -> None in
    let cands = mapfilter (fun (_,th) ->
      match strip_comb (concl th) with
        v,[h';st] when v = hrv && h' = h && not (st = s') ->
          let frame = find_asm (fun c ->
            maychange_term c && rand c = s' && rand(rator c) = st &&
            map_w c <> None) in
          (th,st,frame)
      | _ -> fail()) asl in
    let hr0,s,frame = match cands with
        c::_ -> c | [] -> failwith "S2N_MP_HEAP_KEEP_W: no frame" in
    let w = match map_w (concl frame) with Some w -> w | None -> failwith "w"
      in
    let regions,align,hr,live,alloc,free =
      match snd(strip_comb(concl am)) with
        [a;b;c;d;e;f] -> a,b,c,d,e,f | _ -> failwith "allocator_model" in
    let th0 = ISPECL [regions;align;hr;live;alloc;free;h;s;s';w]
                     S2N_HSL_HEAP_KEEP in
    MATCH_MP_TAC th0 THEN REPEAT CONJ_TAC THENL
     [ACCEPT_TAC am;
      ACCEPT_TAC hr0;
      REWRITE_TAC[ALL] THEN BETA_TAC THEN REPEAT CONJ_TAC THEN
      FIRST [S2N_MP_WIN_TAC; wintac];
      X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [w;`a:int64`;s;s'] (CONJUNCT2(CONJUNCT2
        S2N_MP_FRAME_KEEP)))
      THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ACCEPT_TAC frame;
                           DISCH_THEN ACCEPT_TAC]]);;

let s2n_mp_tail_w1 =
 `[word_sub stackpointer (word (sk + 130720)),sk + 130720; tlsb:int64,36;
   conn:int64,4280; idata:int64,val(ihwm:int32)]`;;

(* the length of hb and its bytes in handshake.io at the entry state s0      *)

let S2N_MP_HIO_S0_TAC =
  W(fun (asl,w) ->
    let invth = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv_mid" (concl th)) asl) in
    let ghs = s2n_mp_gh_rules asl in
    let th = REWRITE_RULE ghs
      (REWRITE_RULE[S2N_MP_MID_SPLIT; s2n_srv_hs_in; LET_DEF; LET_END_DEF]
         invth) in
    let bl = find (fun th -> has_const_named "bytelist" (concl th))
                  (CONJUNCTS th) in
    let iorc0 = s2n_mp_asm asl `val(iorc:int32) = 0` in
    let bl' = REWRITE_RULE[iorc0; WORD_ADD_0; SUB_0] bl in
    ASSUME_TAC bl' THEN
    SUBGOAL_THEN `LENGTH (hb:byte list) = val(iowc:int32)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`iodata:int64`; `val(iowc:int32)`; `s0:armstate`]
                   S2N_MP_LENGTH_BYTELIST) THEN
      REWRITE_TAC[bl'];
      ALL_TAC]);;

(* the block of handshake.io is apart from the stack window and the TLS      *)
(* block (it is a live block, inside the regions of the allocator)           *)

let S2N_MP_APART_BLOCK_TAC (mtm:term) =
  W(fun (asl,w) ->
    let thms = map snd asl in
    let asm p = find (fun th -> p (concl th)) thms in
    let am = asm (fun c ->
      try fst(dest_const(fst(strip_comb c))) = "allocator_model"
      with Failure _ -> false) in
    let regions,align,hr,live,alloc,free =
      match snd(strip_comb(concl am)) with
        [a;b;c;d;e;f] -> a,b,c,d,e,f | _ -> failwith "allocator_model" in
    let hr0 = asm (fun c ->
      match strip_comb c with
        v,[_;Var("s0",_)] -> v = hr | _ -> false) in
    let h = hd(snd(strip_comb(concl hr0))) in
    let mth = asm (fun c -> c = mtm) in
    let p,n = dest_pair(rand(rator(concl mth))) in
    let eth = MP (ISPECL [regions;align;hr;live;alloc;free;h;`s0:armstate`;p;n]
                         S2N_MP_LIVE_REGION) (CONJ am (CONJ hr0 mth)) in
    let aths = filter (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l) ->
          l = regions
      | _ -> false) thms in
    let facts = map (fun ath ->
      REWRITE_RULE[NONOVERLAPPING_CLAUSES]
        (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ eth ath))) aths in
    MAP_EVERY ASSUME_TAC facts);;

let S2N_MP_NOV_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
         REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN FIRST_ASSUM ACCEPT_TAC];;

(* the block of handshake.io: the reduced form of the facts that mention     *)
(* (iodata, if iodata = 0 then 0 else val iosz) (iodata = 0 implies the size *)
(* is 0), and its apartness from the stack window and the TLS block (a live *)
(* block, or empty when the handshake is complete and handshake.io freed) *)

let S2N_MP_HIO_APART_TAC =
  let e_tm = `(if iodata:int64 = word 0 then 0 else val(iosz:int32)) =
              val iosz` in
  SUBGOAL_THEN e_tm (fun e_th ->
    W(fun (asl,_) ->
      let ifs = filter (fun (_,th) ->
        free_in `if iodata:int64 = word 0 then 0 else val(iosz:int32)`
                (concl th) && not (concl th = e_tm)) asl in
      MAP_EVERY (fun (_,th) -> ASSUME_TAC(REWRITE_RULE[e_th] th)) ifs)) THENL
   [ASM_CASES_TAC `iodata:int64 = word 0` THENL
     [SUBGOAL_THEN `iosz:int32 = word 0` SUBST_ALL_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[VAL_WORD_0]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (iodata:int64,val(iosz:int32))
      (word_sub stackpointer (word (sk + 130720)),sk + 130720) /\
    nonoverlapping (iodata:int64,val(iosz:int32)) (tlsb:int64,36)`
   (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THENL
   [W(fun (asl,_) ->
      let d184 = s2n_mp_asm_p asl (fun c ->
        is_disj c && free_in `ioall:int32` (rand c) &&
        free_in `ioall:int32` (lhand c)) in
      DISJ_CASES_THEN2
        (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th) THEN
           S2N_MP_APART_BLOCK_TAC
             `MEM (iodata:int64,val(iosz:int32))
                  ((live:H->(int64#num)list) h)` THEN
           CONJ_TAC THEN S2N_MP_NOV_TAC)
        (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th) THEN
           CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN
           DISJ1_TAC THEN ASM_REWRITE_TAC[])
        d184);
    ALL_TAC];;

let S2N_MP_VAL32_LE_TAC =
  W(fun (asl,g) ->
    let x = rand(lhand g) in
    MP_TAC(ISPEC x VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

(* the bytes of hb in handshake.io after the wipe (the blob is not written)  *)

let S2N_MP_HIO_BYTES_TAC se =
  let le_tac = MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `val(iohwm:int32)` THEN
               CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC in
  SUBGOAL_THEN (s2n_mp_at se `read (memory :> bytelist
    (iodata:int64,val(iowc:int32))) s9 =
                hb`) ASSUME_TAC THENL
   [MP_TAC(ISPECL [s2n_mp_tail_w1; `iodata:int64`; `val(iowc:int32)`;
                   `s0:armstate`; se] S2N_MP_FRAME_BYTELIST) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC S2N_MP_PREFIX_APART THEN
          EXISTS_TAC `val(iosz:int32)` THEN REPEAT CONJ_TAC THENL
           [le_tac; S2N_MP_VAL32_LE_TAC; FIRST_ASSUM ACCEPT_TAC];
          MATCH_MP_TAC S2N_MP_PREFIX_APART THEN
          EXISTS_TAC `val(iosz:int32)` THEN REPEAT CONJ_TAC THENL
           [le_tac; S2N_MP_VAL32_LE_TAC; FIRST_ASSUM ACCEPT_TAC];
          MATCH_MP_TAC S2N_MP_PREFIX_APART THEN
          EXISTS_TAC `val(iosz:int32)` THEN REPEAT CONJ_TAC THENL
           [le_tac; S2N_MP_VAL32_LE_TAC; S2N_MP_NOV_TAC];
          MATCH_MP_TAC S2N_MP_PREFIX_APART2 THEN
          MAP_EVERY EXISTS_TAC [`val(iosz:int32)`; `val(isize:int32)`] THEN
          REPEAT CONJ_TAC THENL
           [le_tac; S2N_MP_VAL32_LE_TAC; FIRST_ASSUM ACCEPT_TAC;
            S2N_MP_VAL32_LE_TAC; S2N_MP_NOV_TAC]];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* the regions of the stuffer area that the callees of a pass write, with    *)
(* the ghost values of the entry state (the list of s2n_mp_wbuf, the stack *)
(* window and the TLS block) *)

let s2n_mp_wbuf_list_tm =
 `APPEND (s2n_mp_wbuf conn s0)
    [word_sub stackpointer (word (sk + 130720)),sk + 130720; tlsb:int64,36]`;;

let s2n_mp_w2_eq asl =
  let ghs = s2n_mp_gh_rules asl in
  (REWRITE_CONV[s2n_mp_wbuf; APPEND] THENC REWRITE_CONV ghs)
    s2n_mp_wbuf_list_tm;;

(* the frame fact of the premise of S2N_MP_OK_HEAD (with the list of *)
(* s2n_mp_wbuf of the entry state) from the one with the explicit list *)

let S2N_MP_WBUF_FRAME_TAC s' =
  W(fun (asl,_) ->
    let th = s2n_mp_w2_eq asl in
    S2N_MP_FRAME_FACT_TO_TAC (rhs(concl th)) s' THEN
    SUBGOAL_THEN (s2n_mp_frame_of (lhs(concl th)) |> fun fr ->
                    mk_comb(mk_comb(fr,`s0:armstate`),s')) ASSUME_TAC THENL
     [REWRITE_TAC[th] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]);;

(* the premises of S2N_MP_OK_HEAD that are about the entry state of a path   *)
(* of the wipe (hio blob not written) *)

let S2N_MP_OK_ARGS se =
  let vars,_ = strip_forall S2N_MP_OK_HEAD_STMT in
  map (fun v ->
    match fst(dest_var v) with
      "w" -> `130720`
    | "d" -> `[]:byte list`
    | "s" -> `s0:armstate`
    | "s'" -> se
    | "P" -> s2n_mp_prims
    | _ -> v) vars;;

(* the apartness premise of S2N_MP_OK_HEAD for the wipe: the stack window,   *)
(* the TLS block, the in blob and the handshake.io blob are apart from the   *)
(* connection *)

let S2N_MP_P11_TAC =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
   [S2N_MP_NOV_TAC; S2N_MP_NOV_TAC;
    MATCH_MP_TAC S2N_MP_PREFIX_APART2 THEN
    MAP_EVERY EXISTS_TAC [`4280`; `val(isize:int32)`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; CONV_TAC NUM_REDUCE_CONV;
      FIRST_ASSUM ACCEPT_TAC; S2N_MP_VAL32_LE_TAC; S2N_MP_NOV_TAC];
    S2N_MP_NOV_TAC];;

(* the after-facts of a wipe path that keeps handshake.io: the cursors of    *)
(* handshake.io as they are, those of header_in, in and buffer_in cleared *)

let S2N_MP_WIPE_AFTER_TAC se =
  W(fun (asl,_) ->
    let ghs = s2n_mp_gh_rules asl in
    let iorc0 = REWRITE_RULE[VAL_EQ_0]
                  (s2n_mp_asm asl `val(iorc:int32) = 0`) in
    let hwm_eq = REWRITE_RULE[VAL_EQ]
                   (s2n_mp_asm asl `val(iohwm:int32) = val(iowc:int32)`) in
    let len_eq = s2n_mp_asm asl `LENGTH (hb:byte list) = val(iowc:int32)` in
    let wc_eq = SYM(REWRITE_RULE[WORD_VAL]
                      (AP_TERM `word:num->int32` len_eq)) in
    let brc_eq = s2n_mp_asm asl `brc:int32 = bwc` in
    let facts = map (fun t ->
      REWRITE_RULE[iorc0; wc_eq; hwm_eq] (s2n_mp_asm asl (s2n_mp_at se t)))
      [`read (memory :> bytes32 (word_add conn (word 1896))) s9 = iorc`;
       `read (memory :> bytes32 (word_add conn (word 1900))) s9 = iowc`;
       `read (memory :> bytes32 (word_add conn (word 1904))) s9 = iohwm`] in
    let byt = REWRITE_RULE[GSYM len_eq]
      (s2n_mp_asm asl (s2n_mp_at se `read (memory :> bytelist
        (iodata:int64,val(iowc:int32))) s9 = hb`)) in
    MAP_EVERY ASSUME_TAC (byt :: facts) THEN
    SUBGOAL_THEN (s2n_mp_at se `s2n_mp_after conn (hb:byte list) s0 s9`)
      ASSUME_TAC THENL
     [REWRITE_TAC[s2n_mp_after] THEN REWRITE_TAC ghs THEN
      REWRITE_TAC[brc_eq; COND_CLAUSES] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]);;

(* the head invariant at the end of the wipe path, from S2N_MP_OK_HEAD       *)

let S2N_MP_OK_APPLY_TAC se =
  W(fun (asl,_) ->
    let ghs = s2n_mp_gh_rules asl in
    let ok = REWRITE_RULE[APPEND_NIL] (SPECL (S2N_MP_OK_ARGS se)
      S2N_MP_OK_HEAD) in
    let ant = fst(dest_imp(concl ok)) in
    let p11 = find (fun c ->
      match strip_comb c with
        Const("ALL",_),_ -> true | _ -> false) (conjuncts ant) in
    SUBGOAL_THEN p11 ASSUME_TAC THENL
     [REWRITE_TAC ghs THEN S2N_MP_P11_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ok THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* read SP s' = stackpointer, from read SP s' = (sp - k) + k *)

let S2N_MP_SP_TAC =
  W(fun (asl,g) ->
    let th = snd(find (fun (_,th) ->
      is_eq(concl th) && lhand(concl th) = lhand g) asl) in
    SUBST1_TAC th THEN CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The frame of the tail lemmas in terms of the regions of the allocator:
   the *)
(* bytes written in the connection and in the blob of `in` are inside live *)
(* blocks, which are inside regions. *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_EX_CONT_TRANS = prove
 (`!(a:int64) m (b:int64) n (l:(int64#num)list).
     contained (a,m) (b,n) /\ EX (contained (b,n)) l
     ==> EX (contained (a,m)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `r:int64#num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `r:int64#num` THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  SPEC_TAC(`r:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_TRANS THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `n:num`] THEN ASM_REWRITE_TAC[]);;

let S2N_MP_LIVE_CONT_REGION = prove
 (`!regions align heap_repr live alloc free (h:H) (s:armstate)
    (a:int64) (m:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ EX (contained (a,m)) (live h)
     ==> EX (contained (a,m)) regions`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `r:int64#num` STRIP_ASSUME_TAC o
    REWRITE_RULE[GSYM EX_MEM] o
    check (fun th -> has_const_named "EX" (concl th))) THEN
  SUBGOAL_THEN
   `!p:int64 n:num. contained (a,m) (p,n) /\ MEM (p,n) (live (h:H))
                    ==> EX (contained (a,m)) regions`
   (MP_TAC o SPECL [`FST(r:int64#num)`; `SND(r:int64#num)`]) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_MP_EX_CONT_TRANS THEN
    MAP_EVERY EXISTS_TAC [`p:int64`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_MP_LIVE_REGION THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr:H->armstate->bool`;
                          `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                          `free:H->int64->H`; `h:H`; `s:armstate`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[]]);;

let S2N_MP_CONN_REGION = prove
 (`!(conn:int64) regions k n.
     EX (contained (conn,4280)) regions /\ k + n <= 4280
     ==> EX (contained (word_add conn (word k),n)) regions`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_MP_EX_CONT_TRANS THEN
  EXISTS_TAC `conn:int64` THEN EXISTS_TAC `4280` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_MP_CONT_CONN THEN ASM_REWRITE_TAC[]);;

(* the facts that make the bytes written by the wipe (in the connection and  *)
(* in the blob of `in`) part of the regions of the allocator *)

let S2N_MP_TAIL_REGIONS_TAC =
  W(fun (asl,w) ->
    let thms = map snd asl in
    let asm p = find (fun th -> p (concl th)) thms in
    let am = asm (fun c ->
      try fst(dest_const(fst(strip_comb c))) = "allocator_model"
      with Failure _ -> false) in
    let regions,align,hr,live,alloc,free =
      match snd(strip_comb(concl am)) with
        [a;b;c;d;e;f] -> a,b,c,d,e,f | _ -> failwith "allocator_model" in
    let hr0 = asm (fun c ->
      match strip_comb c with
        v,[_;Var("s0",_)] -> v = hr | _ -> false) in
    let h = hd(snd(strip_comb(concl hr0))) in
    let ex_conn = asm (fun c ->
      c = mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                          `contained (conn:int64,4280)`),regions)) in
    let h5 = asm (fun c -> c = `val(hhwm:int32) <= 5`) in
    let conn_fact k n arith =
      MP (ISPECL [`conn:int64`; regions; mk_small_numeral k; n]
                 S2N_MP_CONN_REGION) (CONJ ex_conn arith) in
    let num_fact (k,n) =
      conn_fact k (mk_small_numeral n)
        (EQT_ELIM(NUM_REDUCE_CONV
           (mk_binop `(<=):num->num->bool`
              (mk_binop `(+):num->num->num` (mk_small_numeral k)
                 (mk_small_numeral n)) `4280`))) in
    let hh_fact =
      conn_fact 1624 `val(hhwm:int32)`
        (MP (ARITH_RULE `val(hhwm:int32) <= 5 ==> 1624 + val hhwm <= 4280`)
            h5) in
    let facts = map num_fact [1656,13; 1696,8; 1708,1; 1712,40; 1792,4]
                @ [hh_fact] in
    MAP_EVERY ASSUME_TAC facts THEN
    SUBGOAL_THEN `EX (contained (idata:int64,val(ihwm:int32)))
                     ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
     [S2N_MP_INBLOB_LIVE_TAC; ALL_TAC] THEN
    W(fun (asl,_) ->
      let ibl = s2n_mp_asm asl `EX (contained (idata:int64,val(ihwm:int32)))
                                   ((live:H->(int64#num)list) h)` in
      ASSUME_TAC(MP (ISPECL [regions;align;hr;live;alloc;free;h;
                             `s0:armstate`; `idata:int64`;
                             `val(ihwm:int32)`] S2N_MP_LIVE_CONT_REGION)
                    (CONJ am (CONJ hr0 ibl)))));;

(* ------------------------------------------------------------------------- *)
(* The tail of a pass that has consumed the record: the call of              *)
(* s2n_record_wipe at the offset 708 and the return.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_TAIL_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_MP_ENV_TAC THEN S2N_MP_GHOSTS_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_MP_NORM_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_MP_FACTS_TAC THEN S2N_MP_INBUF_TAC THEN S2N_MP_HHWM_TAC THEN
  S2N_MP_KEEP_GH_TAC THEN S2N_MP_ENV_ATOM_TAC THEN S2N_MP_APART_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A) [layout "s2n_record_wipe"] THEN
  S2N_MP_RW_FACTS_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A) [] THEN
  S2N_MP_STACK_CANON_FROM "s0" THEN S2N_MP_TAIL_REGIONS_TAC THEN
  S2N_MP_FINAL_TAC THEN
  W(fun (asl,w) ->
    let se = rand(lhand(fst(dest_conj w))) in
    S2N_MP_FRAME_FACT_TO_TAC s2n_mp_tail_w1 se THEN
    SUBGOAL_THEN (s2n_mp_at se `(heap_repr:H->armstate->bool) h s9`)
      ASSUME_TAC THENL
     [S2N_MP_HEAP_KEEP_W S2N_MP_INBLOB_WIN_TAC; ALL_TAC] THEN
    S2N_MP_HIO_S0_TAC THEN S2N_MP_HIO_APART_TAC THEN
    S2N_MP_HIO_BYTES_TAC se THEN
    S2N_MP_WBUF_FRAME_TAC se THEN S2N_MP_WIPE_AFTER_TAC se THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_MP_SP_TAC; S2N_MP_OK_APPLY_TAC se]);;

let S2N_MP_TAIL708 = prove(S2N_MP_TAIL708_STMT, S2N_MP_TAIL_TAC);;

let S2N_MP_TAIL204 = prove(S2N_MP_TAIL204_STMT, S2N_MP_TAIL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bytes written do not change when the client's hello or Finished is *)
(* appended to the trace (S2N_MP_WIRE_RECV): the records written before the *)
(* ServerHello are plain (a trace of the shape of S2N_HCP_TR_SHAPE, from the *)
(* position in the table), and a Finished comes after the ServerHello, which *)
(* has fixed the suite and the prefix (the next event, TLS_NEXT_RECVFIN_ *)
(* FACTS). The lemmas of the ClientHello lift (s2n_hsl_ch_append_proof.ml, *)
(* s2n_hsl_ch_parts_proof.ml) and of the receivers (s2n_hsl_recv.ml). *)
(* ------------------------------------------------------------------------- *)


let S2N_MP_VIEW_RO = prove
 (`!(P:tls_prims) (cfg:tls_cfg) (ss:byte list) (tr:tls_ev list)
    (ri:tls_rec list) (ro:tls_rec list) (R:byte list) (rest:byte list)
    (S:byte list) (u:byte list) (st:tls_server_state) (part:bool).
     tls_view_mid P cfg ss tr ri ro R rest S u st part
     ==> tls_ro_ok part (tls_items T [] tr) ro`,
  REWRITE_TAC[tls_view_mid] THEN MESON_TAC[]);;

let S2N_MP_VIEW_ORDER = prove
 (`!(P:tls_prims) (cfg:tls_cfg) (ss:byte list) (tr:tls_ev list)
    (ri:tls_rec list) (ro:tls_rec list) (R:byte list) (rest:byte list)
    (S:byte list) (u:byte list) (st:tls_server_state) (part:bool).
     tls_view_mid P cfg ss tr ri ro R rest S u st part
     ==> tls_srv_order tr st`,
  REWRITE_TAC[tls_view_mid; TLS_SRV_TRACE_ORDER] THEN MESON_TAC[]);;

let S2N_MP_RECV_EV_CH = prove
 (`s2n_hsl_recv_ev (word 1) = HandshakeEvent RecvClientHello`,
  REWRITE_TAC[s2n_hsl_recv_ev; tls_msg_client_hello] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

(* the shape of the trace at a ClientHello, from the position of the        *)
(* connection (s2n_srv_fields_in) and the order of the events                *)

let S2N_MP_SHAPE_IMP = prove
 (`!(P:tls_prims) (cfg:tls_cfg) (ss:byte list) (tr:tls_ev list)
    (ri:tls_rec list) (ro:tls_rec list) (R:byte list) (rest:byte list)
    (S:byte list) (u:byte list) (conn:int64) (s0:armstate).
     (?st. tls_view_mid P cfg ss tr ri ro R rest S u st F) /\
     s2n_srv_fields_in conn tr s0 /\
     tls_srv_next_event tr (s2n_hsl_recv_ev (HD u))
     ==> (HD u = word 1
          ==> S2N_HCP_TR_SHAPE tr /\ S2N_HCP_MS_SHAPE (tls_ev_msgs tr))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `st:tls_server_state` ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `tls_srv_next_event (tr:tls_ev list)
                  (HandshakeEvent RecvClientHello)` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_srv_next_event (tr:tls_ev list)
                   (s2n_hsl_recv_ev (HD (u:byte list)))` THEN
    ASM_REWRITE_TAC[S2N_MP_RECV_EV_CH];
    ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `tr:tls_ev list`; `st:tls_server_state`;
                `s0:armstate`] S2N_HCP_SHAPE_FIELDS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP S2N_MP_VIEW_ORDER);
      FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the statement: S2N_MP_WIRE_RECV *)

let S2N_MP_WIRE_RECV_STMT =
 `!(P:tls_prims) (cfg:tls_cfg) (g:tls_ghost) (m:byte list).
    tls_g_S g = tls_g_wire P g /\ tls_g_fl g = [] /\
    (HD m = word 1
     ==> S2N_HCP_TR_SHAPE (tls_g_tr g) /\
         S2N_HCP_MS_SHAPE (tls_ev_msgs (tls_g_tr g))) /\
    tls_srv_next_event (tls_g_tr g) (s2n_hsl_recv_ev (HD m)) /\
    (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
            (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g) m st F) /\
    tls_hs_complete m /\ (HD m = word 1 \/ HD m = word 20)
    ==> tls_g_S g =
        tls_g_wire P
          (TlsGhost (tls_g_ss g) (APPEND (tls_g_tr g) [EvMsg T m]) []
                    (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
                    (tls_g_S g) (tls_g_inp g))`;;

let S2N_MP_WIRE_RECV = prove
 (S2N_MP_WIRE_RECV_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `tls_srv_wire P (APPEND (tls_g_tr (g:tls_ghost)) [EvMsg T (m:byte list)])
      (tls_g_ss g) (tls_g_ro g) =
    tls_srv_wire P (tls_g_tr g) (tls_g_ss g) (tls_g_ro g)` ASSUME_TAC THENL
   [ASM_CASES_TAC `HD (m:byte list) = word 1` THENL
     [(* a ClientHello: the records written are plain *)
      FIRST_X_ASSUM(fun th ->
        if is_imp(concl th) &&
           lhand(concl th) = `HD (m:byte list) = word 1`
        then STRIP_ASSUME_TAC(MP th (ASSUME `HD (m:byte list) = word 1`))
        else NO_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `st:tls_server_state` ASSUME_TAC o
                    check (fun th -> is_exists(concl th))) THEN
      FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP S2N_MP_VIEW_RO th)) THEN
      SUBGOAL_THEN `ALL (\r. ~tls_rec_prot r) (tls_g_ro (g:tls_ghost))`
        ASSUME_TAC THENL
       [MP_TAC(SPECL [`tls_g_tr (g:tls_ghost)`; `F`;
                      `tls_g_ro (g:tls_ghost)`] S2N_HCA_RO_PLAIN) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[tls_srv_wire; TLS_EV_MSGS_APPEND_MSG] THEN
      MATCH_MP_TAC S2N_HCA_WIRE_OUT_PLAIN THEN ASM_REWRITE_TAC[];
      (* the Finished of the client: after the ServerHello *)
      SUBGOAL_THEN `HD (m:byte list) = word 20` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(m:byte list = [])` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o check (fun th ->
          concl th = `tls_hs_complete (m:byte list)`)) THEN
        REWRITE_TAC[tls_hs_complete] THEN STRIP_TAC THEN
        MATCH_MP_TAC S2N_MP_LEN4_NE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC TLS_SRV_WIRE_APPEND_RECV THEN CONJ_TAC THENL
       [REWRITE_TAC[tls_nonhello_msg; tls_msg_client_hello;
                    tls_msg_server_hello] THEN
        ASM_REWRITE_TAC[] THEN
        CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];
        MP_TAC(SPEC `tls_g_tr (g:tls_ghost)` TLS_NEXT_RECVFIN_FACTS) THEN
        ANTS_TAC THENL
         [FIRST_X_ASSUM(fun th ->
            if (try fst(dest_const(fst(strip_comb(concl th)))) =
                    "tls_srv_next_event" with _ -> false)
            then MP_TAC th else NO_TAC) THEN
          ASM_REWRITE_TAC[];
          STRIP_TAC THEN ASM_REWRITE_TAC[]]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `tls_g_S (g:tls_ghost) = tls_g_wire P g`)) THEN
  ASM_REWRITE_TAC[tls_g_wire; tls_g_fl; tls_g_ss; tls_g_tr; tls_g_ri;
                  tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
                  APPEND_NIL]);;

(* ------------------------------------------------------------------------- *)
(* The entry of the table at the position of the message in flight           *)
(* (S2N_MP_POS_ENTRY): the handshake of the connection is the type 35 or 51  *)
(* (the full handshakes with the middlebox compatibility mode, without and   *)
(* with the HelloRetryRequest), and the position of the message is such that *)
(* the events of the table up to it, without the client's change_cipher_spec *)
(* records, are those of the trace, with and without the message (s2n_rel_   *)
(* progress at mn and mn + 1): the entry at mn has the event of the message  *)
(* (a ClientHello or the client's Finished) as its only event, so that the   *)
(* writer of the entry is the client ('C' = 67), the record type of the      *)
(* entry is that of a handshake message and its message type is that of the  *)
(* message. A finite check of the entries of the two rows.                   *)
(* ------------------------------------------------------------------------- *)

(* the body of a complete message is less than 2^24 bytes *)

let S2N_MP_BODY_LT = prove
 (`!m:byte list. tls_hs_complete m ==> LENGTH (TL(TL(TL(TL m)))) < 2 EXP 24`,
  GEN_TAC THEN REWRITE_TAC[tls_hs_complete] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `a:byte` (X_CHOOSE_THEN `b:byte`
    (X_CHOOSE_THEN `c:byte` (X_CHOOSE_THEN `d:byte`
      (X_CHOOSE_THEN `r:byte list` SUBST_ALL_TAC)))) o
    MATCH_MP S2N_MP_LIST4) THEN
  REWRITE_TAC[TL] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[LENGTH; S2N_MP_EL123] THEN
  MP_TAC(ISPEC `[b:byte;c;d]` TLS_NUM_BOUND) THEN
  REWRITE_TAC[LENGTH; ARITH] THEN ARITH_TAC);;

(* the events of a complete message of the type 1 and 20 *)

let S2N_MP_EV_CH = prove
 (`!m:byte list. tls_hs_complete m /\ HD m = word 1
        ==> tls_ev_event (EvMsg T m) = SOME (HandshakeEvent RecvClientHello)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_MP_HS_OF_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `TL(TL(TL(TL (m:byte list))))` S2N_HCA_EV_HELLO) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_MP_BODY_LT THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_MP_EV_FIN = prove
 (`!m:byte list. tls_hs_complete m /\ HD m = word 20
        ==> tls_ev_event (EvMsg T m) = SOME (HandshakeEvent RecvFinished)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_MP_HS_OF_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `TL(TL(TL(TL (m:byte list))))` TLS_EV_EVENT_CFINISHED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_MP_BODY_LT THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[tls_msg_finished]]);;

(* the step of the relation of the position: the events of the entry mn,     *)
(* without the client's change_cipher_spec records, are the event of the     *)
(* message                                                                   *)

let s2n_mp_step = new_definition
 `s2n_mp_step (t:num) (mn:num) (ev:tls_server_event) <=>
    tls_opt_all
      (\rs. tls_opt_all
              (\rs'. APPEND (tls_no_rccs (MAP SOME rs))
                            [SOME (HandshakeEvent ev)] =
                     tls_no_rccs (MAP SOME rs'))
              (tls13_rfc_records_of_gcc13_O2 t 0
                 (SUB_LIST(0,mn + 1) (tls13_handshake_row_gcc13_O2 t))))
      (tls13_rfc_records_of_gcc13_O2 t 0
         (SUB_LIST(0,mn) (tls13_handshake_row_gcc13_O2 t)))`;;

let s2n_mp_entry_ok = new_definition
 `s2n_mp_entry_ok (t:num) (mn:num) (mt:num) <=>
    tls13_sm_writer_gcc13_O2 (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67 /\
    tls13_sm_record_type_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_HANDSHAKE /\
    tls13_sm_message_type_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = mt`;;

let S2N_MP_FILTER_EV = prove
 (`!(tr:tls_ev list) (m:byte list) (ev:tls_server_event).
     tls_ev_event (EvMsg T m) = SOME (HandshakeEvent ev)
     ==> tls_no_rccs (MAP tls_ev_event (APPEND tr [EvMsg T m])) =
         APPEND (tls_no_rccs (MAP tls_ev_event tr))
                [SOME (HandshakeEvent ev)]`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[MAP_APPEND; MAP; tls_no_rccs; FILTER_APPEND; FILTER;
                  injectivity "option"; distinctness "tls_server_record_event";
                  APPEND]);;

let S2N_MP_REL_STEP0 = prove
 (`!(tr:tls_ev list) (m:byte list) (ev:tls_server_event)
    (o1:(tls_server_record_event list)option)
    (o2:(tls_server_record_event list)option).
     tls_ev_event (EvMsg T m) = SOME (HandshakeEvent ev) /\
     tls_opt_all (\rs. tls_no_rccs (MAP tls_ev_event tr) =
                       tls_no_rccs (MAP SOME rs)) o1 /\
     tls_opt_all (\rs. tls_no_rccs (MAP tls_ev_event (APPEND tr [EvMsg T m])) =
                       tls_no_rccs (MAP SOME rs)) o2
     ==> tls_opt_all
           (\rs. tls_opt_all
                   (\rs'. APPEND (tls_no_rccs (MAP SOME rs))
                                 [SOME (HandshakeEvent ev)] =
                          tls_no_rccs (MAP SOME rs')) o2) o1`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `o1:(tls_server_record_event list)option`
                         (cases "option")) THEN
  STRUCT_CASES_TAC(ISPEC `o2:(tls_server_record_event list)option`
                         (cases "option")) THEN
  REWRITE_TAC[tls_opt_all] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_MP_FILTER_EV o
              check (fun th -> concl th =
                `tls_ev_event (EvMsg T (m:byte list)) =
                 SOME (HandshakeEvent (ev:tls_server_event))`)) THEN
  ASM_MESON_TAC[]);;

let S2N_MP_REL_STEP = prove
 (`!t mn (tr:tls_ev list) (m:byte list) (ev:tls_server_event).
     tls_ev_event (EvMsg T m) = SOME (HandshakeEvent ev) /\
     s2n_rel_progress 2 t mn tr /\
     s2n_rel_progress 2 t (mn + 1) (APPEND tr [EvMsg T m])
     ==> s2n_mp_step t mn ev`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rel_progress; s2n_mp_step] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`tr:tls_ev list`; `m:byte list`;
    `ev:tls_server_event`;
    `tls13_rfc_records_of_gcc13_O2 t 0
       (SUB_LIST(0,mn) (tls13_handshake_row_gcc13_O2 t))`;
    `tls13_rfc_records_of_gcc13_O2 t 0
       (SUB_LIST(0,mn + 1) (tls13_handshake_row_gcc13_O2 t))`]
    S2N_MP_REL_STEP0) THEN
  ASM_REWRITE_TAC[]);;

(* the finite check: for each entry of the rows of the types 35 and 51 *)

let S2N_MP_NIL_NOT_CONS = prove
 (`!(h:A) t. ~([] = CONS h t)`,
  MESON_TAC[NOT_CONS_NIL]);;

let S2N_MP_POS_FINAL_CONV =
  REWRITE_CONV[tls_opt_all; tls_no_rccs; FILTER; MAP; APPEND; CONS_11;
               NOT_CONS_NIL; S2N_MP_NIL_NOT_CONS; injectivity "option";
               distinctness "option"; TLS_SERVER_EVENT_DISTINCT;
               TLS_SERVER_EVENT_INJECTIVE; injectivity
                 "tls_server_record_event";
               distinctness "tls_server_record_event"; COND_CLAUSES;
               GSYM APPEND_ASSOC; IMP_CLAUSES; AND_CLAUSES; OR_CLAUSES;
               NOT_CLAUSES; EQ_CLAUSES];;

let S2N_MP_POS_TAC =
  REWRITE_TAC[s2n_mp_step; s2n_mp_entry_ok] THEN
  CONV_TAC(EXPAND_CASES_CONV THENC TLS13_RFC_CONV_GCC13_O2 THENC
           S2N_MP_POS_FINAL_CONV);;

let S2N_MP_LEN35 = TLS13_RFC_CONV_GCC13_O2
  `LENGTH (tls13_handshake_gcc13_O2 35)`;;
let S2N_MP_LEN51 = TLS13_RFC_CONV_GCC13_O2
  `LENGTH (tls13_handshake_gcc13_O2 51)`;;

let S2N_MP_POS_FIN35 = prove
 (`!mn. mn < 10
        ==> (s2n_mp_step 35 mn RecvClientHello ==> s2n_mp_entry_ok 35 mn 1) /\
            (s2n_mp_step 35 mn RecvFinished ==> s2n_mp_entry_ok 35 mn 20)`,
  S2N_MP_POS_TAC);;

let S2N_MP_POS_FIN51 = prove
 (`!mn. mn < 12
        ==> (s2n_mp_step 51 mn RecvClientHello ==> s2n_mp_entry_ok 51 mn 1) /\
            (s2n_mp_step 51 mn RecvFinished ==> s2n_mp_entry_ok 51 mn 20)`,
  S2N_MP_POS_TAC);;

let S2N_MP_POS_FIN = prove
 (`!t mn. (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t)
          ==> (s2n_mp_step t mn RecvClientHello ==> s2n_mp_entry_ok t mn 1) /\
              (s2n_mp_step t mn RecvFinished ==> s2n_mp_entry_ok t mn 20)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [UNDISCH_TAC `mn < LENGTH (tls13_handshake_gcc13_O2 35)` THEN
    REWRITE_TAC[S2N_MP_LEN35] THEN MATCH_ACCEPT_TAC S2N_MP_POS_FIN35;
    UNDISCH_TAC `mn < LENGTH (tls13_handshake_gcc13_O2 51)` THEN
    REWRITE_TAC[S2N_MP_LEN51] THEN MATCH_ACCEPT_TAC S2N_MP_POS_FIN51]);;

(* the entry of the table at the position of the message in flight (a        *)
(* ClientHello or the client's Finished)                                     *)

let S2N_MP_POS_ENTRY_STMT =
 `!(tr:tls_ev list) (m:byte list) (t:num) (mn:num).
    tls_hs_complete m /\ s2n_rel_progress 2 t mn tr /\
    s2n_rel_progress 2 t (mn + 1) (APPEND tr [EvMsg T m]) /\
    (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
    (HD m = word 1 \/ HD m = word 20)
    ==> tls13_sm_writer_gcc13_O2
          (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67 /\
        tls13_sm_record_type_gcc13_O2
          (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_HANDSHAKE /\
        word(tls13_sm_message_type_gcc13_O2
               (EL mn (tls13_handshake_row_gcc13_O2 t))) = HD m`;;

let S2N_MP_POS_ENTRY = prove
 (S2N_MP_POS_ENTRY_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`t:num`; `mn:num`] S2N_MP_POS_FIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
    can (find_term (fun x -> x = `word 20:byte`)) (concl th))) THENL
   [MP_TAC(SPECL [`t:num`; `mn:num`; `tr:tls_ev list`; `m:byte list`;
                  `RecvClientHello`] S2N_MP_REL_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_MP_EV_CH THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun st -> FIRST_ASSUM(fun imp ->
      MP_TAC(REWRITE_RULE[s2n_mp_entry_ok] (MATCH_MP imp st)))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`t:num`; `mn:num`; `tr:tls_ev list`; `m:byte list`;
                  `RecvFinished`] S2N_MP_REL_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_MP_EV_FIN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun st -> FIRST_ASSUM(fun imp ->
      MP_TAC(REWRITE_RULE[s2n_mp_entry_ok] (MATCH_MP imp st)))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;
