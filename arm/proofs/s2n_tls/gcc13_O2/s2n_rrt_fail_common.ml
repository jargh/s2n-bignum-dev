(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: what the proofs of the       *)
(* outcomes that fail share for the heap part of the invariant at the state  *)
(* after the call: the instances of S2N_RRT_SHAPEG and S2N_RRT_BLOBSG (the   *)
(* shape and the blobs of the stuffers) from the equations of the fields     *)
(* that the call keeps (from the premise of its partition of the connection) *)
(* and the new values of the blobs of buffer_in and in (the callers prove    *)
(* the conditions that the lemmas ask of them), and the blindness lemma for  *)
(* the owned blocks (S2N_RRT_KX20) with the facts F1 to F3 of its            *)
(* antecedent.                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_fail_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_stages.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_explicit.ml";;

let rrt_fc_shape_fields =
  [1632,64; 1640,32; 1752,64; 1760,32; 1788,8; 1816,64; 1824,32; 1872,64;
   1880,32];;
let rrt_fc_blobs_fields =
  [1632,64; 1640,32; 1644,32; 1668,8; 1752,64; 1760,32; 1764,32; 1768,8;
   1788,8; 1816,64; 1824,32; 1828,32; 1852,8];;

let rrt_fc_rd (bits:int) (k:int) (st:string) : term =
  parse_term (Printf.sprintf
    "read (memory :> bytes%d (word_add (conn:int64) (word %d))) \
       (%s:armstate)" bits k st);;

(* the parts of the invariant at the state before, flat (the blobs for the  *)
(* heap hp of the state after: mono is the monotonicity of the live blocks, *)
(* or none when the heap is the same)                                       *)

let rrt_fc_flat (def:thm) (part:thm) : thm list =
  rrt_pq_flatc (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE [def; ALL; LET_DEF; LET_END_DEF; S2N_RRT_WORD_NEST] part));;

(* the shape and the blobs at the state after, for the values of the fields *)
(*  vals_b: the equations (1672, 1680, 1684, 1688 and the flags 1708 of     *)
(*  buffer_in, with the relation of its bits 0 and 1 to those before),      *)
(*  vals_i: those of 1712, 1720, 1724, 1748 of in; bdv, bsv, bav, bgv,      *)
(*  bflv, idv, isv, iav, iflv their values; c_shape the conditions          *)
(*  bd = 0 ==> bs = 0 and id = 0 ==> is = 0; bi and in_c the conditions of  *)
(*  the blobs. feq k bits is the equation s' = s of a field that is kept.   *)

let rrt_fc_parts (hp:term) (feq:int -> int -> thm)
    (bdv:term) (bsv:term) (bav:term) (bgv:term) (bflv:term)
    (idv:term) (isv:term) (iav:term) (iflv:term)
    (vals_b:thm list) (vals_i:thm list) (c_shape:thm list)
    (bi:thm) (in_c:thm) (shape_s:thm) (blobs_s:thm) : thm * thm =
  let kept_sh = map (fun (k,b) -> feq k b) rrt_fc_shape_fields in
  let kept_bl = map (fun (k,b) -> feq k b) rrt_fc_blobs_fields in
  let shape' = rrt_fl_apply S2N_RRT_SHAPEG
    [`conn:int64`; `s:armstate`; `s':armstate`; bdv; bsv; bflv; idv; isv]
    (kept_sh @ vals_b @ vals_i @ c_shape @ [shape_s]) in
  let blobs' = rrt_fl_apply S2N_RRT_BLOBSG
    [`conn:int64`; `live:H->(int64#num)list`; hp; `s:armstate`;
     `s':armstate`; bdv; bsv; bav; bgv; bflv; idv; isv; iav; iflv]
    (kept_bl @ vals_b @ vals_i @ rrt_pq_flatc bi @ rrt_pq_flatc in_c @
     [blobs_s]) in
  (shape',blobs');;

(* the room of the fragment in the block of buffer_in: the fragment (len     *)
(* bytes, from the offset off) fits, the block does not wrap around, and    *)
(* the address of the fragment is not NULL                                   *)

let rrt_fc_room (bz:bool) : thm * thm * thm =
  let n x = rrt_rf_gets x and eqv x = rrt_rf_eqv x in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let sc = if bz then EQT_INTRO case else EQF_INTRO case in
  let bd_d = REWRITE_RULE [sc; COND_CLAUSES] (eqv "bd") in
  let bs1_d = REWRITE_RULE [sc; COND_CLAUSES] (eqv "bsize1") in
  let hyps = rrt_pq_flatc
    (if bz then
       MP (n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
              ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5 /\\ \
              val len <= 16384") case
     else
       MP (n "~(bdata = word 0) ==> \
              MEM (bdata,val ball) (live2 h) /\\ val bsize <= val ball /\\ \
              val bdata + val bsize < 2 EXP 64 /\\ 5 <= val bsize /\\ \
              val len <= val bsize") case) in
  let len_le = rrt_pq_prove
    ([("a",el (if bz then 5 else 4) hyps); ("b",bs1_d)] @
     (if bz then [] else []))
    (rrt_parse "val len <= val bsize1")
    (ASM_REWRITE_TAC[rrs_val16384] THEN ASM_ARITH_TAC) in
  let bd_bound = rrt_pq_prove
    ([("b",bs1_d); ("d",bd_d)] @
     (if bz then [("nb",CONJUNCT1 (rrt_rf_th "nb"))]
      else [("a",el 2 hyps)]))
    (rrt_parse "val bd + val bsize1 < 2 EXP 64")
    (ASM_REWRITE_TAC[rrs_val16384]) in
  let imps = map snd (filter (fun (_,th) ->
    let c = concl th in is_imp c &&
    can (find_term (fun u -> u = `off:num`)) c &&
    can (find_term (fun u -> u = `bsize1:int32`)) c &&
    not (can (find_term (fun u -> u = `hF:num`)) c)) !rrt_rf_asl) in
  let le5 = rrt_pq_prove
    [("a",n "val hwc <= val hhwm"); ("b",n "val hhwm <= 5")]
    (rrt_parse "val hwc <= 5") ASM_ARITH_TAC in
  let fits = rrt_pq_prove
    (map (fun th -> ("o",th)) imps @ [("l",len_le); ("h",le5)])
    (rrt_parse "off + val len <= val bsize1")
    (ASM_CASES_TAC `val (hwc:int32) < 5` THENL
      [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
         lhand(concl th) = `val (hwc:int32) < 5`)) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
       ASM_CASES_TAC `5 + val (len:int16) <= val (bsize1:int32)` THEN
       ASM_ARITH_TAC;
       SUBGOAL_THEN `val (hwc:int32) = 5` ASSUME_TAC THENL
        [ASM_ARITH_TAC; ALL_TAC] THEN
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
         lhand(concl th) = `val (hwc:int32) = 5`)) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
       ASM_CASES_TAC `val (brc:int32) - (val (iw:int32) - val (ir:int32)) +
                      val (len:int16) <= val (bsize1:int32)` THEN
       ASM_ARITH_TAC]) in
  let bd_ne0 = rrt_pq_prove
    ([("d",bd_d); ("c",case)] @
     (if bz then [("c5",rrt_rf_th "c5")] else []))
    (rrt_parse "~(bd = word 0)") (ASM_REWRITE_TAC[]) in
  let bd_nz = rrt_pq_prove
    [("nz",bd_ne0); ("bnd",bd_bound); ("fits",fits)]
    (rrt_parse "~(word_add bd (word off) = word 0)")
    (ASM_CASES_TAC `off = 0` THENL
      [ASM_REWRITE_TAC[WORD_ADD_0];
       MP_TAC(SPECL [`bd:int64`; `off:num`] S2N_RRT_ADD_NZ) THEN
       ANTS_TAC THENL
        [CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
       REWRITE_TAC[]]) in
  (fits,bd_bound,bd_nz);;

(* the value of the zero extension of the length of the record *)

let S2N_RRT_VAL_ZX16 = prove
 (`!x:int16. val (word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  ARITH_TAC);;

(* a bit of a zero byte, and of the byte word_or x 4 *)

let S2N_RRT_NBIT0_0 = prove(`~bit 0 (word 0:byte)`, CONV_TAC WORD_BLAST);;

let S2N_RRT_BIT0_AND251 = prove
 (`!x:byte. bit 0 (word_and x (word 251)) <=> bit 0 x`, CONV_TAC WORD_BLAST);;

(* the fields that a partition keeps, as equations s' = s: from the pieces   *)
(* (offset, length) of the connection with their equations                   *)

let rrt_fc_feq_of (pieces:(int*int) list) : int -> int -> thm =
  fun k bits ->
    let (off,len) = find (fun (off,len) ->
      off <= k && k + bits/8 <= off + len) pieces in
    let st = if off = 0 then `conn:int64`
             else mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
                          mk_comb(`word:num->int64`,mk_small_numeral off)) in
    let piece = rrt_rf_piece (mk_pair(st,mk_small_numeral len)) in
    let rd = (match bits with
                8 -> S2N_RRT_RD8 | 16 -> S2N_RRT_RD16 | 32 -> S2N_RRT_RD32
              | _ -> S2N_RRT_RD64) in
    let eq = rrt_kept_eq rd st len (k - off) (bits/8) piece in
    CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE [S2N_RRT_WORD_NEST] eq);;

(* the fields that the 20 pieces of the connection keep (the premise of    *)
(* the blindness premise lemma in the table), as equations s' = s           *)

let rrt_fc_feq_prem () : int -> int -> thm =
  let prem = rrt_ok_premise_th () in
  fun k bits -> PROVE_HYP prem (rrs_bh_field_eq rrt_ok_flags k bits);;

(* the heap part of the invariant at the state after a call that leaves in  *)
(* the view of the fragment (its data at the offset off of the block of      *)
(* buffer_in, its size the length of the fragment, its flags byte iflv: 0    *)
(* when the fragment is incomplete, 4 when the record was opened): the       *)
(* shape and the blobs of the stuffers by s2n_rrt_fail_lemmas.ml, the owned  *)
(* blocks by the blindness lemma Kx. a4 is the fact that the flags byte of   *)
(* in at the state after is iflv and nbit that its bit 0 is clear; kxl is    *)
(* the instance of the blindness lemma Kx for the partition of the call and  *)
(* feq k bits the equation s' = s of a kept field (as for rrt_fc_parts)      *)

let rrt_fc_heap_parts (bz:bool) (hp:term) (a4:thm) (iflv:term) (nbit:thm)
    (kxl:thm) (feq:int -> int -> thm) : thm * thm * thm list =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  rrt_ok_stage_c ();
  let g1 = `s2n_rio_gf (g:tls_ghost) m` in
  (* the facts F1 to F3 of the antecedent of the lemma Kx (they also give   *)
  (* the facts of the new block, when the callee allocated one)             *)
  rrt_ok_hs_in ();
  let js = rrt_ok_kx_facts_g bz a4 nbit in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let sc = if bz then EQT_INTRO case else EQF_INTRO case in
  let ph0 = rrt_pq_flatc (REWRITE_RULE [sc] (rrt_rf_get rrt_ph0)) in
  let (fits,bnd,nz) = rrt_fc_room bz in
  let hyps = rrt_pq_flatc
    (if bz then
       MP (n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
              ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5 /\\ \
              val len <= 16384") case
     else
       MP (n "~(bdata = word 0) ==> \
              MEM (bdata,val ball) (live2 h) /\\ val bsize <= val ball /\\ \
              val bdata + val bsize < 2 EXP 64 /\\ 5 <= val bsize /\\ \
              val len <= val bsize") case) in
  (* the values of the blob of buffer_in *)
  let (bdv,bsv,bav,bgv) =
    if bz then (`pb:int64`,`word 16384:int32`,`word 16384:int32`,
                rrt_fc_rd 8 1688 "s'")
    else (`bdata:int64`,`bsize:int32`,`ball:int32`,`bg:byte`) in
  let ph = if bz then (fun i -> el (i+1) ph0) else (fun i -> el i ph0) in
  let b1672 = ph 1 and b1680 = ph 2 and b1684 = ph 3 in
  let b1688 = if bz then REFL bgv else ph 4 in
  let a6 = n "read (memory :> bytes8 (word_add conn (word 1708))) s' = \
              word_or bfl (word 4)" in
  let bflv = `word_or bfl (word 4):byte` in
  let bit k = rrt_pq_prove [("a",eqv "bfl")]
    (rrt_parse (Printf.sprintf
       "bit %d (word_or bfl (word 4)) <=> bit %d (read (memory :> bytes8 \
          (word_add conn (word 1708))) s)" k k))
    (REWRITE_TAC[S2N_RRT_BIT0_OR4; S2N_RRT_BIT1_OR4] THEN ASM_REWRITE_TAC[]) in
  let a37 = n "read (memory :> bytes64 (word_add conn (word 1712))) s' = \
               word_add bd (word off)"
  and a36 = n "read (memory :> bytes32 (word_add conn (word 1720))) s' = \
               word_zx len"
  and a5 = n "read (memory :> bytes32 (word_add conn (word 1724))) s' = \
              word 0" in
  let idv = `word_add (bd:int64) (word (off:num)):int64`
  and isv = `word_zx (len:int16):int32`
  and iav = `word 0:int32` in
  (* the parts at the state before *)
  let shape_s = n "s2n_int_shape conn s" in
  let blobs_s0 = n "s2n_int_blobs conn live h s" in
  let blobs_s =
    if bz then MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                          `h1:H`; `s:armstate`] S2N_RRT_BLOBS_MONO)
                  (CONJ (rrt_rf_th "live_mono") blobs_s0)
    else blobs_s0 in
  let bl_fs = rrt_fc_flat s2n_int_blobs blobs_s0 in
  (* the conditions *)
  let bd_nz0 =
    if bz then rrt_rf_th "c5"
    else case in
  let bs_c = rrt_pq_prove [("c",bd_nz0)]
    (if bz then `(pb:int64) = word 0 ==> (word 16384:int32) = word 0`
     else `(bdata:int64) = word 0 ==> (bsize:int32) = word 0`)
    (ASM_REWRITE_TAC[]) in
  let is_c = rrt_pq_prove [("nz",nz)]
    `(word_add (bd:int64) (word (off:num)):int64) = word 0 ==>
     (word_zx (len:int16):int32) = word 0`
    (ASM_REWRITE_TAC[]) in
  (* the conditions on the blob of buffer_in (BI) and of in (IN) *)
  let bdef = rrt_rf_def "bdata" in
  let bi =
    if bz then
      rrt_pq_prove
        [("c5",rrt_rf_th "c5"); ("mem",rrt_rf_th "mem_pb");
         ("nb",CONJUNCT1 (rrt_rf_th "nb")); ("g",el 5 ph0)]
        (vsubst [bdv,`bd:int64`; bsv,`bs:int32`; bav,`ba:int32`;
                 bgv,`bg:byte`; bflv,`bfl':byte`; hp,`h':H`] rrt_fl_bi)
        (REWRITE_TAC[rrs_val16384; LE_REFL] THEN ASM_REWRITE_TAC[] THEN
         CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[])
    else begin
      let case' = REWRITE_RULE [bdef] case in
      let blf = rrt_fc_flat s2n_int_blobs blobs_s0 in
      let mem_h = CONJUNCT1 (REWRITE_RULE [eqv "live2"; S2N_HSEE_CARVES_LIVE]
                               (el 0 hyps)) in
      let imp_with k = find (fun th -> is_imp(concl th) &&
        aconv (lhand(concl th)) (concl case') &&
        can (find_term (fun u -> u = k)) (concl th)) blf in
      let bg_bit = REWRITE_RULE [SYM (rrt_rf_def "bg")]
                     (MP (imp_with `1688`) case') in
      let big = REWRITE_RULE [SYM (rrt_rf_def "bsize")]
                  (MP (imp_with `16384`) case') in
      rrt_pq_prove
        [("c",case); ("mem",mem_h); ("a",el 1 hyps); ("b",el 2 hyps);
         ("g",bg_bit); ("big",big)]
        (vsubst [bdv,`bd:int64`; bsv,`bs:int32`; bav,`ba:int32`;
                 bgv,`bg:byte`; bflv,`bfl':byte`; hp,`h':H`] rrt_fl_bi)
        (ASM_REWRITE_TAC[])
    end in
  let vadd = MP (SPECL [`bd:int64`; `off:num`] S2N_RRT_VAL_ADD)
    (rrt_pq_prove [("b",bnd); ("f",fits)] (rrt_parse "val bd + off < 2 EXP 64")
       ASM_ARITH_TAC) in
  let in_c = rrt_pq_prove
    [("v",vadd); ("z",SPEC `len:int16` S2N_RRT_VAL_ZX16); ("b",bnd);
     ("f",fits); ("n",nbit)]
    (vsubst [idv,`id:int64`; isv,`is:int32`; iav,`ia:int32`;
             iflv,`ifl:byte`; hp,`h':H`] rrt_fl_in)
    (ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) in
  let vals_b = [b1672; b1680; b1684; b1688; a6; bit 0; bit 1] in
  let vals_i = [a37; a36; a5; a4] in
  let (shape',blobs') =
    rrt_fc_parts hp feq
      bdv bsv bav bgv bflv idv isv iav iflv
      vals_b vals_i [bs_c; is_c] bi in_c shape_s blobs_s in
  (* the owned blocks: the blindness lemma Kx *)
  let kx = rrt_ok_kapply kxl g1 hp
             (fun p -> find (fun th -> aconv (concl th) p) js) in
  (shape',blobs',rrt_pq_flatc kx);;

(* the same, as the part s2n_int_heap of the invariant *)

let rrt_fc_heap_view (bz:bool) (hp:term) (a4:thm) (iflv:term) (nbit:thm)
    (kxl:thm) (feq:int -> int -> thm) : thm =
  let (shape',blobs',kxf) = rrt_fc_heap_parts bz hp a4 iflv nbit kxl feq in
  let g1 = `s2n_rio_gf (g:tls_ghost) m` in
  let ms = mk_comb(`tls_ev_msgs`,
             mk_comb(mk_comb(`APPEND:tls_ev list->tls_ev list->tls_ev list`,
                             mk_comb(`tls_g_tr`,g1)),
                     mk_comb(`tls_g_fl`,g1))) in
  EQ_MP (SYM (SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
      `live:H->(int64#num)list`; hp; ms; `s':armstate`]
      S2N_MP_INT_HEAP_SPLIT))
    (end_itlist CONJ [shape'; blobs'; el 1 kxf]);;

(* the failed outcome of the read (the ghost state s2n_rio_gf g m, the heap  *)
(* hp, the result -1 given by x0) from its parts at the state after the call *)
(* (the environment, the check of the configuration, its relation, the heap  *)
(* of the server and the owned blocks of the stuffers), the error that is    *)
(* not of the blocked type and the step of the machine that fails            *)

let rrt_fc_failed (hp:term) (x0:thm) (env:thm) (cfgok:thm) (cfgrel:thm)
    (srvheap:thm) (int_heap0:thm) (not_blocked:thm) (step_failed:thm)
    : tactic =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let gfs = map snd (filter (fun (nm,_) -> nm = "gf") !rrt_rf_f) in
  let rw = REWRITE_RULE [eqv "inp"; eqv "outp"; eqv "st";
    n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g";
    n "outpf (read (memory :> bytes (io,iol)) s) = tls_g_S g"] in
  let intheap = REWRITE_RULE (gfs @ [APPEND_NIL]) int_heap0 in
  let cfg_s' = CONJUNCT1 (MP
    (n "read X0 s' = word 4294967295 ==> \
        read (memory :> bytes64 (word_add conn (word 8))) s' = cfgp /\\ \
        read (memory :> bytes8 (word_add conn (word 160))) s' = sid0") x0) in
  let a29 = rw (n "inp (read (memory :> bytes (io,iol)) s') = \
                   SUB_LIST (m,LENGTH (inp st) - m) (inp st)")
  and a30 = rw (n "outp (read (memory :> bytes (io,iol)) s') = outp st") in
  EXISTS_TAC `s2n_rio_gf (g:tls_ghost) m` THEN EXISTS_TAC hp THEN
  CONJ_TAC THENL [ACCEPT_TAC x0; ALL_TAC] THEN
  REWRITE_TAC[s2n_rio_rdf] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC (CONJUNCT1 (rrt_rf_th "carved_repr"));
    ACCEPT_TAC (CONJUNCT1 (rrt_rf_th "mem_hp"));
    ACCEPT_TAC env;
    REWRITE_TAC (a29 :: gfs);
    REWRITE_TAC (a30 :: gfs);
    DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [ACCEPT_TAC not_blocked;
      ACCEPT_TAC step_failed;
      ACCEPT_TAC cfgok;
      ACCEPT_TAC cfgrel;
      ACCEPT_TAC srvheap;
      REWRITE_TAC[n "tls_g_fl g = []"; APPEND_NIL] THEN
      ACCEPT_TAC intheap;
      REWRITE_TAC[cfg_s'] THEN
      ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (rrt_rf_th "mem_hp")))]];;
