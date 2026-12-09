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
(*  the blobs. prem is the premise of the partition.                         *)

let rrt_fc_parts (hp:term) (flags:(int*int*bool) list) (prem:thm)
    (bdv:term) (bsv:term) (bav:term) (bgv:term) (bflv:term)
    (idv:term) (isv:term) (iav:term) (iflv:term)
    (vals_b:thm list) (vals_i:thm list) (c_shape:thm list)
    (bi:thm) (in_c:thm) (shape_s:thm) (blobs_s:thm) : thm * thm =
  let feq k bits = PROVE_HYP prem (rrs_bh_field_eq flags k bits) in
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
