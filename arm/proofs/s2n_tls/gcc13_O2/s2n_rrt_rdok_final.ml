(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the final assembly of the    *)
(* outcome in which the record is complete and the call succeeds             *)
(* (S2N_RRT_RDOK). The conjuncts of s2n_rio_rdok at the witnesses (the type  *)
(* and the data of the record, plain or unprotected), unfolded, are the      *)
(* parts of the invariant at the state after the call: each is a fact of the *)
(* table (the instances of the blindness lemmas for Kn, Kx, Ka and Kr, the   *)
(* explicit parts of s2n_rrt_rdok_explicit.ml, the bytes of the record in    *)
(* in, the tie and the step of the model, the wire).                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_aead.ml";;

(* the table of the facts of the stages M, R, C and of the heap after the  *)
(* call (bz: the callee allocated the block of buffer_in), the ghost state *)
(* after the record with the witnesses ty d p, the instances Kn and Kx of  *)
(* the blindness lemmas and the facts of the extra premises                *)

let rrt_ok_prefix (bz:bool) (ty:term) (d:term) (p:term) : term * term =
  let hp = if bz then `h1:H` else `h:H` in
  rrt_ok_stage_m (); rrt_ok_stage_m2 (); rrt_ok_stage_r ();
  rrt_ok_stage_r2 (); rrt_ok_stage_c ();
  ignore(rrt_ok_hp bz);
  let g1 = rrt_ok_g1 ty d p `m:num` in
  rrt_ok_g1_facts g1 ty d p `m:num`;
  rrt_rf_put "kn"
    (rrt_ok_kapply S2N_RRT_KBN20 g1 hp (fun _ -> failwith "no jfn"));
  rrt_rf_put "kx" (rrt_ok_kx bz g1 hp);
  rrt_ok_extra ();
  rrt_ok_ball_ne ();
  (hp,g1);;

(* the conjuncts of the goal from facts (by aconv), special for the others *)

let rec rrt_ok_asm (facts:thm list) (special:term -> thm) (w:term) : thm =
  if is_conj w then
    CONJ (rrt_ok_asm facts special (lhand w))
         (rrt_ok_asm facts special (rand w))
  else
    try find (fun th -> aconv (concl th) w) facts
    with Failure _ -> special w;;

(* the facts as a flat list of conjuncts, normalized by the rewrites nr *)

let rrt_ok_norm (nr:thm list) (ths:thm list) : thm list =
  flat (map (fun th -> rrt_pq_flatc (REWRITE_RULE nr th)) ths);;

(* the count of the bytes read: wire_bytes_in is that of the records read *)

let rrt_ok_wb (g1:term) : thm =
  let n x = rrt_rf_gets x in
  let ks = rrt_ok_k_entry () in
  let wbk = REWRITE_RULE [s2n_rio_misc_wb]
              (rrt_rf_pick "s2n_rio_misc_wb" ks) in
  let a19 = REWRITE_RULE [rrt_rf_eqv "wb"]
    (n "read (memory :> bytes64 (word_add conn (word 2096))) s' = \
        word_add wb (word m)") in
  let wbs = lhand(concl wbk) in
  let rd = rand(lhand(concl wbk)) in
  ignore wbs;
  let th = MP (SPECL [rd; `LENGTH (tls_g_R g)`; `m:num`] S2N_RRT_WB_ADD) wbk in
  let len_sub = rrt_pq_prove [("m",rrt_rf_th "m_le")]
    (rrt_parse "LENGTH (SUB_LIST (0,m) (tls_g_inp g)) = m")
    (REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC) in
  let g1f = map snd (filter (fun (nm,_) -> nm = "g1") !rrt_rf_f) in
  let goal = list_mk_comb(`s2n_rio_misc_wb`,
                          [`conn:int64`; g1; `s':armstate`]) in
  rrt_pq_prove ([("a",a19); ("t",th); ("l",len_sub)] @
                map (fun th -> ("g",th)) g1f) goal
    (REWRITE_TAC (s2n_rio_misc_wb :: LENGTH_APPEND :: g1f) THEN
     ASM_REWRITE_TAC[]);;

(* the facts of the plain record that the assembly needs: the open         *)
(* relation of the null cipher, the plaintext, the fields of the callee's  *)
(* post for it                                                             *)

let rrt_ok_plain_posts (case:thm) : thm list =
  let opf = rrt_ok_open_facts true case in
  let t23 = el 0 opf and ptd = el 2 opf in
  let a0 = snd(find (fun (_,th) -> rrt_pq_has_const "tls_unpad" (concl th) &&
                                   is_cond(concl th)) !rrt_rf_asl) in
  let not_cond = rrt_pq_prove [("a",t23)]
    (rrt_parse "~(apv = word 34 /\\ t = word 23)") (ASM_REWRITE_TAC[]) in
  rrt_pq_flatc (REWRITE_RULE [EQF_INTRO not_cond; COND_CLAUSES; ptd] a0);;

(* the wire part for the plain record, from the assumption acc *)

let rrt_ok_wire_plain (acc:thm) (opf:thm list) : thm =
  let n x = rrt_rf_gets x in
  let accu = REWRITE_RULE [s2n_rio_acc] acc in
  let ne21_22 = EQT_ELIM(WORD_REDUCE_CONV `~(word 21:byte = word 22)`) in
  let ne21_20 = EQT_ELIM(WORD_REDUCE_CONV `~(word 21:byte = word 20)`) in
  let sh_prem = rrt_pq_prove
    [("a",accu); ("b",ne21_22); ("c",ne21_20)]
    (rrt_parse "t = word 21 ==> tls_sent_sh (tls_ev_msgs (tls_g_tr g))")
    (DISCH_TAC THEN ASM_MESON_TAC[]) in
  let lenle = el 1 opf in
  let ct_len = rrt_rf_th "ct_len" in
  let rec_ok = rrt_pq_prove
    [("a",accu); ("r",SYM (rrt_rf_th "rec_eq")); ("l",ct_len); ("o",lenle)]
    (rrt_parse "s2n_rrt_rec_ok P (tls_ms_suite (tls_ev_msgs (tls_g_tr g))) \
      (tls_g_ss g) (tls_sh_prefix (tls_ev_msgs (tls_g_tr g))) \
      (LENGTH (FILTER tls_rec_prot (tls_g_ri g))) t \
      (SUB_LIST (5,val len) (APPEND hb (APPEND ub (inp st)))) F \
      (APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g)))")
    (REWRITE_TAC[s2n_rrt_rec_ok; COND_CLAUSES] THEN CONJ_TAC THENL
      [ASM_MESON_TAC[];
       EXISTS_TAC `v:int16` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]) in
  MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `t:byte`;
             rrt_parse "SUB_LIST (5,val len) (APPEND hb (APPEND ub (inp st)))";
             `F`; `m:num`] S2N_RRT_WIRE_OK)
    (end_itlist CONJ
      [n "tls_inv_abs P cfg g"; n "tls_g_fl g = []"; rec_ok;
       EQT_ELIM(REWRITE_CONV[] `F ==> tls_sent_sh (tls_ev_msgs (tls_g_tr g))`);
       sh_prem]);;

(* the final theorem, from the facts of the case: bz (the heap), the ghost  *)
(* state g1 at the witnesses ty d p, the facts of the post of the callee     *)
(* about the record in `in` (the type byte at rt, the read cursor 0, the    *)
(* write cursor, the bytes), the arithmetic facts, the instances of the      *)
(* blindness lemmas, the tie and the wire                                    *)

let rrt_ok_gen (bz:bool) (w:term) (hp:term) (g1:term) (ty:term) (d:term)
               (p:term) (post:thm list) (wle:thm) (lenle:thm) (lenlt:thm)
               (kam':thm) (kr:thm) (tie:thm) (nop:thm)
               (wire_fn:thm -> thm) : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let g1f = map snd (filter (fun (nm,_) -> nm = "g1") !rrt_rf_f) in
  let nr = g1f @ [APPEND_NIL] in
  let kn = rrt_rf_th "kn" and kx = rrt_rf_th "kx" in
  let knf = rrt_pq_flatc (REWRITE_RULE [s2n_rio_Kn] kn) in
  let [rtq; f1736; f1740; fbl] = post in
  let ex = rrt_ok_explicit bz d f1736 f1740 wle lenle in
  let inp_tie = REWRITE_RULE [eqv "inp"; eqv "st";
    n "inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g"]
    (n "inp (read (memory :> bytes(io,iol)) s') = \
        SUB_LIST (m,LENGTH (inp st) - m) (inp st)") in
  let out_tie = REWRITE_RULE [eqv "outp"; eqv "st";
    n "outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g"]
    (n "outp (read (memory :> bytes(io,iol)) s') = outp st") in
  let hbg = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
                  S2N_RRT_HB_G)
              (CONJ (n "tls_inv_abs P cfg g") (n "tls_g_fl g = []")) in
  let m_pos = rrt_pq_prove [("a",rrt_rf_th "m_pos")] (rrt_parse "0 < m")
    ASM_ARITH_TAC in
  let ssl2 = REWRITE_RULE [eqv "ssl2"]
               (n "read (memory :> bytes32 ssl2) s' = word 0") in
  let rtb = REWRITE_RULE [eqv "rt"] rtq in
  let tot5 = rrt_rf_th "tot5" in
  let bufin = rrt_pq_prove
    [("a",n "read (memory :> bytes32 (word_add conn (word 1696))) s' = \
             word (off + val len)");
     ("b",n "read (memory :> bytes32 (word_add conn (word 1700))) s' = \
             word (off + (val hwc + ucnt + m) - 5)"); ("t",tot5)]
    (rrt_parse "s2n_drv_buf_in conn s'")
    (REWRITE_TAC[s2n_drv_buf_in] THEN
     ASM_REWRITE_TAC[ARITH_RULE `(5 + (a:num)) - 5 = a`]) in
  let nbit = rrt_pq_prove
    [("a",n "read (memory :> bytes8 (word_add conn (word 1748))) s' = word 4")]
    (rrt_parse "~bit 0 (read (memory :> bytes8 (word_add conn \
                  (word 1748))) s')")
    (ASM_REWRITE_TAC[S2N_RRT_NBIT0_4]) in
  let inreco = MP (SPECL [`conn:int64`; `s':armstate`; `tls_g_ri g`; ty;
                          d; p; `bd:int64`; `off:num`] S2N_RRT_INRECO)
    (end_itlist CONJ
      [n "read (memory :> bytes32 (word_add conn (word 1660))) s' = word 5";
       n "read (memory :> bytes64 (word_add conn (word 1712))) s' = \
          word_add bd (word off)"; f1736; f1740; lenlt; fbl; nbit]) in
  let atm = MP (SPEC (mk_comb(mk_comb(`APPEND:byte list->byte list->byte list`,
                      `tls_g_rest g`), `SUB_LIST (0,m) (tls_g_inp g)`))
                 S2N_RRT_ATMOST_COMPLETE)
    (rrt_pq_prove [("a",rrt_rf_th "r5_len"); ("b",rrt_rf_th "r5_num")]
      (rrt_parse "LENGTH (APPEND (tls_g_rest g) \
                    (SUB_LIST (0,m) (tls_g_inp g))) \
                  = 5 + tls_num [EL 3 (APPEND (tls_g_rest g) \
                       (SUB_LIST (0,m) (tls_g_inp g))); \
                       EL 4 (APPEND (tls_g_rest g) \
                       (SUB_LIST (0,m) (tls_g_inp g)))]")
      (ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[])) in
  let step = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`;
                        `fair_w:bool`; `g:tls_ghost`; `m:num`]
                   S2N_RRT_STEP_FAILED_G)
    (end_itlist CONJ
       [n "tls_srv_reads P cfg g"; n "tls_inv_abs P cfg g";
        n "tls_g_S g = tls_g_wire P g"; rrt_rf_th "m_le"; atm]) in
  let ms' = mk_comb(`tls_ev_msgs`,
              mk_comb(mk_comb(`APPEND:tls_ev list->tls_ev list->tls_ev list`,
                              mk_comb(`tls_g_tr`,g1)),
                      mk_comb(`tls_g_fl`,g1))) in
  let kxf = rrt_pq_flatc kx in
  let int_heap = EQ_MP (SYM (SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
      `live:H->(int64#num)list`; hp; ms'; `s':armstate`]
      S2N_MP_INT_HEAP_SPLIT))
    (end_itlist CONJ [el 0 ex; el 1 ex; el 1 kxf]) in
  let wb = rrt_ok_wb g1 in
  (* D1b-xv: the third part of s2n_int_misc, s2n_int_noprot, at the ghost    *)
  (* state with the record read: from that of the entry state and the        *)
  (* premise nop (tls_nfin = 0 ==> ~p)                                       *)
  let noprot_old = find (rrt_rf_is_app "s2n_int_noprot") (rrt_ok_k_entry ()) in
  let noprot = MP (SPECL [`g:tls_ghost`; ty; d; p; `m:num`]
                     S2N_RRT_OX_NOPROT_G1) (CONJ noprot_old nop) in
  let misc = EQ_MP (SYM (SPECL [`conn:int64`; g1; `s':armstate`]
                           S2N_RIO_MISC_SPLIT))
    (CONJ wb (CONJ (find (rrt_rf_is_app "s2n_rio_misc_rest") knf) noprot)) in
  let g1flds = rrt_pq_flatc (SPECL [`g:tls_ghost`; ty; d; p; `m:num`]
                               S2N_RRT_G1_FIELDS) in
  let recx = MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; hp; g1;
                        `s':armstate`] S2N_RIO_RECX_OF_PARTS)
    (end_itlist CONJ [el 0 ex; el 1 ex; misc; el 2 g1flds]) in
  let facts0 = knf @ kxf @ rrt_pq_flatc kam' @ [kr] @ ex @
               [wb; noprot; hbg; inp_tie; out_tie; m_pos; ssl2; rtb; bufin;
                inreco; tie; step; int_heap; misc; recx;
                CONJUNCT1 (rrt_rf_th "carved_repr");
                CONJUNCT1 (rrt_rf_th "mem_hp"); rrt_rf_th "m_le"; f1736] in
  let facts = rrt_ok_norm nr facts0 in
  let special t =
    Printf.printf "UNMATCHED: %s\n%!" (string_of_term t);
    failwith "unmatched" in
  let rec go (w:term) : thm =
    if is_conj w then CONJ (go (lhand w)) (go (rand w))
    else if is_imp w then begin
      let acc = lhand w in
      let a = ASSUME acc in
      let wire = wire_fn a in
      DISCH acc (rrt_ok_asm (wire :: facts) special (rand w))
    end
    else (try find (fun th -> aconv (concl th) w) facts
          with Failure _ -> special w) in
  go w;;

(* the plain record, in the case bz of the heap *)

let rrt_ok_plain_thm (bz:bool) (w:term) : thm =
  let n x = rrt_rf_gets x in
  let case = n "c = word (pc + 1017784)" in
  let opf = rrt_ok_open_facts true case in
  let d = rrt_parse "SUB_LIST (5,val len) (APPEND hb (APPEND ub (inp st)))" in
  let ty = `t:byte` and p = `F` in
  let (hp,g1) = rrt_ok_prefix bz ty d p in
  let kam = rrt_ok_kam_plain g1 hp case in
  let macat = rrt_ok_macat_plain kam case in
  let kr = rrt_ok_kr_plain g1 hp case in
  let kam' = CONJ (CONJ (CONJUNCT1 kam) (CONJUNCT1 (CONJUNCT2 kam)))
                  (CONJ (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 kam)))
                        (MP (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 kam))) macat)) in
  let a0f = rrt_ok_plain_posts case in
  let lenle = el 1 opf in
  let wle = rrt_pq_prove [("a",rrt_rf_th "ct_len")]
    (rrt_parse "LENGTH (SUB_LIST (5,val len) \
                  (APPEND hb (APPEND ub (inp st)))) <= val len")
    (ASM_REWRITE_TAC[LE_REFL]) in
  let lenlt = rrt_pq_prove [("a",rrt_rf_th "ct_len")]
    (rrt_parse "LENGTH (SUB_LIST (5,val len) \
                  (APPEND hb (APPEND ub (inp st)))) < 2 EXP 32")
    (ASM_REWRITE_TAC[] THEN
     MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN
     REWRITE_TAC[DIMINDEX_16] THEN ARITH_TAC) in
  let tie = rrt_pq_prove [("r",rrt_rf_th "rec_eq")]
    (rrt_parse "s2n_rio_tie P g t \
      (SUB_LIST (5,val len) (APPEND hb (APPEND ub (inp st)))) F m")
    (REWRITE_TAC[s2n_rio_tie] THEN EXISTS_TAC `v:int16` THEN
     ASM_REWRITE_TAC[]) in
  let nop = rrt_pq_prove []
    (rrt_parse "tls_nfin (tls_ev_msgs (tls_g_tr g)) = 0 ==> ~F")
    (REWRITE_TAC[]) in
  rrt_ok_gen bz w hp g1 ty d p
    [el 1 a0f; el 2 a0f; el 3 a0f; el 4 a0f] wle lenle lenlt kam' kr tie nop
    (fun acc -> rrt_ok_wire_plain acc opf);;

(* the wire part for the protected record *)

let rrt_ok_wire_aead (acc:thm) (unprot:thm) : thm =
  let n x = rrt_rf_gets x in
  let accu = REWRITE_RULE [s2n_rio_acc] acc in
  let sh = rrt_rf_th "sent_sh" in
  let unprot' = REWRITE_RULE [GSYM S2N_RRT_NPROT_FILTER] unprot in
  let rec_ok = rrt_pq_prove [("a",accu); ("u",unprot')]
    (rrt_parse "s2n_rrt_rec_ok P (tls_ms_suite (tls_ev_msgs (tls_g_tr g))) \
      (tls_g_ss g) (tls_sh_prefix (tls_ev_msgs (tls_g_tr g))) \
      (LENGTH (FILTER tls_rec_prot (tls_g_ri g))) ty0 cn T \
      (APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g)))")
    (REWRITE_TAC[s2n_rrt_rec_ok; COND_CLAUSES] THEN CONJ_TAC THENL
      [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]) in
  MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `ty0:byte`;
             `cn:byte list`; `T`; `m:num`] S2N_RRT_WIRE_OK)
    (end_itlist CONJ
      [n "tls_inv_abs P cfg g"; n "tls_g_fl g = []"; rec_ok;
       DISCH `T` sh; DISCH `(ty0:byte) = word 21` sh]);;

(* the protected record, in the case bz of the heap; the inner type ty0,   *)
(* the content cn and the padding np of the plaintext are chosen           *)

let rrt_ok_aead_thm (bz:bool) (w:term) : thm =
  let n x = rrt_rf_gets x in
  let case = n "~(c = word (pc + 1017784))" in
  let opf = rrt_ok_open_facts false case in
  let cn = `cn:byte list` and ty0 = `ty0:byte` and p = `T` in
  let (hp,g1) = rrt_ok_prefix bz ty0 cn p in
  rrt_ok_stage_p case; rrt_ok_stage_p2 case; rrt_ok_stage_p3 case;
  rrt_ok_stage_p4 case; rrt_ok_stage_p5 case; rrt_ok_stage_p6 case;
  let (kam,fs) = rrt_ok_kam_aead g1 hp case in
  let macat = rrt_ok_macat_aead kam fs in
  let kr = rrt_ok_kr_aead g1 hp in
  let kam' = CONJ (CONJ (CONJUNCT1 kam) (CONJUNCT1 (CONJUNCT2 kam)))
                  (CONJ (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 kam)))
                        (MP (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 kam))) macat)) in
  let unpad_eq = n "tls_unpad 0 (REVERSE (pt:byte list)) = \
                    SOME ((cn:byte list),(ty0:byte),(np:num))" in
  let lencn = n "~(2 EXP 14 < LENGTH (cn:byte list))" in
  let rtq = n "read (memory :> bytes8 rt) s' = (ty0:byte)" in
  let f1736 = n "read (memory :> bytes32 (word_add conn (word 1736))) s' = \
                 word 0" in
  let f1740 = n "read (memory :> bytes32 (word_add conn (word 1740))) s' = \
                 word (LENGTH (cn:byte list))" in
  let fbl = n "read (memory :> bytelist (word_add bd (word off), \
               LENGTH (cn:byte list))) s' = cn" in
  let lenlt = rrt_pq_prove [("a",lencn)]
    (rrt_parse "LENGTH (cn:byte list) < 2 EXP 32")
    (CONV_TAC NUM_REDUCE_CONV THEN UNDISCH_TAC (concl lencn) THEN
     CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC) in
  let ul = MP (SPECL [`pt:byte list`; cn; ty0; `np:num`] S2N_RRT_UNPAD_LEN)
             unpad_eq in
  let wle = rrt_pq_prove [("u",ul); ("l",el 6 opf)]
    (rrt_parse "LENGTH (cn:byte list) <= val len") ASM_ARITH_TAC in
  let lenle = rrt_pq_prove [("a",el 3 opf)] (rrt_parse "val len <= 17535")
    ASM_ARITH_TAC in
  let tie_p = rrt_ok_tie_p case [unpad_eq] in
  let unprot = rrt_ok_unprotect tie_p cn ty0 in
  let tie = rrt_pq_prove [("u",unprot)]
    (rrt_parse "s2n_rio_tie P g ty0 cn T m")
    (REWRITE_TAC[s2n_rio_tie] THEN ASM_REWRITE_TAC[]) in
  (* a protected record: the cipher is not the null cipher, so a Finished   *)
  (* message is in the trace (S2N_RRT_OK_NOPROT)                             *)
  let nop = rrt_pq_prove [("x5",rrt_rf_th "x5"); ("c",case)]
    (rrt_parse "tls_nfin (tls_ev_msgs (tls_g_tr g)) = 0 ==> ~T")
    (ASM_MESON_TAC[]) in
  rrt_ok_gen bz w hp g1 ty0 cn p [rtq; f1736; f1740; fbl] wle lenle lenlt
    kam' kr tie nop (fun acc -> rrt_ok_wire_aead acc unprot);;
