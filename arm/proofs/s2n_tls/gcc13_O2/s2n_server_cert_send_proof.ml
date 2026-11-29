(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_cert_send_spec.ml.                     *)
(*                                                                           *)
(* The proof splits on the NULL test of the chain and key, on the version    *)
(* (with t34 the test for TLS 1.3, abbreviated so that val av is not         *)
(* rewritten to 34), on the room for the byte of the context, and on the     *)
(* cases of the postcondition of s2n_send_cert_chain, before the simulation. *)
(* The data of the chain, of the list of the leaf and of the table of        *)
(* extension ids, which the simulation does not carry over the stores, are   *)
(* carried as predicates of the state with lemmas that the frame of the code *)
(* before the call preserves them; the bytes of the connection at the call   *)
(* (whose handshake.io has the new cursors after the context) are joined     *)
(* again from its parts outside the cursors. The helpers are copies, with    *)
(* the prefix S2N_SCS_, of those of s2n_send_cert_chain_proof.ml.            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_cert_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SCS_EXEC = S2N_TLS_GCC13_O2_EXEC
  ["s2n_server_cert_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Parts of byte regions, the fields of a stuffer, the bytes of the          *)
(* connection with the fields of the stuffer handshake.io, and bytes written *)
(* after a prefix (as in s2n_send_cert_chain_proof.ml).                      *)
(* ------------------------------------------------------------------------- *)

let S2N_SCS_READ_PART = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_extension_send_bytes_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_SCS_VAL_BYTES = prove
 (`(!(a:int64) s. val(read (memory :> bytes32 a) s) =
                  read (memory :> bytes(a,4)) s) /\
   (!(a:int64) s. val(read (memory :> bytes8 a) s) =
                  read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; BYTES8_WBYTES;
              VAL_READ_WBYTES; DIMINDEX_32; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SCS_FIELDS9 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,9)) s =
     val(read (memory :> bytes32 a) s) +
     2 EXP 32 * val(read (memory :> bytes32(word_add a (word 4))) s) +
     2 EXP 64 * val(read (memory :> bytes8(word_add a (word 8))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_SCS_VAL_BYTES] THEN
  REWRITE_TAC[ARITH_RULE `9 = 4 + 4 + 1`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let S2N_SCS_PCADD_CONV tm =
  match tm with
    Comb(Comb(Const("+",_),Var("pc",_)),e) when not(is_numeral e) &&
       frees e = [] -> RAND_CONV NUM_REDUCE_CONV tm
  | _ -> failwith "S2N_SCS_PCADD_CONV";;

let S2N_SCS_APPEND = prove
 (`!m (a:int64) n s.
     read (memory :> bytelist(a,m + n)) s =
     APPEND (read (memory :> bytelist(a,m)) s)
            (read (memory :> bytelist(word_add a (word m),n)) s)`,
  INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; READ_COMPONENT_COMPOSE; bytelist_clauses;
              APPEND; WORD_ADD_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[CONS_11; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD1; ADD_SYM]);;

let S2N_SCS_PREFIX = prove
 (`!(bdata:int64) w0 pre l s.
     read (memory :> bytelist(word_add bdata (word w0),LENGTH pre)) s =
     pre /\
     read (memory :> bytelist(word_add bdata (word(w0 + LENGTH pre)),
                              LENGTH l)) s = l
     ==> read (memory :> bytelist(word_add bdata (word w0),
                                  LENGTH pre + LENGTH l)) s =
         APPEND pre l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_SCS_APPEND] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_SCS_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_SCS_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_SCS_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_extension_send_bytes_gcc13_O2 y p (k + m) =
     s2n_extension_send_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_extension_send_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; LEFT_ADD_DISTRIB;
              EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_SCS_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_extension_send_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_extension_send_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1;
           MOD_LT]);;

let S2N_SCS_PUT_BOUND = prove
 (`!x k l v n.
     x < 2 EXP (8 * n) /\ k + l <= n
     ==> s2n_extension_send_put_gcc13_O2 x k l v < 2 EXP (8 * n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `2 EXP (8 * n) = 2 EXP (8 * (k + l)) * 2 EXP (8 * (n - (k + l)))`
  (fun th -> SUBST1_TAC th THEN
             UNDISCH_TAC `x < 2 EXP (8 * n)` THEN SUBST1_TAC th) THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`; `x:num`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`;
                `s2n_extension_send_put_gcc13_O2 x k l v`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ; S2N_EXTENSION_SEND_PUT_PARTS] THEN
  MESON_TAC[]);;

let S2N_SCS_PUT_PUT = prove
 (`!x k l v w.
     s2n_extension_send_put_gcc13_O2 (s2n_extension_send_put_gcc13_O2 x k l v)
      k l w =
     s2n_extension_send_put_gcc13_O2 x k l w`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [s2n_extension_send_put_gcc13_O2] THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_PUT_PARTS] THEN
  REWRITE_TAC[s2n_extension_send_put_gcc13_O2]);;

let S2N_SCS_FIELDS_BOUND = prove
 (`!(w:int32) (h:int32) (f:byte).
     val w + 2 EXP 32 * val h + 2 EXP 64 * val f < 2 EXP (8 * 9)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND))
   [`w:int32`; `h:int32`; `f:byte`] THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let S2N_SCS_CONN_JOIN = prove
 (`!(conn:int64) y s.
     y < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,1900)) s =
     s2n_extension_send_bytes_gcc13_O2 y 0 1900 /\
     read (memory :> bytes(word_add conn (word 1900),9)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1900 9 /\
     read (memory :> bytes(word_add conn (word 1909),2371)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1909 2371
     ==> read (memory :> bytes(conn,4280)) s = y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
   [GSYM(MATCH_MP S2N_SCS_BYTES_ALL th)]) THEN
  REWRITE_TAC[ARITH_RULE `4280 = 1900 + 9 + 2371`] THEN
  REWRITE_TAC[S2N_SCS_BYTES_SPLIT] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_SCS_IO_REJOIN = prove
 (`!(conn:int64) out cc (wc:int32) (hwm:int32) (fl:byte) (w':int32)
    (h':int32) s.
     word_add conn (word 1872) = out /\
     s2n_extension_send_io_gcc13_O2 T cc wc hwm fl < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,1900)) s =
     s2n_extension_send_bytes_gcc13_O2
      (s2n_extension_send_io_gcc13_O2 T cc wc hwm fl) 0 1900 /\
     read (memory :> bytes(word_add conn (word 1909),2371)) s =
     s2n_extension_send_bytes_gcc13_O2
      (s2n_extension_send_io_gcc13_O2 T cc wc hwm fl) 1909 2371 /\
     read (memory :> bytes32(word_add out (word 28))) s = w' /\
     read (memory :> bytes32(word_add out (word 32))) s = h' /\
     read (memory :> bytes8(word_add out (word 36))) s = fl
     ==> read (memory :> bytes(conn,4280)) s =
         s2n_extension_send_io_gcc13_O2 T cc w' h' fl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `out:int64`)) THEN
  SUBGOAL_THEN
   `s2n_extension_send_io_gcc13_O2 T cc w' h' fl =
    s2n_extension_send_put_gcc13_O2
     (s2n_extension_send_io_gcc13_O2 T cc wc hwm fl) 1900 9
     (val(w':int32) + 2 EXP 32 * val(h':int32) + 2 EXP 64 * val(fl:byte))`
  SUBST1_TAC THENL
   [REWRITE_TAC[s2n_extension_send_io_gcc13_O2; S2N_SCS_PUT_PUT] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC S2N_SCS_CONN_JOIN THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_SCS_PUT_BOUND THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ASM_SIMP_TAC[S2N_EXTENSION_SEND_PUT_BYTES; ARITH_RULE `0 + 1900 <= 1900`];
    REWRITE_TAC[S2N_EXTENSION_SEND_PUT_BYTES] THEN
    REWRITE_TAC[S2N_SCS_FIELDS9] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV
      NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
    REWRITE_TAC[S2N_SCS_FIELDS_BOUND];
    ASM_SIMP_TAC[S2N_EXTENSION_SEND_PUT_BYTES;
                 ARITH_RULE `1900 + 9 <= 1909`]]);;

(* ------------------------------------------------------------------------- *)
(* The frame of the code before the call of s2n_send_cert_chain (the frame   *)
(* of the function, s2n_stuffer_write_uint8 writing the byte of the context  *)
(* and the cursors of handshake.io), and the data that the callee reads as   *)
(* predicates of the state that it preserves.                                *)
(* ------------------------------------------------------------------------- *)

let s2n_scs_frame_gcc13_O2 = new_definition
 `s2n_scs_frame_gcc13_O2 (stackpointer:int64) (bdata:int64) (bsize:int32)
                         (wc:int32) (conn:int64) (tlsb:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 528),528);
              memory :> bytes(word_add bdata (word(val wc)),
                              val bsize - val wc);
              memory :> bytes(word_add conn (word 1900),8);
              memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_SCS_FRAME_EXPAND_TAC =
  REWRITE_TAC[s2n_scs_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM);;

let S2N_SCS_CHAIN_PRESERVED = prove
 (`!stackpointer bdata bsize wc conn tlsb cdata l link.
     val wc <= val bsize /\
     ALL (nonoverlapping (link,8))
      [word_sub stackpointer (word 528),528; bdata,val bsize;
       conn,4280; tlsb,36] /\
     ALL (\(p,c). ALL (nonoverlapping (p,112))
                   [word_sub stackpointer (word 528),528; bdata,val bsize;
                    conn,4280; tlsb,36] /\
                  ALL (nonoverlapping (cdata p,LENGTH c))
                   [word_sub stackpointer (word 528),528; bdata,val bsize;
                    conn,4280; tlsb,36]) l
     ==> !s s'. s2n_scc_chain_gcc13_O2 cdata link l s /\
                s2n_scs_frame_gcc13_O2 stackpointer bdata bsize wc conn tlsb
                 s s'
                ==> s2n_scc_chain_gcc13_O2 cdata link l s'`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`link:int64`,`link:int64`) THEN
  SPEC_TAC(`l:(int64#byte list)list`,`l:(int64#byte list)list`) THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ALL; s2n_scc_chain_gcc13_O2] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
    S2N_SCS_FRAME_EXPAND_TAC THEN
    S2N_SCS_READ_FRAME_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`; `link:int64`] THEN
  REWRITE_TAC[ALL; s2n_scc_chain_gcc13_O2] THEN STRIP_TAC THEN
  ABBREV_TAC `dp = (cdata:int64->int64) p` THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `word_add p (word 104):int64` o
    check (is_forall o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "s2n_scs_frame_gcc13_O2")) (concl th))) THEN
  S2N_SCS_FRAME_EXPAND_TAC THEN
  REPEAT CONJ_TAC THEN S2N_SCS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]);;

let s2n_scs_ct_gcc13_O2 = new_definition
 `s2n_scs_ct_gcc13_O2 (pc:num) (arr:int64) (n:num) (tys:num->int64)
     (iana:num->int16) (resp:num->byte) (minv:num->int16)
     (sendf:num->int64) (shouldf:num->int64) (s:armstate) <=>
    (!j. j < n
         ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s =
             tys j /\
             read (memory :> bytes16(tys j)) s = iana j /\
             read (memory :> bytes8(word_add (tys j)
                    (word s2n_extension_type__is_response))) s = resp j /\
             read (memory :> bytes16(word_add (tys j)
                    (word s2n_extension_type__minimum_version))) s = minv j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__send))) s = sendf j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__should_send))) s = shouldf j) /\
    (!i. i < 60
         ==> read (memory :> bytes8
                    (word(pc + data_s2n_extension_ianas_to_ids + i))) s =
             word(s2n_extension_id_gcc13_O2(word i)))`;;

let S2N_SCS_CT_PRESERVED = prove
 (`!pc arr n tys iana resp minv sendf shouldf stackpointer bdata bsize wc
    conn tlsb.
     val wc <= val bsize /\
     ALL (nonoverlapping (word(pc + libs2n_data),libs2n_data_size))
      [word_sub stackpointer (word 528),528; bdata,val bsize; conn,4280;
       tlsb,36] /\
     ALL (nonoverlapping (arr,8 * n))
      [word_sub stackpointer (word 528),528; bdata,val bsize; conn,4280;
       tlsb,36] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 528),528; bdata,val bsize;
                conn,4280; tlsb,36])
     ==> !s s'. s2n_scs_ct_gcc13_O2 pc arr n tys iana resp minv sendf shouldf
                 s /\
                s2n_scs_frame_gcc13_O2 stackpointer bdata bsize wc conn tlsb
                 s s'
                ==> s2n_scs_ct_gcc13_O2 pc arr n tys iana resp minv sendf
                     shouldf s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  CONV_TAC(DEPTH_CONV S2N_SCS_PCADD_CONV) THEN
  S2N_SCS_FRAME_EXPAND_TAC THEN
  REWRITE_TAC[s2n_scs_ct_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV S2N_SCS_PCADD_CONV) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `ty = (tys:num->int64) j` THEN
    REPEAT CONJ_TAC THEN S2N_SCS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "s2n_extension_id_gcc13_O2")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    S2N_SCS_READ_FRAME_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The test of the version: the condition EQ after CMP w0, #34 for the byte  *)
(* av zero-extended; and the message for the two forms of the code.          *)
(* ------------------------------------------------------------------------- *)

let S2N_SCS_ZX8 = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 2 EXP 64 = val x /\
                val(x:byte) MOD 2 EXP 32 = val x`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_SCS_EQ34 = prove
 (`!av:byte. val(word_sub (word_zx av:int32) (word 34)) = 0 <=> val av = 34`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32] THEN
  MP_TAC(ISPEC `av:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `val(av:byte) MOD 4294967296 = val av` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]);;

let S2N_SCS_VECTOR1_NIL = prove
 (`tls_vector 1 [] = [word 0]`,
  REWRITE_TAC[tls_vector; tls_uint; LENGTH; APPEND_NIL] THEN
  REWRITE_TAC[num_CONV `1`; bytelist_of_num; REVERSE; APPEND] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SCS_MESSAGE = prove
 (`!(av:byte) es chain.
     s2n_scs_message_gcc13_O2 av es chain =
     APPEND (if val av = 34 then [word 0] else [])
            (tls_vector 3 (s2n_scc_list_gcc13_O2 (33 < val av) es chain))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_scs_message_gcc13_O2] THEN
  ASM_CASES_TAC `val(av:byte) = 34` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[tls_certificate; S2N_SCS_VECTOR1_NIL;
                s2n_scc_list_gcc13_O2] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `33 < val(av:byte)` THEN
  ASM_REWRITE_TAC[APPEND; tls12_certificate; s2n_scc_list_gcc13_O2]);;

(* ------------------------------------------------------------------------- *)
(* Facts about the stack pointer and the stuffer handshake.io.               *)
(* ------------------------------------------------------------------------- *)

let S2N_SCS_SP_LEMMA = prove
 (`!sp:int64. aligned 16 sp /\ 528 <= val sp
              ==> aligned 16 (word_sub sp (word 32)) /\
                  496 <= val(word_sub sp (word 32))`,
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_SUB THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[];
    REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[ARITH_RULE `528 <= n ==> 32 <= n`] THEN ASM_ARITH_TAC]);;

let S2N_SCS_IO_NONZERO = prove
 (`!conn:int64. val conn + 4280 <= 2 EXP 64
                ==> ~(word_add conn (word 1872) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN
   `(val(conn:int64) + 1872) MOD 18446744073709551616 = val conn + 1872`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64`
    THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The cursors and the bytes after the context and the chain.                *)
(* ------------------------------------------------------------------------- *)

let S2N_SCS_CURSOR_34 = prove
 (`!(wc:int32) (l:byte list).
     word_add (word(val wc + 1)) (word(LENGTH l)) =
     word_add wc (word(LENGTH(APPEND [word 0:byte] l)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN
  REWRITE_TAC[ARITH_RULE `SUC 0 + k = 1 + k`; WORD_ADD; WORD_VAL] THEN
  CONV_TAC WORD_RULE);;

let S2N_SCS_HWM_34 = prove
 (`!(wc:int32) (hwm:int32) (l:byte list).
     word(MAX (MAX (val hwm) (val wc + 1)) ((val wc + 1) + LENGTH l)):int32 =
     word(MAX (val hwm) (val wc + LENGTH(APPEND [word 0:byte] l)))`,
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH; MAX] THEN ARITH_TAC);;

let S2N_SCS_BYTES_34 = prove
 (`!(bdata:int64) (wc:int32) (l:byte list) s.
     read (memory :> bytes8(word_add bdata (word(val wc)))) s = word 0 /\
     read (memory :> bytelist(word_add bdata (word(val wc + 1)),LENGTH l)) s =
     l
     ==> read (memory :> bytelist(word_add bdata (word(val wc)),
                                  LENGTH(APPEND [word 0:byte] l))) s =
         APPEND [word 0] l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LENGTH_APPEND] THEN
  MATCH_MP_TAC S2N_SCS_PREFIX THEN
  ASM_REWRITE_TAC[LENGTH; ARITH_RULE `w + SUC 0 = w + 1`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT;
                              READ_ELEMENT]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the paths: the frame of the function, the run to the return,  *)
(* the end of a path, the test of the version, the regions for the lemmas    *)
(* and the callees, the predicates at the current state, and the calls.      *)
(* ------------------------------------------------------------------------- *)

let S2N_SCS_PRESERVE_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20`;;

let S2N_SCS_RUN_TAC =
  let cs = S2N_CALCULATE_STACKTRACE_TAC S2N_SCS_EXEC in
  S2N_RUN_TAC (S2N_SCS_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]);;

(* The end of a path: the frame with the values of the cursors as variables, *)
(* so that the region of the blob can be compared                            *)

let S2N_SCS_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then
      S2N_SCS_ABBREV_VALS_TAC THEN S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL
       [ALL_TAC; S2N_SCS_ABBREV_VALS_TAC THEN S2N_MONOTONE_MAYCHANGE_TAC])
  THEN ASM_REWRITE_TAC[];;

let S2N_SCS_VERSION_TAC =
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SCS_ZX8; S2N_SCS_EQ34];;

(* The regions of the extension types, for a lemma or the callee             *)

let S2N_SCS_TYS_TAC =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `tys:num->int64`)) (concl th) &&
       can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "nonoverlapping")) (concl th) &&
       not(can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "read")) (concl th))
    then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `ty = (tys:num->int64) j` THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;;

(* The regions of the certificates of the chain                              *)

let S2N_SCS_ALL_CHAIN_TAC =
  FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),_),l) -> l = `chain:(int64#byte list)list`
    | _ -> false)) THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  ABBREV_TAC `dp = (cdata:int64->int64) p` THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC];;

let rec S2N_SCS_DISCHARGE_TAC g =
  (REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC;
          NONOVERLAPPING_TAC;
          S2N_SCS_TYS_TAC;
          S2N_SCS_ALL_CHAIN_TAC;
          DISCH_TAC THEN S2N_SCS_DISCHARGE_TAC]) g;;

(* The data of the tables and of the chain at the current state              *)

let S2N_SCS_CT_TM =
  `s2n_scs_ct_gcc13_O2 pc arr n tys iana resp minv sendf shouldf`;;

let S2N_SCS_CT_S0_TAC =
  SUBGOAL_THEN (mk_comb(S2N_SCS_CT_TM,`s0:armstate`)) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_scs_ct_gcc13_O2] THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let S2N_SCS_FRAME_NOW_TAC =
  REWRITE_TAC[s2n_scs_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  S2N_SCS_ABBREV_VALS_TAC THEN S2N_MONOTONE_MAYCHANGE_TAC;;

let S2N_SCS_CT_NOW_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_comb(S2N_SCS_CT_TM,s)) ASSUME_TAC THENL
     [MP_TAC(SPECL [`pc:num`; `arr:int64`; `n:num`; `tys:num->int64`;
        `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
        `sendf:num->int64`; `shouldf:num->int64`; `stackpointer:int64`;
        `bdata:int64`; `bsize:int32`; `wc:int32`; `conn:int64`;
        `tlsb:int64`] S2N_SCS_CT_PRESERVED) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[ALL] THEN S2N_SCS_DISCHARGE_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `s0:armstate` THEN CONJ_TAC
      THENL [FIRST_ASSUM ACCEPT_TAC; S2N_SCS_FRAME_NOW_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_scs_ct_gcc13_O2] o
      check (fun th -> concl th = mk_comb(S2N_SCS_CT_TM,s))));;

let S2N_SCS_CHAIN_NOW_TAC l =
  W(fun (asl,w) ->
    let s = rand w in
    let tm = list_mk_comb(`s2n_scc_chain_gcc13_O2`,
               [`cdata:int64->int64`; `word_add cch (word 8):int64`; l; s]) in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [MP_TAC(SPECL [`stackpointer:int64`; `bdata:int64`; `bsize:int32`;
        `wc:int32`; `conn:int64`; `tlsb:int64`; `cdata:int64->int64`;
        l; `word_add cch (word 8):int64`]
        S2N_SCS_CHAIN_PRESERVED) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[ALL] THEN S2N_SCS_DISCHARGE_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `s0:armstate` THEN CONJ_TAC
      THENL [FIRST_ASSUM ACCEPT_TAC; S2N_SCS_FRAME_NOW_TAC];
      ALL_TAC]);;

(* The call of s2n_send_cert_chain, with the cursors wc0 and hwm0            *)

let S2N_SCS_CHAIN_CALL_TAC =
  let th = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC]
            S2N_SEND_CERT_CHAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  fun l wc0 hwm0 k ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let ilist = map (vsubst[s,`s:armstate`])
     [`conn:int64`; `word_add conn (word 1872):int64`; `chk:int64`; `T`;
      `cch:int64`; l; `cdata:int64->int64`;
      `n:num`; `arr:int64`; `tys:num->int64`; `iana:num->int16`;
      `resp:num->byte`; `minv:num->int16`; `sendf:num->int64`;
      `shouldf:num->int64`; `b:num->bool`; `d:num->byte list`;
      `err:num->num`; `cc:num`; `av:byte`; `rcv:num`; `snt:num`;
      `bdata:int64`; `bsize:int32`; `rc:int32`; wc0; hwm0; `fl:byte`;
      `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
      `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
      `xa:int64`; `xl:num`; `xv:num`] in
    MP_TAC(TWEAK_PC_OFFSET(SPECL ilist th)) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst S2N_SCS_EXEC] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL] THEN S2N_SCS_DISCHARGE_TAC; ALL_TAC] THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC S2N_SCS_EXEC ("s"^string_of_int k) THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
          (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
           (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
           (PRINT_GOAL_TAC THEN FAIL_TAC "S2N_SCS_CHAIN_CALL_TAC")));;

(* The paths of other versions than TLS 1.3                                  *)

let S2N_SCS_N34_PATH_TAC cp l =
  S2N_SCS_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_SCS_CT_S0_TAC THEN
  ARM_STEPS_TAC S2N_SCS_EXEC (1--10) THEN S2N_SCS_VERSION_TAC THEN
  ARM_STEPS_TAC S2N_SCS_EXEC (11--13) THEN S2N_SCS_CT_NOW_TAC THEN
  (if cp then S2N_SCS_CHAIN_NOW_TAC l else ALL_TAC) THEN
  S2N_SCS_CHAIN_CALL_TAC l `wc:int32` `hwm:int32` 14 THEN
  S2N_SCS_RUN_TAC THEN S2N_SCS_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_SCS_ROOM_REWRITE_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_scc_room_gcc13_O2")) (concl th))) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC;;

(* The call of s2n_stuffer_write_uint8 for the byte of the context           *)

let S2N_SCS_UINT8_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (mk_eq(mk_comb(`read (W1 :> bottom_16 :> bottom_8)`,s),
                      `word 0:byte`)) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                    READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_SCS_EXEC,
    S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`word_add conn (word 1872):int64`; `word 0:byte`; `bdata:int64`;
    `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

(* The parts of the connection outside the cursors of handshake.io           *)

let S2N_SCS_PARTS_S0_TAC =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = `read (memory :> bytes(conn,4280)) s0` then
      let p1 = MATCH_MP S2N_SCS_READ_PART
                (CONJ th (ARITH_RULE `0 + 1900 <= 4280`))
      and p2 = MATCH_MP S2N_SCS_READ_PART
                (CONJ th (ARITH_RULE `1909 + 2371 <= 4280`)) in
      let bd = REWRITE_RULE[th; GSYM READ_COMPONENT_COMPOSE]
        (ISPECL [`conn:int64`; `4280`; `read memory (s0:armstate)`]
          READ_BYTES_BOUND) in
      ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] p1) THEN ASSUME_TAC p2 THEN
      ASSUME_TAC bd
    else NO_TAC);;

(* At the call after the context: the write cursor as word(val wc + 1), the  *)
(* bytes of the connection and the values of the cursors                     *)

let S2N_SCS_AFTER_CONTEXT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let wct = list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
                [`memory :> bytes32(word_add conn (word 1900))`; s]) in
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = wct)) THEN
    REWRITE_TAC[WORD_RULE `word_add (wc:int32) (word 1) = word(val wc + 1)`]
    THEN DISCH_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `word_add conn (word 1872):int64`; `cc:num`;
      `wc:int32`; `hwm:int32`; `fl:byte`; `word(val(wc:int32) + 1):int32`;
      `word(MAX (val(hwm:int32)) (val(wc:int32) + 1)):int32`; s]
      S2N_SCS_IO_REJOIN) THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC]) THEN
  SUBGOAL_THEN
   `val(word(val(wc:int32) + 1):int32) = val wc + 1 /\
    val(word(MAX (val(hwm:int32)) (val wc + 1)):int32) =
    MAX (val hwm) (val wc + 1)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN
    REWRITE_TAC[DIMINDEX_32] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(bsize:int32) < 2 EXP 32`;
      `MAX (val(hwm:int32)) (val(wc:int32) + 1) <= val(bsize:int32)`] THEN
    REWRITE_TAC[MAX] THEN ARITH_TAC;
    ALL_TAC];;

(* The paths of TLS 1.3 where the byte of the context fits                   *)

let S2N_SCS_34_PATH_TAC cp l =
  S2N_SCS_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_SCS_CT_S0_TAC THEN S2N_SCS_PARTS_S0_TAC THEN
  ARM_STEPS_TAC S2N_SCS_EXEC (1--10) THEN S2N_SCS_VERSION_TAC THEN
  ARM_STEPS_TAC S2N_SCS_EXEC (11--13) THEN S2N_SCS_UINT8_TAC 14 THEN
  ARM_STEPS_TAC S2N_SCS_EXEC (15--20) THEN
  S2N_SCS_AFTER_CONTEXT_TAC THEN S2N_SCS_CT_NOW_TAC THEN
  (if cp then S2N_SCS_CHAIN_NOW_TAC l else ALL_TAC) THEN
  S2N_SCS_CHAIN_CALL_TAC l `word(val(wc:int32) + 1):int32`
   `word(MAX (val(hwm:int32)) (val(wc:int32) + 1)):int32` 21 THEN
  S2N_SCS_RUN_TAC THEN S2N_SCS_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST [CONV_TAC WORD_RULE;
             REWRITE_TAC[S2N_SCS_CURSOR_34; S2N_SCS_HWM_34] THEN NO_TAC;
             MATCH_MP_TAC S2N_SCS_BYTES_34 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The cases after the test of the chain and key: a NULL chain pointer, an   *)
(* empty chain, an error of s2n_send_cert_chain, a list too long, success;   *)
(* tls13 and w0 are the version test and the write cursor of the callee.     *)
(* ------------------------------------------------------------------------- *)

let S2N_SCS_CASES_TAC path tls13 w0 =
  ASM_CASES_TAC `cch:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path false `chain:(int64#byte list)list`; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(cch:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `chain:(int64#byte list)list = []` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    path true `[]:(int64#byte list)list`;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   (mk_eq(list_mk_comb(`s2n_scc_error_gcc13_O2`,
     [tls13;
      `s2n_scc_list_error_gcc13_O2 iana resp minv b d err av rcv n
        (val(bsize:int32))`;
      `s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n`;
      `val(bsize:int32)`; w0; `chain:(int64#byte list)list`]),
     `NONE:num option`)) THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC; path true `chain:(int64#byte list)list`] THEN
  ASM_CASES_TAC
   (mk_comb(`(<=) (2 EXP 24)`,
     mk_comb(`LENGTH:byte list->num`,
       list_mk_comb(`s2n_scc_list_gcc13_O2`,
        [tls13; `s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n`;
         `chain:(int64#byte list)list`])))) THEN
  ASM_REWRITE_TAC[] THEN path true `chain:(int64#byte list)list`;;

(* ------------------------------------------------------------------------- *)
(* The main theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_CERT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_CERT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `chk:int64`; `cch:int64`;
    `chain:(int64#byte list)list`; `cdata:int64->int64`;
    `n:num`; `arr:int64`; `tys:num->int64`; `iana:num->int16`;
    `resp:num->byte`; `minv:num->int16`; `sendf:num->int64`;
    `shouldf:num->int64`; `b:num->bool`; `d:num->byte list`;
    `err:num->num`; `cc:num`; `av:byte`; `rcv:num`; `snt:num`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if is_comb(concl th) &&
      fst(strip_comb(concl th)) = `tls_get_addr_contract`
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  ABBREV_TAC `t34 <=> val(av:byte) = 34` THEN

  (*** A NULL chain and key ***)

  ASM_CASES_TAC `chk:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SCS_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
    S2N_PCREL_MEMORY_TAC THEN S2N_SCS_RUN_TAC THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(chk:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(chk:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_SCS_SP_LEMMA o
    CONJ (ASSUME `aligned 16 (stackpointer:int64)`) o
    check (fun th -> concl th = `528 <= val(stackpointer:int64)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SCS_IO_NONZERO o
    check (fun th -> concl th = `val(conn:int64) + 4280 <= 2 EXP 64`)) THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `val(hwm:int32)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `t34:bool` THENL
   [ALL_TAC;

    (*** Other versions than TLS 1.3: no context ***)

    ASM_REWRITE_TAC[] THEN REWRITE_TAC[S2N_SCS_MESSAGE] THEN
    ASM_REWRITE_TAC[APPEND; ADD_CLAUSES] THEN S2N_SCS_ROOM_REWRITE_TAC THEN
    S2N_SCS_CASES_TAC S2N_SCS_N34_PATH_TAC `33 < val(av:byte)`
     `val(wc:int32)`] THEN

  (*** TLS 1.3: the context first ***)

  SUBGOAL_THEN `33 < val(av:byte)` ASSUME_TAC THENL
   [UNDISCH_TAC `t34:bool` THEN EXPAND_TAC "t34" THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[S2N_SCS_MESSAGE] THEN
  ASM_REWRITE_TAC[] THEN S2N_SCS_ROOM_REWRITE_TAC THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 1` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_scc_room_gcc13_O2")) (concl th))) THEN
      UNDISCH_TAC `val(bsize:int32) < val(wc:int32) + 1` THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_SCS_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
    S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC S2N_SCS_EXEC (1--10) THEN S2N_SCS_VERSION_TAC THEN
    ARM_STEPS_TAC S2N_SCS_EXEC (11--13) THEN S2N_SCS_UINT8_TAC 14 THEN
    S2N_SCS_RUN_TAC THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(bdata:int64 = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `bdata:int64 = word 0`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(val(bsize:int32) < val(wc:int32) + 1)` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(rc:int32) <= val(wc:int32) + 1 /\
    val wc + 1 <= MAX (val(hwm:int32)) (val wc + 1) /\
    MAX (val hwm) (val wc + 1) <= val(bsize:int32)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`val(rc:int32) <= val(wc:int32)`; `val(hwm:int32) <= val(bsize:int32)`;
      `~(val(bsize:int32) < val(wc:int32) + 1)`] THEN
    REWRITE_TAC[MAX] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(bsize:int32) <
    (val(wc:int32) + 1) + 3 + s2n_scc_room_gcc13_O2 T chain +
    s2n_els_room_gcc13_O2 d n ==> ~bit 1 (fl:byte)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_scc_room_gcc13_O2")) (concl th))) THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_SCS_CASES_TAC S2N_SCS_34_PATH_TAC `T` `val(wc:int32) + 1`);;
