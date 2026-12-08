(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_list_send_jgen_spec.ml: the         *)
(* statement of s2n_extension_list_send with the key-carrying contracts      *)
(* (jcontract of s2n_hssh_kx_spec.ml) of the send callbacks. It is the proof *)
(* of S2N_EXTENSION_LIST_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT of      *)
(* s2n_extension_list_send_gen_proof.ml (its helpers are copied here with    *)
(* the prefixes S2N_ELJ_ and S2N_ELJA_) with the chained relation            *)
(* s2n_elsj_gcc13_O2 of the types sent carried by the loop: the invariant    *)
(* at the start of the call for the type i has the relation of the first i   *)
(* types from the kex_params kx0 and the region m0 at the start of the       *)
(* function to the current ones (the contents of the region are read at the  *)
(* state, so that the invariant has no further ghost); the iteration lemma   *)
(* (S2N_ELJ_ITER) extends it by the type i, from the outcome of the call of  *)
(* s2n_extension_send (the theorem S2N_EXTENSION_SEND_JGEN_GCC13_O2_IMAGE_   *)
(* SUBROUTINE_CORRECT through S2N_ELJ_SEND_CALL, whose outcome has the       *)
(* relation J of the type if it was sent, and the states unchanged if it was *)
(* not), with the lemmas S2N_ELJ_ELSJ_AGREE and S2N_ELJ_ELSJ_STEP; and the  *)
(* end of the function states the relation of all the types.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_send_jgen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_jgen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ELJ_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_extension_list_send"];;

(* ------------------------------------------------------------------------- *)
(* Parts of a region of memory with known contents (the bytes of             *)
(* s2n_extension_send_bytes_gcc13_O2), words from bytes, a region from its   *)
(* parts, and the bytes of put and io (s2n_extension_send_spec.ml).          *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_READ_BYTES = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         (N DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_ELJ_READ_PART = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_extension_send_bytes_gcc13_O2 N k m`,
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; S2N_ELJ_READ_BYTES]);;

let S2N_ELJ_READ_BYTES8 = prove
 (`!(a:int64) n N k s.
     read (memory :> bytes(a,n)) s = N /\ k + 1 <= n
     ==> read (memory :> bytes8(word_add a (word k))) s =
         word(N DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
              READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 1 = MIN 1 1` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_ELJ_VAL_BYTES = prove
 (`(!(a:int64) s. val(read (memory :> bytes32 a) s) =
                  read (memory :> bytes(a,4)) s) /\
   (!(a:int64) s. val(read (memory :> bytes8 a) s) =
                  read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; BYTES8_WBYTES;
              VAL_READ_WBYTES; DIMINDEX_32; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The 9 bytes of the write cursor, the high water mark and the flags        *)

let S2N_ELJ_FIELDS9 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,9)) s =
     val(read (memory :> bytes32 a) s) +
     2 EXP 32 * val(read (memory :> bytes32(word_add a (word 4))) s) +
     2 EXP 64 * val(read (memory :> bytes8(word_add a (word 8))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_ELJ_VAL_BYTES] THEN
  REWRITE_TAC[ARITH_RULE `9 = 4 + 4 + 1`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let S2N_ELJ_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_extension_send_bytes_gcc13_O2 y p (k + m) =
     s2n_extension_send_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_extension_send_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; LEFT_ADD_DISTRIB;
              EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_ELJ_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_extension_send_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_extension_send_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1;
           MOD_LT]);;

let S2N_ELJ_READ_SPLIT = prove
 (`!(a:int64) y p k m s.
     read (memory :> bytes(word_add a (word p),k)) s =
     s2n_extension_send_bytes_gcc13_O2 y p k /\
     read (memory :> bytes(word_add a (word(p + k)),m)) s =
     s2n_extension_send_bytes_gcc13_O2 y (p + k) m
     ==> read (memory :> bytes(word_add a (word p),k + m)) s =
         s2n_extension_send_bytes_gcc13_O2 y p (k + m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_ELJ_BYTES_SPLIT]);;

let S2N_ELJ_PUT_BOUND = prove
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

let S2N_ELJ_PUT_PUT = prove
 (`!x k l v w.
     s2n_extension_send_put_gcc13_O2 (s2n_extension_send_put_gcc13_O2 x k l v)
      k l w =
     s2n_extension_send_put_gcc13_O2 x k l w`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [s2n_extension_send_put_gcc13_O2] THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_PUT_PARTS] THEN
  REWRITE_TAC[s2n_extension_send_put_gcc13_O2]);;

let S2N_ELJ_PUT_SAME = prove
 (`!x k l.
     s2n_extension_send_put_gcc13_O2 x k l
      (s2n_extension_send_bytes_gcc13_O2 x k l) = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_put_gcc13_O2;
              s2n_extension_send_bytes_gcc13_O2; MOD_MOD_REFL] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; GSYM DIV_DIV] THEN
  ABBREV_TAC `A = 2 EXP (8 * k)` THEN ABBREV_TAC `B = 2 EXP (8 * l)` THEN
  SUBGOAL_THEN `~(A = 0) /\ ~(B = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:num`; `A:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = x DIV A` THEN ABBREV_TAC `r = x MOD A` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `B:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q2 = q DIV B` THEN ABBREV_TAC `r2 = q MOD B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if concl th = `x = q * A + r` then SUBST1_TAC th
                          else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `q = q2 * B + r2` then SUBST1_TAC th
                          else NO_TAC) THEN
  CONV_TAC NUM_RING);;

let S2N_ELJ_IO_IO = prove
 (`!ins x (w:int32) (h:int32) (f:byte) w' h' f'.
     s2n_extension_send_io_gcc13_O2 ins
      (s2n_extension_send_io_gcc13_O2 ins x w h f) w' h' f' =
     s2n_extension_send_io_gcc13_O2 ins x w' h' f'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_extension_send_io_gcc13_O2] THEN
  COND_CASES_TAC THEN REWRITE_TAC[S2N_ELJ_PUT_PUT]);;

(* ------------------------------------------------------------------------- *)
(* The connection from its parts: below, at and above the bitmap of the      *)
(* requests sent, the kex_params, and the 9 bytes of the fields of the       *)
(* stuffer handshake.io; and the parts of the bytes s2n_esg_conn_gcc13_O2 of *)
(* a connection with the bitmap v.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_CONN_JOIN = prove
 (`!(conn:int64) y s.
     y < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,80)) s =
     s2n_extension_send_bytes_gcc13_O2 y 0 80 /\
     read (memory :> bytes(word_add conn (word 80),3)) s =
     s2n_extension_send_bytes_gcc13_O2 y 80 3 /\
     read (memory :> bytes(word_add conn (word 83),509)) s =
     s2n_extension_send_bytes_gcc13_O2 y 83 509 /\
     read (memory :> bytes(word_add conn (word 592),440)) s =
     s2n_extension_send_bytes_gcc13_O2 y 592 440 /\
     read (memory :> bytes(word_add conn (word 1032),868)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1032 868 /\
     read (memory :> bytes(word_add conn (word 1900),9)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1900 9 /\
     read (memory :> bytes(word_add conn (word 1909),2371)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1909 2371
     ==> read (memory :> bytes(conn,4280)) s = y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
   [GSYM(MATCH_MP S2N_ELJ_BYTES_ALL th)]) THEN
  REWRITE_TAC[ARITH_RULE `4280 = 80 + 3 + 509 + 440 + 868 + 9 + 2371`] THEN
  REWRITE_TAC[S2N_ELJ_BYTES_SPLIT] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_ELJ_CONN_PARTS = prove
 (`!ins x v kx (w:int32) (h:int32) (f:byte).
     let y = s2n_esg_conn_gcc13_O2 ins
              (s2n_extension_send_put_gcc13_O2 x 80 3 v) kx w h f in
     s2n_extension_send_bytes_gcc13_O2 y 0 80 =
     s2n_extension_send_bytes_gcc13_O2 x 0 80 /\
     s2n_extension_send_bytes_gcc13_O2 y 80 3 = v MOD 2 EXP 24 /\
     s2n_extension_send_bytes_gcc13_O2 y 83 509 =
     s2n_extension_send_bytes_gcc13_O2 x 83 509 /\
     s2n_extension_send_bytes_gcc13_O2 y 592 440 = kx MOD 2 EXP 3520 /\
     s2n_extension_send_bytes_gcc13_O2 y 1032 868 =
     s2n_extension_send_bytes_gcc13_O2 x 1032 868 /\
     s2n_extension_send_bytes_gcc13_O2 y 1900 9 =
     (if ins then val w + 2 EXP 32 * val h + 2 EXP 64 * val f
      else s2n_extension_send_bytes_gcc13_O2 x 1900 9) /\
     s2n_extension_send_bytes_gcc13_O2 y 1909 2371 =
     s2n_extension_send_bytes_gcc13_O2 x 1909 2371`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[s2n_esg_conn_gcc13_O2; s2n_extension_send_io_gcc13_O2] THEN
  COND_CASES_TAC THEN
  SIMP_TAC[S2N_EXTENSION_SEND_PUT_BYTES; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN TRY(MATCH_MP_TAC MOD_LT) THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND))
   [`w:int32`; `h:int32`; `f:byte`] THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The length of an extension, and the bytes after a prefix.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_LENGTH_EXTENSION = prove
 (`!t d. LENGTH(tls_extension(t,d)) = 4 + LENGTH d`,
  REWRITE_TAC[tls_extension; LENGTH_APPEND; LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_ELJ_APPEND = prove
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

let S2N_ELJ_PREFIX = prove
 (`!(bdata:int64) w0 pre l s.
     read (memory :> bytelist(word_add bdata (word w0),LENGTH pre)) s =
     pre /\
     read (memory :> bytelist(word_add bdata (word(w0 + LENGTH pre)),
                              LENGTH l)) s = l
     ==> read (memory :> bytelist(word_add bdata (word w0),
                                  LENGTH pre + LENGTH l)) s =
         APPEND pre l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_ELJ_APPEND] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the values of the 32-bit variables are abbreviated for *)
(* the frame (CONTAINED_TAC ignores the facts about val).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;


(* ------------------------------------------------------------------------- *)
(* The definitions of the spec: the bytes of the extensions of the first     *)
(* i + 1 types from those of the first i, and whether they are none.         *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) l1 l2.
     tls_list e (APPEND l1 l2) = APPEND (tls_list e l1) (tls_list e l2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_ELJ_BYTES_SUC = prove
 (`!iana resp minv b d av rcv i.
     tls_list tls_extension
      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i)) =
     APPEND (tls_list tls_extension
              (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i))
            (if s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv
             then tls_extension(iana i,d i) else [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; S2N_ELJ_TLS_LIST_APPEND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS_LIST_CLAUSES; APPEND_NIL]);;

let S2N_ELJ_EXTS_NIL_SUC = prove
 (`!iana resp minv b d av rcv i.
     s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i) = [] <=>
     s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i = [] /\
     ~s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_els_exts_gcc13_O2; APPEND_EQ_NIL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_CONS_NIL]);;


(* ------------------------------------------------------------------------- *)
(* The room of the lengths l as a bound of the bytes of the extensions sent  *)
(* among the first i types (whose data have the lengths l), and its growth.  *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_ROOM_BOUND = prove
 (`!iana resp minv b d av rcv l i.
     (!j. j < i /\ s2n_els_sent_gcc13_O2 (iana j) (resp j) (minv j) (b j)
                    av rcv ==> LENGTH(d j) = l j)
     ==> LENGTH(tls_list tls_extension
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)) <=
         s2n_elsg_room_gcc13_O2 l i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; s2n_elsg_room_gcc13_O2;
              TLS_LIST_CLAUSES; LENGTH; LE_REFL] THEN
  DISCH_TAC THEN
  REWRITE_TAC[GSYM s2n_els_exts_gcc13_O2; S2N_ELJ_BYTES_SUC;
              LENGTH_APPEND] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[S2N_ELJ_LENGTH_EXTENSION; LENGTH] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[LT] THEN
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_ELJ_ROOM_MONO = prove
 (`!l i k. s2n_elsg_room_gcc13_O2 l i <= s2n_elsg_room_gcc13_O2 l (i + k)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; s2n_elsg_room_gcc13_O2; LE_REFL] THEN
  ASM_ARITH_TAC);;

let S2N_ELJ_ROOM_MONO2 = prove
 (`!l m n. m <= n
           ==> s2n_elsg_room_gcc13_O2 l m <= s2n_elsg_room_gcc13_O2 l n`,
  MESON_TAC[LE_EXISTS; S2N_ELJ_ROOM_MONO]);;

(* The lengths of the types below n are below the room                       *)

let S2N_ELJ_ROOM_ENTRY = prove
 (`!l i n. i < n ==> s2n_elsg_room_gcc13_O2 l i + 4 + l i <=
                     s2n_elsg_room_gcc13_O2 l n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:num->num`; `SUC i`; `n:num`] S2N_ELJ_ROOM_MONO2) THEN
  ASM_REWRITE_TAC[s2n_elsg_room_gcc13_O2] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ARITH_TAC]);;

(* A cursor value                                                            *)

let S2N_ELJ_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MESON_TAC[MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* The test of the loop: the byte n (zero-extended through w3 and x3) and    *)
(* the counter i + 1 (in x19) compared by CMP, and the condition LE, which   *)
(* holds iff n <= i + 1 (the condition GT of CMP m, n is ival n < ival m).   *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_INT3 = prove
 (`!k:int. -- &2 < k /\ k < &2 ==> k = -- &1 \/ k = &0 \/ k = &1`,
  INT_ARITH_TAC);;

let S2N_ELJ_GT = prove
 (`!m n:int32.
     (~(val(word_sub m n) = 0) /\
      (ival(word_sub m n) < &0 <=> ~(ival m - ival n = ival(word_sub m n))))
     <=> ival n < ival m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM IVAL_EQ] THEN
  MP_TAC(ISPECL [`m:int32`; `n:int32`] ICONG_WORD_SUB) THEN
  MP_TAC(ISPEC `m:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `n:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `word_sub m n:int32` IVAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN
  SPEC_TAC(`ival(word_sub m n:int32)`,`d:int`) THEN
  SPEC_TAC(`ival(m:int32)`,`x:int`) THEN SPEC_TAC(`ival(n:int32)`,`y:int`) THEN
  REWRITE_TAC[int_congruent] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:int`) THEN
  SUBGOAL_THEN `-- &2 < k /\ k:int < &2` MP_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_ELJ_INT3) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC);;

let S2N_ELJ_IVAL_WORD = prove
 (`!n. n < 2 EXP 31 ==> ival(word n:int32) = &n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_IWORD] THEN
  MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let S2N_ELJ_ZX_COUNT = prove
 (`!n. n < 256
       ==> word_zx(word_zx(word_zx(word n:byte):int32):int64):int32 =
           word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 8 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
  (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_ELJ_ZX_NEXT = prove
 (`!i. word_zx(word_add (word i) (word 1):int64):int32 = word(i + 1)`,
  GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_ELJ_LE = prove
 (`!n i.
     n < 256 /\ i < 256
     ==> (~(~(val(word_sub
                (word_zx(word_zx(word_zx(word n:byte):int32):int64):int32)
                (word_zx(word_add (word i) (word 1):int64):int32)) = 0) /\
            (ival(word_sub
               (word_zx(word_zx(word_zx(word n:byte):int32):int64):int32)
               (word_zx(word_add (word i) (word 1):int64):int32)) < &0 <=>
             ~(ival(word_zx(word_zx(word_zx(word n:byte):int32):int64)
                    :int32) -
               ival(word_zx(word_add (word i) (word 1):int64):int32) =
               ival(word_sub
                 (word_zx(word_zx(word_zx(word n:byte):int32):int64):int32)
                 (word_zx(word_add (word i) (word 1):int64):int32))))) <=>
          n <= i + 1)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[S2N_ELJ_ZX_COUNT; S2N_ELJ_ZX_NEXT; S2N_ELJ_GT] THEN
  SUBGOAL_THEN `ival(word n:int32) = &n /\ ival(word(i + 1):int32) = &(i + 1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_ELJ_IVAL_WORD THEN ASM_ARITH_TAC;
    REWRITE_TAC[INT_OF_NUM_LT] THEN ARITH_TAC]);;

(* The high water mark after an extension                                    *)

let S2N_ELJ_MAX2 = prove
 (`!h n x. MAX (MAX h n) (n + x) = MAX h (n + x)`,
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

(* The count byte at the loop entry: CBZ w1 on it                            *)

let S2N_ELJ_CBZ = prove
 (`!n. n < 256
       ==> (val(word_zx(word_zx(word_zx(word n:byte):int32):int64):int32) =
            0 <=> n = 0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_ELJ_ZX_COUNT] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The condition of a type not sent, a byte from the bytes, the bound of the *)
(* bitmap and of the fields of the stuffer, and the case ins of the location *)
(* of the stuffer.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_NOT_SENT = prove
 (`!iana resp minv b av rcv.
     (bit 0 resp /\ ~ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 iana) \/
      val(av:byte) < val(minv:int16) \/ ~b) <=>
     ~s2n_els_sent_gcc13_O2 iana resp minv b av rcv`,
  REWRITE_TAC[s2n_els_sent_gcc13_O2] THEN CONV_TAC TAUT);;

let S2N_ELJ_READ_WORD8 = prove
 (`!(a:int64) s.
     read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[bytes8; asword; through; read; READ_COMPONENT_COMPOSE]);;

let S2N_ELJ_READ_BOUND3 = prove
 (`!(a:int64) x s.
     read (memory :> bytes(a,3)) s = x ==> x < 2 EXP 24 /\ x < 16777216`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`a:int64`; `3`; `read memory (s:armstate)`]
    READ_BYTES_BOUND) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[]);;

let S2N_ELJ_FIELDS_BOUND = prove
 (`!(w:int32) (h:int32) (f:byte).
     val w + 2 EXP 32 * val h + 2 EXP 64 * val f < 2 EXP (8 * 9)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND))
   [`w:int32`; `h:int32`; `f:byte`] THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

(* The case ins of the location of the stuffer: the assumptions and the goal *)
(* rewritten with it (except the case assumption), for handshake.io the      *)
(* equation as conn + 1872 = out (so that rewriting does not expand out)     *)

let S2N_ELJ_INS_TAC ins =
  let rw th0 th = RULE_ASSUM_TAC(fun th' ->
                    if concl th' = concl th0 then th'
                    else REWRITE_RULE[th] th') THEN
                  REWRITE_TAC[th] in
  if ins then
    FIRST_ASSUM(fun th -> if concl th = `ins:bool`
      then rw th (EQT_INTRO th) else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `out = word_add conn (word 1872):int64`
      then ASSUME_TAC(SYM th) else NO_TAC)
  else
    FIRST_ASSUM(fun th -> if concl th = `~ins`
      then rw th (EQF_INTRO th) else NO_TAC);;


(* The parts of the connection at a state from its bytes, the fields of the  *)
(* stuffer in it, and the connection from its parts.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_GBYTES_CONV =
  SIMP_CONV[s2n_esg_conn_gcc13_O2; S2N_EXTENSION_SEND_IO_BYTES;
            S2N_EXTENSION_SEND_PUT_BYTES; ARITH];;

let S2N_ELJ_GPARTS_TAC sname =
  let s = mk_var(sname,`:armstate`) in
  let lhs = mk_comb(`read (memory :> bytes(conn:int64,4280))`,s) in
  FIRST_ASSUM(fun cth ->
    if is_eq(concl cth) && lhand(concl cth) = lhs then
     let part (k,m) =
       let th = MATCH_MP S2N_ELJ_READ_PART
                 (CONJ cth (EQT_ELIM(NUM_REDUCE_CONV
                   (mk_binop `(<=):num->num->bool`
                     (mk_binop `(+):num->num->num` (mk_small_numeral k)
                        (mk_small_numeral m)) `4280`)))) in
       CONV_RULE(RAND_CONV(TRY_CONV S2N_ELJ_GBYTES_CONV) THENC
                 LAND_CONV(REWRITE_CONV[WORD_ADD_0])) th in
     MAP_EVERY (fun km -> ASSUME_TAC(part km))
      [0,80; 83,509; 1032,868; 1909,2371; 1900,9]
    else NO_TAC);;

let S2N_ELJ_PART1900_TAC ins =
  if ins then
    REWRITE_TAC[s2n_esg_conn_gcc13_O2; s2n_extension_send_io_gcc13_O2;
                S2N_ELJ_FIELDS9] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    SUBGOAL_THEN
     `word_add conn (word 1900):int64 = word_add out (word 28) /\
      word_add conn (word 1904):int64 = word_add out (word 32) /\
      word_add conn (word 1908):int64 = word_add out (word 36)`
    (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `word_add conn (word 1872) = out:int64`)) THEN
      REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[S2N_EXTENSION_SEND_PUT_BYTES] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
    REWRITE_TAC[S2N_ELJ_FIELDS_BOUND]
  else
    REWRITE_TAC[s2n_esg_conn_gcc13_O2; s2n_extension_send_io_gcc13_O2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[s2n_extension_send_io_gcc13_O2]) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(BINOP_CONV S2N_ELJ_GBYTES_CONV) THEN
    REFL_TAC;;

let S2N_ELJ_GJOIN_TAC ins =
  W(fun (asl,w) ->
    let s = rand(lhand w) in
    let bm = mk_comb(
      `read (memory :> bytes(word_add (conn:int64) (word 80),3))`,s) in
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ELJ_READ_BOUND3 o
      check (fun th -> is_eq(concl th) && lhand(concl th) = bm))) THEN
  MATCH_MP_TAC S2N_ELJ_CONN_JOIN THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[s2n_esg_conn_gcc13_O2; s2n_extension_send_io_gcc13_O2] THEN
    TRY COND_CASES_TAC THEN
    REPEAT(MATCH_MP_TAC S2N_ELJ_PUT_BOUND THEN
           CONJ_TAC THENL [ALL_TAC; CONV_TAC NUM_REDUCE_CONV]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN CONV_TAC(RAND_CONV S2N_ELJ_GBYTES_CONV) THEN
    REFL_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC(RAND_CONV S2N_ELJ_GBYTES_CONV) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN CONV_TAC(RAND_CONV S2N_ELJ_GBYTES_CONV) THEN
    REFL_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC(RAND_CONV S2N_ELJ_GBYTES_CONV) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
    W(fun (asl,w) ->
      let r = lhand w in
      FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = r then
        SUBST1_TAC(SYM th) THEN
        MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP (8 * 440)` THEN
        REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND] THEN
        CONV_TAC NUM_REDUCE_CONV
      else NO_TAC));
    ASM_REWRITE_TAC[] THEN CONV_TAC(RAND_CONV S2N_ELJ_GBYTES_CONV) THEN
    REFL_TAC;
    S2N_ELJ_PART1900_TAC ins;
    ASM_REWRITE_TAC[] THEN CONV_TAC(RAND_CONV S2N_ELJ_GBYTES_CONV) THEN
    REFL_TAC];;



(* ------------------------------------------------------------------------- *)
(* The tactics of utils/alloc_call.ml for the calls whose frame has the     *)
(* owned regions of the allocator, as adapted in                           *)
(* s2n_server_key_share_send_proof.ml (copied with the prefix S2N_ELJA_).  *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJA_CONTAINED_SUB = prove
 (`!(sp:int64) k1 m k2 n.
     k1 <= k2 /\ (k2 - k1) + m <= n /\ k2 < 2 EXP 64
     ==> contained (word_sub sp (word k1),m) (word_sub sp (word k2),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)) =
                (word(k2 - k1):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)):int64 =
      word_sub (word k2) (word k1)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(k2 - k1) MOD 2 EXP 64 = k2 - k1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_ELJA_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' && not(is_numeral k1 && is_numeral k2) ->
             MATCH_MP_TAC S2N_ELJA_CONTAINED_SUB THEN
             REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
               let c = concl th in
               (is_binary "<" c || is_binary "<=" c) &&
               type_of(lhand c) = `:num` &&
               not(can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "val")) c)))) THEN
             ARITH_TAC
         | _ ->
        let t = list_mk_icomb "word_sub" [a;b] in
        let fvs = filter (fun v -> type_of v = `:int64` || type_of v = `:num`)
                    (frees t) in
        let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                       else `word 0:int64`),v) fvs) t in
        let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
        let d = rand(rhs(concl dth)) in
        let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ARITH_TAC)
    | _ -> failwith "S2N_ELJA_CONTAINED_TAC");;

(* Regions after the write cursor inside the region of the stuffer's data    *)
(* that the frame allows to change                                           *)

let S2N_ELJA_CONTAINED_DATA = prove
 (`!(a:int64) w k n b.
     w + k + n <= b
     ==> contained (word_add a (word(w + k)),n) (word_add a (word w),b - w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add a (word(w + k))) (word_add a (word w)):int64 =
    word k`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`k:num`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC);;

let S2N_ELJA_CONTAINED_DATA_TAC =
  MATCH_MP_TAC S2N_ELJA_CONTAINED_DATA THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      is_binary "<=" c && rand c = `val(bsize:int32)` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

(* A region at an offset from a base inside one at a smaller offset from the *)
(* same base, by the arithmetic of the numeric facts (as for the regions of  *)
(* the stuffer's data after the write cursors)                               *)

let S2N_ELJA_CONTAINED_ADD = prove
 (`!(a:int64) x y n m.
     y <= x /\ (x - y) + n <= m
     ==> contained (word_add a (word x),n) (word_add a (word y),m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add a (word x)) (word_add a (word y)):int64 =
                word(x - y)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`x - y:num`; `x - y:num`]
    (INST_TYPE [`:64`,`:N`] VAL_WORD_LE)) THEN
  REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC);;

let S2N_ELJA_CONTAINED_ADD_TAC =
  MATCH_MP_TAC S2N_ELJA_CONTAINED_ADD THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      let c' = if is_neg c then dest_neg c else c in
      (is_binary "<=" c' || is_binary "<" c') &&
      type_of(lhand c') = `:num` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

let S2N_ELJA_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_ELJA_CONTAINED_TAC ORELSE
     S2N_ELJA_CONTAINED_DATA_TAC ORELSE S2N_ELJA_CONTAINED_ADD_TAC) in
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

let S2N_ELJA_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_ELJA_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ELJA_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_ELJA_ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

let S2N_ELJA_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_ELJA_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees inside the stack region (as in                 *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJA_SUB_NONOV = prove
 (`(!a n b m c k.
      contained (b,m) (a:int64,n) /\ nonoverlapping (a,n) (c:int64,k)
      ==> nonoverlapping (b,m) (c,k)) /\
   (!a n b m l:(int64#num)list.
      contained (b,m) (a:int64,n) /\ ALL (nonoverlapping (a,n)) l
      ==> ALL (nonoverlapping (b,m)) l)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(a:int64,n:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_alloc_proof.ml (copies of its helpers).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJA_FRAME_SPLIT_CONV =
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

let S2N_ELJA_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_ELJA_FRAME_SPLIT_CONV tm in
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

let S2N_ELJA_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_ELJA_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_ELJA_FINAL_TAC sv =
  S2N_ELJA_IDEMPOT_TAC THEN S2N_ELJA_ALLOC_FINAL_STATE_TAC sv;;

let S2N_ELJA_STACK_BOUND = prove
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

let S2N_ELJA_STACK_NORM_CONV =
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

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_ELJA_SNAPSHOT_TAC sv =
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
      else [] in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_ELJA_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_ELJA_SUB_TAC (execth,subth) =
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
    S2N_ELJA_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_ELJA_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_ELJA_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_ELJA_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_ELJA_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_ELJA_PLAIN_SUBSUMED_TAC =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> S2N_ELJA_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ELJA_PLAIN_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_ELJA_PLAIN_SUBSUMED_TAC;;


(* ------------------------------------------------------------------------- *)
(* The kex_params of the connection from its bytes, the blocks whose         *)
(* contents are carried, and the snapshot of the allocator at s0.            *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_KEX_READ = prove
 (`!(conn:int64) ins cc0 kx wc hwm fl s.
     kx < 2 EXP (8 * 440) /\
     read (memory :> bytes(conn,4280)) s =
     s2n_extension_send_io_gcc13_O2 ins
      (s2n_extension_send_put_gcc13_O2 cc0 592 440 kx) wc hwm fl
     ==> read (memory :> bytes(word_add conn (word 592),440)) s = kx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ins:bool`; `s2n_extension_send_put_gcc13_O2 cc0 592 440 kx`;
                 `wc:int32`; `hwm:int32`; `fl:byte`; `592`; `440`]
                S2N_EXTENSION_SEND_IO_BYTES) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_PUT_BYTES] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

(* The blocks whose contents are carried are in the owned regions, and the  *)
(* snapshot of the allocator at s0 with them                                 *)

let S2N_ELJ_BLOCKS_CONTAINED = prove
 (`!regions align heap_repr live alloc free (h:H) s blocks.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (!b. MEM b blocks ==> MEM b (live h))
     ==> ALL (\b. EX (contained b) regions) blocks`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALLOCATOR_MODEL_LIVE) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_ELJ_SNAP0_TAC =
  S2N_ELJA_SNAPSHOT_TAC `s0:armstate` THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                 `s0:armstate`; `blocks:(int64#num)list`]
                S2N_ELJ_BLOCKS_CONTAINED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The flags byte of the stuffer: after the types before i it is fl0 when    *)
(* none was written and word_and fl0 251 otherwise (the code clears the      *)
(* tainted bit after each extension written); a call of s2n_extension_send   *)
(* leaves word_and fl 251 when it writes and fl when it does not. They are   *)
(* atoms (not equations), so that the proofs keep the byte as a variable.   *)
(* ------------------------------------------------------------------------- *)

let s2n_els_flok_gcc13_O2 = new_definition
 `s2n_els_flok_gcc13_O2 (iana:num->int16) (resp:num->byte) (minv:num->int16)
    (b:num->bool) (d:num->byte list) (av:byte) (rcv:num) (i:num) (fl0:byte)
    (fl:byte) <=>
    fl = (if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i = []
          then fl0 else word_and fl0 (word 251))`;;

let s2n_els_flc_gcc13_O2 = new_definition
 `s2n_els_flc_gcc13_O2 (c:bool) (fl:byte) (fl':byte) <=>
    fl' = (if c then word_and fl (word 251) else fl)`;;

(* ------------------------------------------------------------------------- *)
(* The merged corollary of the theorem of s2n_extension_send_gen_spec.ml for *)
(* a type of the list: the bytes pre before the write cursor (from w0) are   *)
(* kept; if the type is not sent, nothing changes but the flags; if it is   *)
(* sent, either the call fails (-1), or the extension of some data d of D,   *)
(* of length l, is written after pre, the cursors advance, the bitmap gets  *)
(* the bit of a request, and the connection is base with that bitmap, new   *)
(* kex_params kx' of Q and the new fields of the stuffer. One frame for all *)
(* the cases, whose region of the blob starts at w1 <= w0. The call keeps    *)
(* the value of the decoder ko of AWS-LC's region (keeping contracts).       *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_SEND_CALL_STMT =
 `!ext conn out ins iana resp minv sendf shouldf base kx av rcv snt b P Q l D J
   bdata bsize rc wc hwm fl w1 w0 pre h blocks cont pc returnaddress
   stackpointer
   tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) mka regions align
   (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65616 <= val stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_extension_send_should_send_gcontract_gcc13_O2 shouldf pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn
      (s2n_extension_send_put_gcc13_O2 base 80 3 snt) P b /\
     s2n_extension_send_send_jcontract_gcc13_O2 sendf 65536 pc
      tga mmf msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live
      ins conn (s2n_extension_send_put_gcc13_O2 base 80 3 snt) P Q l D J /\
     (!x. P x ==> Q x) /\ P kx /\ kx < 2 EXP (8 * 440) /\
     MEM iana s2n_supported_extensions_gcc13_O2 /\ l < 2 EXP 16 /\
     ~(ext = word 0) /\ ~(shouldf = word 0) /\ ~(sendf = word 0) /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     val conn + 4280 <= 2 EXP 64 /\
     word(s2n_extension_send_bytes_gcc13_O2 base 163 1) = av /\
     s2n_extension_send_bytes_gcc13_O2 base 83 3 = rcv /\
     snt < 2 EXP 24 /\ base < 2 EXP (8 * 4280) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val wc + 4 + l <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     w1 <= w0 /\ w0 + LENGTH pre = val wc /\
     (if ins then out = word_add conn (word 1872)
      else nonoverlapping (out,40) (conn,4280)) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65616),65616;
       ext,40; conn,4280; out,40; bdata,val bsize]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65616),65616))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; ext,40; conn,4280;
       out,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       ext,40; conn,4280; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,4280; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (conn,4280))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40] /\
     ALL (nonoverlapping (out,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,4280]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ext /\ read X1 s = conn /\ read X2 s = out /\
               read (memory :> bytes16 ext) s = iana /\
               read (memory :> bytes8(word_add ext
                      (word s2n_extension_type__is_response))) s = resp /\
               read (memory :> bytes16(word_add ext
                      (word s2n_extension_type__minimum_version))) s = minv /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__send))) s = sendf /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__should_send))) s = shouldf /\
               read (memory :> bytes(conn,4280)) s =
               s2n_esg_conn_gcc13_O2 ins
                (s2n_extension_send_put_gcc13_O2 base 80 3 snt) kx wc hwm fl /\
               read (memory :> bytes(word_add conn (word 80),3)) s = snt /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word w0),
                                        LENGTH pre)) s = pre /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               read (memory :> bytes(ka,kl)) s = mka /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b (live h) ==> MEM b (live h'))) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     ko m' = ko mka) /\
               (?kx' fl'.
                  read (memory :> bytes(word_add conn (word 592),440)) s =
                  kx' /\ Q kx' /\
                  read (memory :> bytes8(word_add out (word 36))) s = fl' /\
                  (if s2n_els_sent_gcc13_O2 iana resp minv b av rcv then
                     (?d. D d /\ LENGTH d = l /\
                          J d kx kx' mka
                           (read (memory :> bytes(ka,kl)) s) /\
                          read X0 s = word 0 /\
                          read (memory :> bytes32(word_add out (word 28))) s =
                          word_add wc (word(4 + l)) /\
                          read (memory :> bytes32(word_add out (word 32))) s =
                          word(MAX (val hwm) (val wc + 4 + l)) /\
                          s2n_els_flc_gcc13_O2 T fl fl' /\
                          read (memory :> bytelist(word_add bdata (word w0),
                                 LENGTH pre + 4 + l)) s =
                          APPEND pre (tls_extension(iana,d)) /\
                          read (memory :> bytes(word_add conn (word 80),3)) s =
                          (if bit 0 resp then snt
                           else s2n_extension_send_mark_gcc13_O2 snt
                                 (s2n_extension_id_gcc13_O2 iana)) /\
                          read (memory :> bytes(conn,4280)) s =
                          s2n_esg_conn_gcc13_O2 ins
                           (s2n_extension_send_put_gcc13_O2 base 80 3
                             (if bit 0 resp then snt
                              else s2n_extension_send_mark_gcc13_O2 snt
                                    (s2n_extension_id_gcc13_O2 iana)))
                           kx' (word_add wc (word(4 + l)))
                           (word(MAX (val hwm) (val wc + 4 + l))) fl') \/
                     read X0 s = word 0xffffffff
                   else
                     read X0 s = word 0 /\
                     kx' = kx /\
                     s2n_els_flc_gcc13_O2 F fl fl' /\
                     read (memory :> bytes(ka,kl)) s = mka /\
                     read (memory :> bytes32(word_add out (word 28))) s = wc /\
                     read (memory :> bytes32(word_add out (word 32))) s =
                     hwm /\
                     read (memory :> bytelist(word_add bdata (word w0),
                                              LENGTH pre)) s = pre /\
                     read (memory :> bytes(word_add conn (word 80),3)) s =
                     snt /\
                     read (memory :> bytes(conn,4280)) s =
                     s2n_esg_conn_gcc13_O2 ins
                      (s2n_extension_send_put_gcc13_O2 base 80 3 snt)
                      kx' wc hwm fl')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65616),
                                      65616);
                      memory :> bytes(word_add bdata (word w1),val bsize - w1);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn (word 80),3);
                      memory :> bytes(word_add conn (word 592),440);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* The facts of the connection at s0 that the theorem of s2n_extension_send *)
(* needs from its bytes: its parts, the actual protocol version and the     *)
(* bitmap of the requests received                                          *)

let S2N_ELJ_GCC_FACTS_TAC =
  S2N_ELJ_GPARTS_TAC "s0" THEN
  FIRST_ASSUM(fun cth ->
    if is_eq(concl cth) &&
       lhand(concl cth) = `read (memory :> bytes(conn,4280)) s0` then
     let part (k,m) =
       let th = MATCH_MP S2N_ELJ_READ_PART
                 (CONJ cth (EQT_ELIM(NUM_REDUCE_CONV
                   (mk_binop `(<=):num->num->bool`
                     (mk_binop `(+):num->num->num` (mk_small_numeral k)
                        (mk_small_numeral m)) `4280`)))) in
       CONV_RULE(RAND_CONV S2N_ELJ_GBYTES_CONV) th in
     let av = part (163,1) and rcv = part (83,3) in
     let av' = REWRITE_RULE[GSYM S2N_ELJ_READ_WORD8]
                (AP_TERM `word:num->byte` av) in
     FIRST_ASSUM(fun th1 ->
       if is_eq(concl th1) && rhs(concl th1) = `av:byte` &&
          not(can (find_term ((=) `memory`)) (concl th1)) then
       FIRST_ASSUM(fun th2 ->
         if is_eq(concl th2) && rhs(concl th2) = `rcv:num` &&
            not(can (find_term ((=) `memory`)) (concl th2)) then
           ASSUME_TAC(REWRITE_RULE[th1] av') THEN
           ASSUME_TAC(REWRITE_RULE[th2] rcv)
         else NO_TAC)
       else NO_TAC)
    else NO_TAC);;

(* The theorem of s2n_extension_send with the condition of a type not sent  *)

let S2N_ELJ_GEN_TH =
  REWRITE_RULE[S2N_ELJ_NOT_SENT]
   S2N_EXTENSION_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* The ghost of AWS-LC's region at the end: its contents at the state (from *)
(* a fact if there is one), whose value of ko is that of the start           *)

let S2N_ELJ_KA_POST_TAC =
  W(fun (asl,w) ->
    let v,bod = dest_exists w in
    let rd = lhand(lhand bod) in
    if not (is_comb rd && rator rd =
              `read (memory :> bytes(ka:int64,kl:num)):armstate->num`)
    then failwith "S2N_ELJ_KA_POST_TAC" else
    let wit = try rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                  lhand(concl th) = rd) asl)))
              with Failure _ -> rd in
    EXISTS_TAC wit THEN ASM_REWRITE_TAC[] THEN NO_TAC);;

(* The end of a case: the frame and the snapshot at s1, then the allocator's *)
(* state, the kex_params and the flags, and the rest of the postcondition    *)

(* Two facts read c s = a and read c s = b of a component of the state that *)
(* the call left: the witness a of its postcondition is replaced by b.      *)

let S2N_ELJ_EQ_TRANS = prove
 (`!a:A b c. a = b /\ a = c ==> b = c`, MESON_TAC[]);;

(* Two facts read c s = a and read c s = b about the same component and      *)
(* state, with a an existential witness (a primed variable): a is replaced   *)
(* by b, so that rewriting with the facts has one outcome                    *)

let rec S2N_ELJ_UNIFY_TAC : tactic =
  fun (asl,w as g) ->
    let rd th = let c = concl th in
      if is_eq c && is_var(rand c) && is_comb(lhand c) &&
         (match lhand c with
            Comb(Comb(Const("read",_),_),_) -> true | _ -> false)
      then lhand c else failwith "rd" in
    let facts = mapfilter (fun (_,th) -> (rd th,th)) asl in
    let prime v = let n = fst(dest_var v) in
                  String.length n > 0 &&
                  String.sub n (String.length n - 1) 1 = "'" in
    let rec pairs l = match l with
        [] -> failwith "no pair"
      | (l1,t1)::rest ->
          (try let (_,t2) = find (fun (l2,t2) -> l2 = l1 &&
                 rand(concl t2) <> rand(concl t1) &&
                 prime(rand(concl t1))) rest in (t1,t2)
           with Failure _ ->
           try let (_,t2) = find (fun (l2,t2) -> l2 = l1 &&
                 rand(concl t2) <> rand(concl t1) &&
                 prime(rand(concl t2))) rest in (t2,t1)
           with Failure _ -> pairs rest) in
    match (try Some(pairs facts) with Failure _ -> None) with
      None -> ALL_TAC g
    | Some(t1,t2) ->
        (* t1: L = a with a primed, t2: L = b: a = b *)
        let th = MATCH_MP S2N_ELJ_EQ_TRANS (CONJ t1 t2) in
        (SUBST_ALL_TAC th THEN S2N_ELJ_UNIFY_TAC) g;;


(* The relation J of the outcome of the call of s2n_extension_send, with   *)
(* the kex_params and the region read at the state after the call, as a fact *)
(* about their values kx' and m' (so that the goal and the fact agree)      *)

let S2N_ELJ_J5_TAC =
  W(fun (asl,w) ->
    let is_j th = match strip_comb(concl th) with
        (Var("J",_),[_;_;_;_;_]) -> true | _ -> false in
    match (try Some(snd(find (fun (_,th) -> is_j th) asl))
           with Failure _ -> None) with
      None -> ALL_TAC
    | Some jth ->
        let args = snd(strip_comb(concl jth)) in
        let k = el 2 args and m = el 4 args in
        let eq t = snd(find (fun (_,th) -> is_eq(concl th) &&
                                           lhand(concl th) = t) asl) in
        ASSUME_TAC(REWRITE_RULE[eq k; eq m] jth) THEN
        FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl jth)));;

let S2N_ELJ_CALL_POST_TAC ins =
  S2N_ELJ_UNIFY_TAC THEN S2N_ELJ_J5_TAC THEN
  S2N_ELJA_FINAL_TAC `s1:armstate` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    W(fun (asl,w) ->
      let hth = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Var("heap_repr",_),_),s') -> s' = `s1:armstate`
        | _ -> false) asl) in
      EXISTS_TAC(rand(rator(concl hth))) THEN ASM_REWRITE_TAC[]);
    S2N_ELJ_KA_POST_TAC;
    EXISTS_TAC `read (memory :> bytes(word_add conn (word 592),440)) s1` THEN
    EXISTS_TAC `read (memory :> bytes8(word_add out (word 36))) s1` THEN
    REWRITE_TAC[s2n_els_flc_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) ->
      if is_disj w then
        if exists (fun (_,th) -> concl th = `read X0 s1 = word 0xffffffff`)
                  asl
        then DISJ2_TAC THEN ASM_REWRITE_TAC[]
        else
          DISJ1_TAC THEN EXISTS_TAC `d:byte list` THEN
          MP_TAC(SPECL [`bdata:int64`; `w0:num`; `pre:byte list`;
                        `tls_extension(iana,d)`; `s1:armstate`]
                   S2N_ELJ_PREFIX) THEN
          ASM_REWRITE_TAC[S2N_ELJ_LENGTH_EXTENSION] THEN DISCH_TAC THEN
          ASM_REWRITE_TAC[] THEN S2N_ELJ_GJOIN_TAC ins
      else ASM_REWRITE_TAC[] THEN S2N_ELJ_GJOIN_TAC ins)];;

let S2N_ELJ_SEND_CASE0_TAC ins =
    S2N_ELJ_INS_TAC ins THEN
    (* The separation of the 9 bytes of the fields from the parts of the    *)
    (* connection that the call leaves and its kex_params                   *)
    SUBGOAL_THEN
     `nonoverlapping (word_add out (word 28),9) (conn:int64,80) /\
      nonoverlapping (word_add out (word 28),9)
                     (word_add conn (word 83),509) /\
      nonoverlapping (word_add out (word 28),9)
                     (word_add conn (word 592),440) /\
      nonoverlapping (word_add out (word 28),9)
                     (word_add conn (word 1032),868) /\
      nonoverlapping (word_add out (word 28),9)
                     (word_add conn (word 1909),2371)`
    STRIP_ASSUME_TAC THENL
     [(if ins then
         FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
           concl th = `word_add conn (word 1872) = out:int64`))
       else ALL_TAC) THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(2 EXP 16 <= l)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[NOT_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `w1 <= val(wc:int32)` ASSUME_TAC THENL
     [UNDISCH_TAC `w1 <= w0` THEN
      UNDISCH_TAC `w0 + LENGTH(pre:byte list) = val(wc:int32)` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `s2n_els_sent_gcc13_O2 iana resp minv b av rcv` THEN
    ASM_REWRITE_TAC[];;

let S2N_ELJ_SEND_CASE1_TAC ins =
    ENSURES_INIT_TAC "s0" THEN S2N_ELJ_GCC_FACTS_TAC THEN
    S2N_ELJ_SNAP0_TAC THEN
    S2N_ELJA_SUB_TAC (S2N_ELJ_EXEC, S2N_ELJ_GEN_TH)
     [`ext:int64`; `conn:int64`; `out:int64`; (if ins then `T` else `F`);
      `iana:int16`; `resp:byte`; `minv:int16`; `sendf:int64`;
      `shouldf:int64`; `s2n_extension_send_put_gcc13_O2 base 80 3 snt`;
      `kx:num`; `av:byte`; `rcv:num`; `snt:num`; `b:bool`; `P:num->bool`;
      `Q:num->bool`; `l:num`; `D:byte list->bool`;
      `J:byte list->num->num->num->num->bool`; `bdata:int64`;
      `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `h:H`;
      `blocks:(int64#num)list`; `cont:int64#num->num`; `pc:num`;
      `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
      `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`; `ka:int64`;
      `kl:num`; `ko:num->K`; `mka:num`; `regions:(int64#num)list`;
      `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`] 1;;

let S2N_ELJ_SEND_CALL = prove
 (S2N_ELJ_SEND_CALL_STMT,
  let case_tac ins =
    S2N_ELJ_SEND_CASE0_TAC ins THEN S2N_ELJ_SEND_CASE1_TAC ins THEN
    S2N_ELJ_CALL_POST_TAC ins in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  ASM_CASES_TAC `ins:bool` THENL [case_tac true; case_tac false]);;
(* ------------------------------------------------------------------------- *)
(* The end of a path with a frame without the owned regions: the values of   *)
(* the 32-bit variables abbreviated, and the frame by monotonicity.          *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_FRAME_TAC =
  S2N_ELJ_ABBREV_VALS_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

let S2N_ELJ_FINAL_TAC = ENSURES_FINAL_STATE_TAC THEN S2N_ELJ_FRAME_TAC;;

(* ------------------------------------------------------------------------- *)
(* The end of the function at 0x44874, after the loop or for a list with no  *)
(* types: s2n_stuffer_write_vector_size for the reservation of 2 bytes at    *)
(* sp + 64 (the address in x21), the result 0 by an ASR of w0, and the       *)
(* return. The bytes l of the extensions, fewer than 2 EXP 16, are at wc +   *)
(* 2, after the 2 bytes reserved at the write cursor wc of the start, and    *)
(* the cursors are those that the calls of s2n_extension_send left.          *)
(* ------------------------------------------------------------------------- *)

(* s2n_stuffer_write_vector_size for a reservation of 2 bytes                *)

let S2N_ELJ_VECTOR_SIZE =
  let th = SPECL [`reservation:int64`; `st:int64`; `rwc:int32`; `word 2:byte`]
             S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let nth = prove(`val(word 2:byte) = 2 /\ ~(word 2:byte = word 0) /\
                   (4 < 2 <=> F) /\ 2 EXP (8 * 2) = 65536`,
                  CONV_TAC(DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV)) in
  GENL [`reservation:int64`; `st:int64`; `rwc:int32`] (REWRITE_RULE[nth] th);;

(* Calls of functions in the image, steps to the return, the local slots of  *)
(* the frame (the list pointer at sp + 56 and the reservation at sp + 64)    *)
(* are not NULL, and the value of the high water mark                        *)

let S2N_ELJ_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ELJ_EXEC, th);;

let S2N_ELJ_RUN_TAC = S2N_RUN_TAC (S2N_ELJ_EXEC, []);;

let S2N_ELJ_SLOT_NONZERO = prove
 (`!sp:int64. 65696 <= val sp
     ==> ~(word_add (word_sub sp (word 80)) (word 56) = word 0) /\
         ~(word_add (word_sub sp (word 80)) (word 64) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_sub sp (word 80)) (word 56):int64 = word_sub sp (word 24)`;
              WORD_RULE
   `word_add (word_sub sp (word 80)) (word 64):int64 = word_sub sp (word 16)`]
  THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[ARITH_RULE `65696 <= n ==> 24 <= n /\ 16 <= n`] THEN
  ASM_ARITH_TAC);;

let S2N_ELJ_VAL_MAX32 = prove
 (`!(h:int32) n.
     n < 2 EXP 32 ==> val(word(MAX (val h) n):int32) = MAX (val h) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `h:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32; MAX] THEN ASM_ARITH_TAC);;

let S2N_ELJ_EXIT_STMT =
 `!out es bdata bsize rc wc hwm fl pc stackpointer
   tga tlsb ea el ev ra x19 x20 x21 x22 x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65696 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(out = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val(hwm:int32) /\ val hwm <= val bsize /\
     val wc + 2 + LENGTH(tls_list tls_extension es) <= val bsize /\
     LENGTH(tls_list tls_extension es) < 2 EXP 16 /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 65696),65696))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 65696),65696; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 65696),65696; tlsb,libs2n_tls_size;
          ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x44874) /\
               read SP s = word_sub stackpointer (word 80) /\
               read X21 s =
               word_add (word_sub stackpointer (word 80)) (word 64) /\
               read (memory :> bytes64(word_sub stackpointer (word 80))) s =
               x29 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 8))) s = ra /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 16))) s = x19 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 24))) s = x20 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 32))) s = x21 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 40))) s = x22 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 64))) s = out /\
               read (memory :> bytes32(word_add
                      (word_sub stackpointer (word 80)) (word 72))) s = wc /\
               read (memory :> bytes8(word_add
                      (word_sub stackpointer (word 80)) (word 76))) s =
               word 2 /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s =
               word(val wc + 2 + LENGTH(tls_list tls_extension es)) /\
               read (memory :> bytes32(word_add out (word 32))) s =
               word(MAX (val hwm)
                        (val wc + 2 + LENGTH(tls_list tls_extension es))) /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val wc + 2)),
                      LENGTH(tls_list tls_extension es))) s =
               tls_list tls_extension es /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = ra /\ read SP s = stackpointer /\
               read X19 s = x19 /\ read X20 s = x20 /\ read X21 s = x21 /\
               read X22 s = x22 /\ read X29 s = x29 /\ read X30 s = ra /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add out (word 28))) s =
               word_add wc (word(LENGTH(tls_extensions es))) /\
               read (memory :> bytes32(word_add out (word 32))) s =
               word(MAX (val hwm) (val wc + LENGTH(tls_extensions es))) /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val wc)),
                      LENGTH(tls_extensions es))) s =
               tls_extensions es)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65696),
                                      65696);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_ELJ_VAL2 = prove(`val(word 2:byte) = 2`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_ELJ_EXIT = prove
 (S2N_ELJ_EXIT_STMT,
  let call_tac =
    SUBGOAL_THEN
     `val(wcn:int32) - val(wc:int32) - 2 = LENGTH(l:byte list) /\
      ~(val wcn < val wc + 2) /\ ~(val wc < val(rc:int32)) /\
      val wc + 2 + LENGTH l <= MAX (val(hwm:int32)) (val wc + 2 + LENGTH l) /\
      MAX (val hwm) (val wc + 2 + LENGTH l) <= val(bsize:int32)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MAX] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    S2N_ELJ_SIM S2N_ELJ_VECTOR_SIZE
     [`word_add (word_sub stackpointer (word 80)) (word 64):int64`;
      `out:int64`; `wc:int32`; `bdata:int64`; `bsize:int32`; `rc:int32`;
      `wcn:int32`; `hwmn:int32`; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 3 THEN
    S2N_ELJ_RUN_TAC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              tls_extensions; LENGTH_TLS_VECTOR] THEN
  STRIP_TAC THEN
  ABBREV_TAC `l = tls_list tls_extension es` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ELJ_SLOT_NONZERO) THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word(val(wc:int32) + 2 + LENGTH(l:byte list)):int32) =
                val wc + 2 + LENGTH l` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELJ_VAL_WORD32 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word(MAX (val(hwm:int32))
                  (val(wc:int32) + 2 + LENGTH(l:byte list))):int32) =
                MAX (val hwm) (val wc + 2 + LENGTH l)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELJ_VAL_MAX32 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add wc (word (2 + LENGTH(l:byte list))) =
                word(val(wc:int32) + 2 + LENGTH l)` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  ABBREV_TAC `wcn:int32 = word(val(wc:int32) + 2 + LENGTH(l:byte list))` THEN
  ABBREV_TAC `hwmn:int32 = word(MAX (val(hwm:int32))
                  (val(wc:int32) + 2 + LENGTH(l:byte list)))` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_ELJ_EXEC (1--2) THEN
  SUBGOAL_THEN `~(65536 <= LENGTH(l:byte list))` ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH(l:byte list) < 2 EXP 16` THEN ARITH_TAC;
    ALL_TAC] THEN
  call_tac THEN
  MP_TAC(SPECL [`bdata:int64`; `wc:int32`; `word 2:byte`; `wcn:int32`;
                `l:byte list`; `s8:armstate`]
    S2N_STUFFER_WRITE_VECTOR_SIZE_TLS_VECTOR) THEN
  ASM_REWRITE_TAC[S2N_ELJ_VAL2; ADD_SUB2] THEN DISCH_TAC THEN
  S2N_ELJ_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)
(* The loop. Its frame, its invariant at 0x44844 (the start of the call of   *)
(* s2n_extension_send for the type i, with the allocator's state h, the      *)
(* kex_params kx, the data d of the types before i and the flags fl of the   *)
(* stuffer, and the constant data of the list given by the predicate CT of   *)
(* the state, which the frame preserves, and the value k0 of the decoder ko  *)
(* of AWS-LC's region), and the end of the function (the return, with the    *)
(* result and the extensions written, or -1).                                *)
(* ------------------------------------------------------------------------- *)

let s2n_elj_frame_gcc13_O2 = new_definition
 `s2n_elj_frame_gcc13_O2 (stackpointer:int64) (bdata:int64) (bsize:int32)
    (wc:int32) (out:int64) (conn:int64) (ka:int64) (kl:num) (tlsb:int64)
    (regions:(int64#num)list) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65696),65696);
              memory :> bytes(word_add bdata (word(val wc)),
                              val bsize - val wc);
              memory :> bytes(word_add out (word 28),9);
              memory :> bytes(word_add conn (word 80),3);
              memory :> bytes(word_add conn (word 592),440);
              memory :> bytes(ka,kl);
              memory :> bytes(tlsb,libs2n_tls_size)] ,,
   MAYCHANGE (MAP (\r. memory :> bytes r) regions)`;;

let s2n_elj_inv_gcc13_O2 = new_definition
 `s2n_elj_inv_gcc13_O2 (pc:num) (stackpointer:int64) (L:int64) (out:int64)
    (conn:int64) (ins:bool) (cc:num) (iana:num->int16) (resp:num->byte)
    (minv:num->int16) (b:num->bool) (av:byte) (rcv:num) (snt:num)
    (bdata:int64) (bsize:int32) (rc:int32) (wc:int32) (hwm:int32)
    (tga:int64) (mmf:int64) (msf:int64) (dv:num) (ea:int64) (el:num)
    (ev:num) (xa:int64) (xl:num) (xv:num) (ka:int64) (kl:num) (ko:num->K)
    (k0:K) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (LV:(int64#num)list)
    (blocks:(int64#num)list) (cont:int64#num->num) (PS:num->num->bool)
    (D:num->byte list->bool) (l:num->num) (n:num) (CT:armstate->bool)
    (ra:int64) (x19:int64) (x20:int64) (x21:int64) (x22:int64) (x29:int64)
    (J:num->byte list->num->num->num->num->bool) (kx0:num) (m0:num)
    (fl0:byte)
    (i:num) (h:H) (kx:num) (d:num->byte list) (fl:byte) =
   \s. i < n /\ PS i kx /\ kx < 2 EXP (8 * 440) /\
       (!bb. MEM bb LV ==> MEM bb (live h)) /\
       (!j. j < i /\
            s2n_els_sent_gcc13_O2 (iana j) (resp j) (minv j) (b j) av rcv
            ==> D j (d j) /\ LENGTH(d j) = l j) /\
       aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
       read PC s = word(pc + 0x44844) /\
       read SP s = word_sub stackpointer (word 80) /\
       read X0 s = L /\ read X19 s = word i /\ read X20 s = out /\
       read X21 s = word_add (word_sub stackpointer (word 80)) (word 64) /\
       read X22 s = conn /\
       read (memory :> bytes64(word_sub stackpointer (word 80))) s = x29 /\
       read (memory :> bytes64(word_add
         (word_sub stackpointer (word 80)) (word 8))) s = ra /\
       read (memory :> bytes64(word_add
         (word_sub stackpointer (word 80)) (word 16))) s = x19 /\
       read (memory :> bytes64(word_add
         (word_sub stackpointer (word 80)) (word 24))) s = x20 /\
       read (memory :> bytes64(word_add
         (word_sub stackpointer (word 80)) (word 32))) s = x21 /\
       read (memory :> bytes64(word_add
         (word_sub stackpointer (word 80)) (word 40))) s = x22 /\
       read (memory :> bytes64(word_add
         (word_sub stackpointer (word 80)) (word 56))) s = L /\
       read (memory :> bytes64(word_add
         (word_sub stackpointer (word 80)) (word 64))) s = out /\
       read (memory :> bytes32(word_add
         (word_sub stackpointer (word 80)) (word 72))) s = wc /\
       read (memory :> bytes8(word_add
         (word_sub stackpointer (word 80)) (word 76))) s = word 2 /\
       CT s /\
       read (memory :> bytes(conn,4280)) s =
       s2n_esg_conn_gcc13_O2 ins
        (s2n_extension_send_put_gcc13_O2 cc 80 3
          (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt i))
        kx
        (word(val wc + 2 +
              LENGTH(tls_list tls_extension
                      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i))))
        (word(MAX (val hwm)
              (val wc + 2 +
               LENGTH(tls_list tls_extension
                       (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)))))
        fl /\
       read (memory :> bytes(word_add conn (word 80),3)) s =
       s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt i /\
       read (memory :> bytes64 out) s = bdata /\
       read (memory :> bytes32(word_add out (word 8))) s = bsize /\
       read (memory :> bytes32(word_add out (word 24))) s = rc /\
       read (memory :> bytes32(word_add out (word 28))) s =
       word(val wc + 2 +
            LENGTH(tls_list tls_extension
                    (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i))) /\
       read (memory :> bytes32(word_add out (word 32))) s =
       word(MAX (val hwm)
             (val wc + 2 +
              LENGTH(tls_list tls_extension
                      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)))) /\
       read (memory :> bytes8(word_add out (word 36))) s = fl /\
       s2n_els_flok_gcc13_O2 iana resp minv b d av rcv i fl0 fl /\
       read (memory :> bytelist(word_add bdata (word(val wc + 2)),
         LENGTH(tls_list tls_extension
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)))) s =
       tls_list tls_extension
        (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i) /\
       read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
       read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
       read (memory :> bytes64(word(pc + got_memset))) s = msf /\
       read (memory :> bytes8
              (word(pc + data_s_s2n_stack_traces_enabled))) s = word 0 /\
       read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
       dv /\
       read (memory :> bytes(ea,el)) s = ev /\
       read (memory :> bytes(xa,xl)) s = xv /\
       ko (read (memory :> bytes(ka,kl)) s) = k0 /\
       s2n_elsj_gcc13_O2 J iana resp minv b d av rcv i kx0 m0 kx
        (read (memory :> bytes(ka,kl)) s) /\
       heap_repr h s /\
       ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks`;;

let s2n_elj_final_gcc13_O2 = new_definition
 `s2n_elj_final_gcc13_O2 (stackpointer:int64) (out:int64) (conn:int64)
    (iana:num->int16) (resp:num->byte) (minv:num->int16) (b:num->bool)
    (av:byte) (rcv:num) (snt:num) (bdata:int64) (wc:int32) (hwm:int32)
    (ka:int64) (kl:num) (ko:num->K) (k0:K)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (LV:(int64#num)list) (blocks:(int64#num)list) (cont:int64#num->num)
    (PS:num->num->bool) (D:num->byte list->bool) (l:num->num) (n:num)
    (ra:int64) (x19:int64) (x20:int64) (x21:int64) (x22:int64)
    (x29:int64) (J:num->byte list->num->num->num->num->bool) (kx0:num)
    (m0:num) (fl0:byte) =
   \s. read PC s = ra /\ read SP s = stackpointer /\
       read X19 s = x19 /\ read X20 s = x20 /\ read X21 s = x21 /\
       read X22 s = x22 /\ read X29 s = x29 /\ read X30 s = ra /\
       ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
       (?h'. heap_repr h' s /\ (!bb. MEM bb LV ==> MEM bb (live h'))) /\
       ko (read (memory :> bytes(ka,kl)) s) = k0 /\
       (?kx'. read (memory :> bytes(word_add conn (word 592),440)) s =
              kx' /\ PS n kx') /\
       ((?d. (!j. j < n /\
                  s2n_els_sent_gcc13_O2 (iana j) (resp j) (minv j) (b j)
                   av rcv
                  ==> D j (d j) /\ LENGTH(d j) = l j) /\
             read X0 s = word 0 /\
             read (memory :> bytes32(word_add out (word 28))) s =
             word_add wc
              (word(LENGTH(tls_extensions
                     (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)))) /\
             read (memory :> bytes32(word_add out (word 32))) s =
             word(MAX (val hwm)
               (val wc + LENGTH(tls_extensions
                     (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)))) /\
             read (memory :> bytes8(word_add out (word 36))) s =
             (if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n = []
              then fl0 else word_and fl0 (word 251)) /\
             read (memory :> bytelist(word_add bdata (word(val wc)),
               LENGTH(tls_extensions
                (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)))) s =
             tls_extensions
              (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n) /\
             read (memory :> bytes(word_add conn (word 80),3)) s =
             s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n /\
             s2n_elsj_gcc13_O2 J iana resp minv b d av rcv n kx0 m0
              (read (memory :> bytes(word_add conn (word 592),440)) s)
              (read (memory :> bytes(ka,kl)) s)) \/
        read X0 s = word 0xffffffff)`;;

(* ------------------------------------------------------------------------- *)
(* The chain of the properties PS of the kex_params, and the extensions of   *)
(* the first i types, which depend only on the data of those types.          *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_PS_CHAIN = prove
 (`!(PS:num->num->bool) n.
     (!j. j < n ==> !x. PS j x ==> PS (SUC j) x)
     ==> !k j x. j + k <= n /\ PS j x ==> PS (j + k) x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `j + k <= n /\ j + k < n` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `j + SUC k <= n` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

let S2N_ELJ_PS_LE = prove
 (`!(PS:num->num->bool) n j k x.
     (!j. j < n ==> !x. PS j x ==> PS (SUC j) x) /\
     j <= k /\ k <= n /\ PS j x
     ==> PS k x`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_ELJ_PS_CHAIN) THEN
  DISCH_THEN(MP_TAC o SPECL [`k - j:num`; `j:num`; `x:num`]) THEN
  ASM_SIMP_TAC[ARITH_RULE `j <= k ==> j + k - j = k`]);;

let S2N_ELJ_EXTS_AGREE = prove
 (`!iana resp minv b d d' av rcv i.
     (!j. j < i ==> d' j = d j)
     ==> s2n_els_exts_gcc13_O2 iana resp minv b d' av rcv i =
         s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  REWRITE_TAC[LT] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* The data with that of the type i replaced by x                            *)

let S2N_ELJ_EXTS_UPDATE = prove
 (`!iana resp minv b d x av rcv i.
     s2n_els_exts_gcc13_O2 iana resp minv b
      (\j. if j = i then x else d j) av rcv (SUC i) =
     APPEND (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)
            (if s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv
             then [iana i,x] else [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_els_exts_gcc13_O2] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_ELJ_EXTS_AGREE THEN
  SIMP_TAC[ARITH_RULE `j < i ==> ~(j = i)`]);;

let S2N_ELJ_FL_NEXT_SENT = prove
 (`!iana resp minv b d x av rcv i fl0 fl fl'.
     s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv /\
     s2n_els_flok_gcc13_O2 iana resp minv b d av rcv i fl0 fl /\
     s2n_els_flc_gcc13_O2 T fl fl'
     ==> s2n_els_flok_gcc13_O2 iana resp minv b
          (\j. if j = i then x else d j) av rcv (SUC i) fl0 fl'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_els_flok_gcc13_O2; s2n_els_flc_gcc13_O2;
              S2N_ELJ_EXTS_UPDATE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
  ASM_CASES_TAC `s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i = []` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let S2N_ELJ_FL_NEXT_NOTSENT = prove
 (`!iana resp minv b d x av rcv i fl0 fl fl'.
     ~(s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv) /\
     s2n_els_flok_gcc13_O2 iana resp minv b d av rcv i fl0 fl /\
     s2n_els_flc_gcc13_O2 F fl fl'
     ==> s2n_els_flok_gcc13_O2 iana resp minv b
          (\j. if j = i then x else d j) av rcv (SUC i) fl0 fl'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_els_flok_gcc13_O2; s2n_els_flc_gcc13_O2;
              S2N_ELJ_EXTS_UPDATE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[APPEND_NIL]);;

(* ------------------------------------------------------------------------- *)
(* The chained relation s2n_elsj_gcc13_O2 of the first i types depends only  *)
(* on the data of those types, and one more type i (sent, with the data x,   *)
(* or not) extends it.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_ELSJ_AGREE = prove
 (`!J iana resp minv b (d:num->byte list) d' av rcv i.
     (!j. j < i ==> d' j = d j)
     ==> !kx0 m0 kx m.
           s2n_elsj_gcc13_O2 J iana resp minv b d' av rcv i kx0 m0 kx m <=>
           s2n_elsj_gcc13_O2 J iana resp minv b d av rcv i kx0 m0 kx m`,
  MAP_EVERY X_GEN_TAC [`J:num->byte list->num->num->num->num->bool`;
    `iana:num->int16`; `resp:num->byte`; `minv:num->int16`; `b:num->bool`;
    `d:num->byte list`; `d':num->byte list`; `av:byte`; `rcv:num`] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[s2n_elsj_gcc13_O2];
    DISCH_TAC THEN
    SUBGOAL_THEN `!j. j < i ==> (d':num->byte list) j = d j` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `j < i` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(d':num->byte list) i = d i` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th -> concl th =
        `!j. j < SUC i ==> (d':num->byte list) j = d j`)) THEN
      REWRITE_TAC[LT];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && is_forall(rand(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[s2n_elsj_gcc13_O2] THEN ASM_REWRITE_TAC[]]);;

let S2N_ELJ_ELSJ_STEP = prove
 (`!J iana resp minv b (d:num->byte list) (x:byte list) av rcv i kx0 m0 kx m
    kx' m'.
     s2n_elsj_gcc13_O2 J iana resp minv b d av rcv i kx0 m0 kx m /\
     (if s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv
      then J i x kx kx' m m' else kx' = kx /\ m' = m)
     ==> s2n_elsj_gcc13_O2 J iana resp minv b (\j. if j = i then x else d j)
          av rcv (SUC i) kx0 m0 kx' m'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_elsj_gcc13_O2] THEN
  MAP_EVERY EXISTS_TAC [`kx:num`; `m:num`] THEN
  MP_TAC(SPECL [`J:num->byte list->num->num->num->num->bool`;
                `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `b:num->bool`; `d:num->byte list`;
                `\j. if j = i then (x:byte list) else (d:num->byte list) j`;
                `av:byte`; `rcv:num`; `i:num`] S2N_ELJ_ELSJ_AGREE) THEN
  ANTS_TAC THENL
   [SIMP_TAC[ARITH_RULE `j < i ==> ~(j = i)`]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`kx0:num`; `m0:num`; `kx:num`; `m:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* One iteration: from the invariant for the type i, either the end of the   *)
(* function or the invariant for the type i + 1, for some allocator's state, *)
(* kex_params, data and flags.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_LOOP_HYPS =
 `aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
  aligned 16 stackpointer /\ 65696 <= val stackpointer /\ n < 256 /\
  allocator_model regions align (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H) /\
  (!bb. MEM bb blocks ==> MEM bb (LV:(int64#num)list)) /\
  tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
  memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
  (!j. j < n
       ==> s2n_extension_send_should_send_gcontract_gcc13_O2 (shouldf j)
            pc tga mmf msf tlsb ea el ev xa xl xv ins conn
            (s2n_extension_send_put_gcc13_O2 cc 80 3
              (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
            (PS j) (b j) /\
           s2n_extension_send_send_jcontract_gcc13_O2 (sendf j) 65536 pc
            tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions
            heap_repr live ins conn
            (s2n_extension_send_put_gcc13_O2 cc 80 3
              (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
            (PS j) (PS (SUC j)) (l j) (D j) (J j) /\
           (!x. PS j x ==> PS (SUC j) x) /\
           MEM (iana j) s2n_supported_extensions_gcc13_O2 /\
           ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
           ~(sendf j = word 0)) /\
  ~(conn = word 0) /\ val conn + 4280 <= 2 EXP 64 /\
  ~(out = word 0) /\ ~(bdata = word 0) /\
  word(s2n_extension_send_bytes_gcc13_O2 cc 163 1) = av /\
  s2n_extension_send_bytes_gcc13_O2 cc 83 3 = rcv /\
  cc < 2 EXP (8 * 4280) /\
  val(rc:int32) <= val wc /\ val wc <= val(hwm:int32) /\
  val hwm <= val bsize /\
  val wc + 2 + s2n_elsg_room_gcc13_O2 l n <= val bsize /\
  s2n_elsg_room_gcc13_O2 l n < 2 EXP 16 /\
  val bdata + val bsize <= 2 EXP 64 /\
  (if ins then out = word_add conn (word 1872)
   else nonoverlapping (out,40) (conn,4280)) /\
  (!s s'. CT s /\
          s2n_elj_frame_gcc13_O2 stackpointer bdata bsize wc out conn ka kl
           tlsb regions s s'
          ==> CT s') /\
  (!s. CT s
       ==> read (memory :> bytes64 L) s = arr /\
           read (memory :> bytes8(word_add L (word 8))) s = word n /\
           (!i. i < 60
                ==> read (memory :> bytes8
                           (word(pc + data_s2n_extension_ianas_to_ids + i)))
                         s =
                    word(s2n_extension_id_gcc13_O2(word i))) /\
           (!j. j < n
                ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s =
                    tys j /\
                    read (memory :> bytes16(tys j)) s = iana j /\
                    read (memory :> bytes8(word_add (tys j) (word 2))) s =
                    resp j /\
                    read (memory :> bytes16(word_add (tys j) (word 4))) s =
                    minv j /\
                    read (memory :> bytes64(word_add (tys j) (word 8))) s =
                    sendf j /\
                    read (memory :> bytes64(word_add (tys j) (word 24))) s =
                    shouldf j)) /\
  ALLPAIRS nonoverlapping
   [word 0,4096; word pc,libs2n_size;
    word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
    tlsb,libs2n_tls_size; ka,kl;
    word_sub stackpointer (word 65696),65696;
    conn,4280; out,40; bdata,val bsize]
   regions /\
  ALL (nonoverlapping (word_sub stackpointer (word 65696),65696))
   [word 0,4096; word pc,libs2n_size;
    word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
    tlsb,libs2n_tls_size; ka,kl; conn,4280; out,40; bdata,val bsize] /\
  ALL (nonoverlapping (tlsb,libs2n_tls_size))
   [word 0,4096; word pc,libs2n_size;
    word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
    conn,4280; out,40; bdata,val bsize] /\
  ALL (nonoverlapping (ka,kl))
   [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
    xa,xl; conn,4280; out,40; bdata,val bsize] /\
  ALL (nonoverlapping (conn,4280))
   [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
    xa,xl] /\
  ALL (nonoverlapping (out,40))
   [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
    xa,xl; bdata,val bsize] /\
  ALL (nonoverlapping (bdata,val bsize))
   [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
    xa,xl; conn,4280] /\
  (!j. j < n
       ==> ALL (nonoverlapping (tys j,40)) regions /\
           ALL (nonoverlapping (tys j,40))
            [word_sub stackpointer (word 65696),65696;
             tlsb,libs2n_tls_size; ka,kl; conn,4280; out,40;
             bdata,val bsize])`;;

let S2N_ELJ_INV_TM =
 `s2n_elj_inv_gcc13_O2 pc stackpointer L out conn ins cc iana resp minv b
   av rcv snt bdata bsize rc wc hwm tga mmf msf dv ea el ev xa xl xv ka kl
   (ko:num->K) (k0:K) (heap_repr:H->armstate->bool) live LV blocks cont PS D
   l n CT ra x19 x20 x21 x22 x29
   (J:num->byte list->num->num->num->num->bool) kx0 m0 (fl0:byte)`;;

let S2N_ELJ_FINAL_TM =
 `s2n_elj_final_gcc13_O2 stackpointer out conn iana resp minv b av rcv snt
   bdata wc hwm ka kl (ko:num->K) (k0:K) (heap_repr:H->armstate->bool) live
   LV blocks cont PS D l n ra x19 x20 x21 x22 x29
   (J:num->byte list->num->num->num->num->bool) kx0 m0 (fl0:byte)`;;

let S2N_ELJ_FRAME_TM =
 `s2n_elj_frame_gcc13_O2 stackpointer bdata bsize wc out conn ka kl tlsb
   regions`;;

let S2N_ELJ_ITER_STMT =
  let inv = S2N_ELJ_INV_TM and fin = S2N_ELJ_FINAL_TM
  and fr = S2N_ELJ_FRAME_TM in
  let mk_inv i h kx d fl = list_mk_comb(inv,[i;h;kx;d;fl]) in
  let s = `s:armstate` in
  let post = mk_abs(s,mk_disj(mk_comb(fin,s),
    list_mk_exists([`h1:H`;`kx1:num`;`d1:num->byte list`;`fl1:byte`],
      mk_comb(mk_inv `SUC i` `h1:H` `kx1:num` `d1:num->byte list`
                `fl1:byte`,s)))) in
  let concl = list_mk_icomb "ensures"
    [`arm`; mk_inv `i:num` `h:H` `kx:num` `d:num->byte list` `fl:byte`;
     post; fr] in
  let vs = [`i:num`;`h:H`;`kx:num`;`d:num->byte list`;`fl:byte`] in
  let body = list_mk_forall(vs,mk_imp(S2N_ELJ_LOOP_HYPS,concl)) in
  list_mk_forall(sort (<) (frees body),body);;

let S2N_ELJ_LOOP_STMT =
  let inv = S2N_ELJ_INV_TM and fin = S2N_ELJ_FINAL_TM
  and fr = S2N_ELJ_FRAME_TM in
  let mk_inv i h kx d fl = list_mk_comb(inv,[i;h;kx;d;fl]) in
  let concl = list_mk_icomb "ensures"
    [`arm`; mk_inv `i:num` `h:H` `kx:num` `d:num->byte list` `fl:byte`;
     fin; fr] in
  let inner = list_mk_forall([`k:num`;`i:num`;`h:H`;`kx:num`;
                              `d:num->byte list`;`fl:byte`],
                mk_imp(`i + k + 1 = n`,concl)) in
  let body = mk_imp(S2N_ELJ_LOOP_HYPS,inner) in
  list_mk_forall(sort (<) (frees body),body);;
(* ------------------------------------------------------------------------- *)
(* Tactics for the iteration: the constant data CT at a state from CT at an  *)
(* earlier one and the frame since (which the loop frame subsumes), its      *)
(* facts at a state, a call (with the tactics of utils/alloc_call.ml) that   *)
(* also carries CT across, and the hypotheses about the type i.              *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_IS_CT_PRES th =
  is_forall(concl th) &&
  can (find_term ((=) `CT:armstate->bool`)) (concl th) &&
  can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elj_frame_gcc13_O2")) (concl th);;

(* A goal F s s' for a frame F with the owned regions, from an assumption    *)
(* R s s' whose frame R it subsumes                                          *)

let S2N_ELJ_FRAME_FROM_TAC =
  let pth = prove
   (`(R:armstate->armstate->bool) s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  W(fun (asl,w) ->
    let f = rator(rator w) in
    let idem_th = S2N_ELJA_FRAME_IDEMPOT_RULE f in
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP pth o
                check (maychange_term o concl)) THEN
    REWRITE_TAC[ETA_AX] THEN
    S2N_ELJA_ALLOC_SUBSUMED_TAC idem_th);;

let S2N_ELJ_CT_FRAME_TAC sb sv =
  FIRST_ASSUM(MATCH_MP_TAC o check S2N_ELJ_IS_CT_PRES) THEN
  EXISTS_TAC sb THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[s2n_elj_frame_gcc13_O2;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_ELJ_FRAME_FROM_TAC];;

let S2N_ELJ_CT_NOW_TAC sv =
  W(fun (asl,w) ->
    let ctv = `CT:armstate->bool` in
    let sbs = mapfilter (fun (_,th) -> match concl th with
        Comb(c,s) when c = ctv -> s | _ -> failwith "") asl in
    if mem sv sbs then ALL_TAC else
    let has_frame sb = exists (fun (_,th) -> maychange_term(concl th) &&
      (match concl th with Comb(Comb(_,a),b) -> a = sb && b = sv
                         | _ -> false)) asl in
    let sb = find has_frame sbs in
    SUBGOAL_THEN (mk_comb(ctv,sv)) ASSUME_TAC THENL
     [S2N_ELJ_CT_FRAME_TAC sb sv; ALL_TAC]);;

let S2N_ELJ_CT_FACTS_TAC sv =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `CT:armstate->bool`)) (concl th) &&
       not(S2N_ELJ_IS_CT_PRES th)
    then MP_TAC(SPEC sv th) else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

(* The call of the theorem subth at the state s(n-1) (as S2N_ELJA_SUB_TAC), *)
(* with CT carried to s(n) by the frame of the call                          *)

let S2N_ELJA_SUB_CT_TAC (execth,subth) =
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
    S2N_ELJ_CT_NOW_TAC sv THEN
    S2N_ELJA_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_ELJA_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_ELJA_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_CT_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN (mk_comb(`CT:armstate->bool`,sv')) ASSUME_TAC THENL
     [S2N_ELJ_CT_FRAME_TAC sv sv'; ALL_TAC] THEN
    S2N_ELJA_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_ELJA_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;
(* The hypotheses about the type i, and the facts before the simulation      *)

let S2N_ELJ_SPEC_I_TAC =
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
            "s2n_extension_send_send_jcontract_gcc13_O2")) (concl th)
    then MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th)
    then MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[ALL] THEN STRIP_TAC];;

let S2N_ELJ_ITER_SETUP_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_elj_inv_gcc13_O2; s2n_elj_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[ENSURES_CONSTANT_PRECONDITION_CONJUNCTS] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `i < 256` ASSUME_TAC THENL
   [UNDISCH_TAC `i < n` THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_ELJ_SPEC_I_TAC THEN
  (* The fields of the stuffer before the write cursor are apart from the  *)
  (* bitmap and the kex_params of the connection                           *)
  SUBGOAL_THEN
   `nonoverlapping (out:int64,40) (word_add conn (word 80),3) /\
    nonoverlapping (out:int64,40) (word_add conn (word 592),440)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_CASES_TAC `ins:bool` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
      CONJ_TAC THEN NONOVERLAPPING_TAC;
      CONJ_TAC THEN NONOVERLAPPING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n ==> !x. (PS:num->num->bool) j x ==> PS (SUC j) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
              "s2n_extension_send_send_jcontract_gcc13_O2")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))));
    ALL_TAC] THEN
  (* The bound of the bytes so far, and of the room left for the type i *)
  MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `b:num->bool`; `d:num->byte list`; `av:byte`; `rcv:num`;
                `l:num->num`; `i:num`] S2N_ELJ_ROOM_BOUND) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term ((=) `D:num->byte list->bool`)) (concl th) &&
        not(can (find_term (fun t -> is_const t && fst(dest_const t) =
              "s2n_extension_send_send_jcontract_gcc13_O2")) (concl th))
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`l:num->num`; `i:num`; `n:num`] S2N_ELJ_ROOM_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `pre = tls_list tls_extension
                     (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)` THEN
  ABBREV_TAC `sn = s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt i` THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `val(wc:int32) + 2 + LENGTH(pre:byte list) + 4 + (l:num->num) i <=
    val(bsize:int32) /\
    (l:num->num) i < 2 EXP 16`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`LENGTH(pre:byte list) <= s2n_elsg_room_gcc13_O2 l i`;
      `s2n_elsg_room_gcc13_O2 l i + 4 + (l:num->num) i <=
       s2n_elsg_room_gcc13_O2 l n`;
      `val(wc:int32) + 2 + s2n_elsg_room_gcc13_O2 l n <= val(bsize:int32)`;
      `s2n_elsg_room_gcc13_O2 l n < 2 EXP 16`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(val(wc:int32) + 2 + LENGTH(pre:byte list)):int32) =
                val wc + 2 + LENGTH pre` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELJ_VAL_WORD32 THEN
    MAP_EVERY UNDISCH_TAC
     [`val(wc:int32) + 2 + LENGTH(pre:byte list) + 4 + (l:num->num) i <=
       val(bsize:int32)`;
      `val(bsize:int32) < 2 EXP 32`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(MAX (val(hwm:int32))
                  (val(wc:int32) + 2 + LENGTH(pre:byte list))):int32) =
                MAX (val hwm) (val wc + 2 + LENGTH pre)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELJ_VAL_MAX32 THEN
    MAP_EVERY UNDISCH_TAC
     [`val(wc:int32) + 2 + LENGTH(pre:byte list) + 4 + (l:num->num) i <=
       val(bsize:int32)`;
      `val(bsize:int32) < 2 EXP 32`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `wci = word(val(wc:int32) + 2 + LENGTH(pre:byte list)):int32` THEN
  ABBREV_TAC `hwmi = word(MAX (val(hwm:int32))
                  (val(wc:int32) + 2 + LENGTH(pre:byte list))):int32` THEN
  SUBGOAL_THEN
   `val(rc:int32) <= val(wci:int32) /\ val wci <= val(hwmi:int32) /\
    val hwmi <= val(bsize:int32) /\
    val wci + 4 + (l:num->num) i <= val bsize /\
    (val(wc:int32) + 2) + LENGTH(pre:byte list) = val wci /\
    val wc <= val wc + 2 /\
    65616 <= val(word_sub stackpointer (word 80):int64)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`val(rc:int32) <= val(wc:int32)`] THEN
      ARITH_TAC;
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(hwm:int32) <= val(bsize:int32)`;
        `val(wc:int32) + 2 + LENGTH(pre:byte list) + 4 + (l:num->num) i <=
         val(bsize:int32)`] THEN
      REWRITE_TAC[MAX] THEN ARITH_TAC;
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `val(wc:int32) + 2 + LENGTH(pre:byte list) + 4 + (l:num->num) i <=
        val(bsize:int32)` THEN ARITH_TAC;
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ARITH_TAC;
      REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `65696 <= val(stackpointer:int64)` THEN
      COND_CASES_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!bb. MEM bb blocks ==> MEM bb ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [X_GEN_TAC `bb:int64#num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
      `!bb. MEM bb LV ==> MEM bb ((live:H->(int64#num)list) h)`)) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
      `!bb. MEM bb blocks ==> MEM bb (LV:(int64#num)list)`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;
(* The facts of the type i at the state s from CT                            *)

let S2N_ELJ_TYPE_FACTS_TAC sv =
  S2N_ELJ_CT_FACTS_TAC sv THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
     can (find_term ((=) `tys:num->int64`)) (concl th) &&
     vfree_in sv (concl th)
    then MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

(* From the invariant to the call of s2n_extension_send for the type i       *)

let S2N_ELJ_BODY_TAC =
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `mki = read (memory :> bytes(ka:int64,kl:num)) s0` THEN
  S2N_ELJ_TYPE_FACTS_TAC `s0:armstate` THEN
  ABBREV_TAC `ty = (tys:num->int64) i` THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add arr
                  (word (8 * val (word i:int64))))) s0 = ty`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `val(word i:int64) = i` SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 256` THEN ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ELJ_READ_BOUND3 o
    check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      `read (memory :> bytes(word_add conn (word 80),3)) s0`)) THEN
  S2N_ELJ_SNAP0_TAC THEN
  ARM_STEPS_TAC S2N_ELJ_EXEC (1--6) THEN
  S2N_ELJ_CT_NOW_TAC `s6:armstate` THEN
  S2N_ELJ_TYPE_FACTS_TAC `s6:armstate` THEN
  FIRST_ASSUM(fun th -> if concl th = `(tys:num->int64) i = ty` then
    RULE_ASSUM_TAC(fun th' ->
      if concl th' = concl th then th' else REWRITE_RULE[th] th')
  else NO_TAC);;

let S2N_ELJ_CALL_TAC =
  S2N_ELJA_SUB_CT_TAC (S2N_ELJ_EXEC, S2N_ELJ_SEND_CALL)
   [`ty:int64`; `conn:int64`; `out:int64`; `ins:bool`;
    `(iana:num->int16) i`; `(resp:num->byte) i`; `(minv:num->int16) i`;
    `(sendf:num->int64) i`; `(shouldf:num->int64) i`; `cc:num`; `kx:num`;
    `av:byte`; `rcv:num`; `sn:num`; `(b:num->bool) i`;
    `(PS:num->num->bool) i`; `(PS:num->num->bool) (SUC i)`;
    `(l:num->num) i`; `(D:num->byte list->bool) i`;
    `(J:num->byte list->num->num->num->num->bool) i`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wci:int32`; `hwmi:int32`; `fl:byte`;
    `val(wc:int32)`; `val(wc:int32) + 2`; `pre:byte list`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`; `xl:num`;
    `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`; `mki:num`;
    `regions:(int64#num)list`;
    `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
    `free:H->int64->H`] 7;;
(* The outcomes of the call: the conditional of its postcondition split on   *)
(* whether the type i is sent                                                *)

let S2N_ELJ_SENT_I =
  `s2n_els_sent_gcc13_O2 ((iana:num->int16) i) ((resp:num->byte) i)
    ((minv:num->int16) i) ((b:num->bool) i) av rcv`;;

let S2N_ELJ_OUTCOME_TAC =
  ASM_CASES_TAC S2N_ELJ_SENT_I THEN
  FIRST_X_ASSUM(fun th -> if is_cond(concl th) then MP_TAC th else NO_TAC) THEN
  W(fun (asl,w) ->
    REWRITE_TAC[snd(find (fun (_,th) -> concl th = S2N_ELJ_SENT_I ||
                                       concl th = mk_neg S2N_ELJ_SENT_I)
                         asl)]) THEN
  STRIP_TAC;;

(* The relation J of the outcome of the call (with the contents of AWS-LC's *)
(* region read at the state after it) is carried across the steps as a fact *)
(* about the value m' of the region, and the relation of the first i + 1    *)
(* types follows from that of the first i and the outcome.                  *)

let S2N_ELJ_J_TAC =
  W(fun (asl,w) ->
    let is_j th = match strip_comb(concl th) with
        (Var("J",_),[_;_;_;_;_;_]) -> true | _ -> false in
    let jth = snd(find (fun (_,th) -> is_j th) asl) in
    let m = el 5 (snd(strip_comb(concl jth))) in
    let eq = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = m) asl) in
    ASSUME_TAC(REWRITE_RULE[eq] jth) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl jth)));;

let S2N_ELJ_REL_FACT_TAC sent =
  W(fun (asl,w) ->
    let is_j th = match strip_comb(concl th) with
        (Var("J",_),[_;_;_;_;_;_]) -> true | _ -> false in
    let x,wit,kxp =
      if sent then
        let jth = snd(find (fun (_,th) -> is_j th) asl) in
        let args = snd(strip_comb(concl jth)) in
        el 1 args, el 5 args, `kx':num`
      else `(d:num->byte list) i`,`mki:num`,`kx:num` in
    let tm = vsubst [x,`x:byte list`; wit,`wit:num`; kxp,`kxp:num`]
     `s2n_elsj_gcc13_O2 J iana resp minv b (\j. if j = i then x else d j) av
        rcv (SUC i) kx0 m0 kxp wit` in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_ELJ_ELSJ_STEP THEN
      MAP_EVERY EXISTS_TAC [`kx:num`; `mki:num`] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC]);;

(* The test of the loop after a call that succeeded                          *)

let S2N_ELJ_PCREW_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct
      then ASSUME_TAC(REWRITE_RULE ths th) else NO_TAC));;

let S2N_ELJ_LE_TAC =
  FIRST_ASSUM(fun th -> if concl th = `n < 256` then
    FIRST_ASSUM(fun th2 -> if concl th2 = `i < 256` then
      S2N_ELJ_PCREW_TAC[MATCH_MP S2N_ELJ_LE (CONJ th th2)] else NO_TAC)
    else NO_TAC);;

let S2N_ELJ_TEST_TAC =
  ARM_STEPS_TAC S2N_ELJ_EXEC (8--9) THEN
  S2N_ELJ_CT_NOW_TAC `s9:armstate` THEN
  S2N_ELJ_CT_FACTS_TAC `s9:armstate` THEN
  ARM_STEPS_TAC S2N_ELJ_EXEC (10--12) THEN
  S2N_ELJ_LE_TAC;;
(* The ghosts of the end: the allocator's state at the state s (whose live   *)
(* blocks include LV, through those of h), and the kex_params, of PS n when  *)
(* they are of PS (SUC i)                                                    *)

let S2N_ELJ_HEAP_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(snd(dest_exists w))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s') -> s' = s | _ -> false) asl) in
    let hv = rand(rator(concl hth)) in
    EXISTS_TAC hv THEN CONJ_TAC THENL
     [ACCEPT_TAC hth;
      X_GEN_TAC `bb:int64#num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        match concl th with
          Comb(Const("!",_),Abs(_,Comb(Comb(Const("==>",_),_),
               Comb(Comb(Const("MEM",_),_),Comb(_,hv'))))) -> hv' = hv
        | _ -> false)) THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
        `!bb. MEM bb LV ==> MEM bb ((live:H->(int64#num)list) h)`)) THEN
      FIRST_ASSUM ACCEPT_TAC]);;

let S2N_ELJ_PS_STEP =
  `!j. j < n ==> !x. (PS:num->num->bool) j x ==> PS (SUC j) x`;;

let S2N_ELJ_KEX_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(lhand(snd(dest_exists w)))) in
    let kr = mk_comb(`read (memory :> bytes(word_add (conn:int64)
                        (word 592),440))`,s) in
    let kth = snd(find (fun (_,th) -> is_eq(concl th) &&
                         lhand(concl th) = kr) asl) in
    let kv = rand(concl kth) in
    EXISTS_TAC kv THEN CONJ_TAC THENL
     [ACCEPT_TAC kth;
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             MATCH_MP_TAC S2N_ELJ_PS_LE THEN
             MAP_EVERY EXISTS_TAC [`n:num`; `SUC i`] THEN
             REPEAT CONJ_TAC THENL
              [FIRST_ASSUM ACCEPT_TAC;
               UNDISCH_TAC `i < n` THEN ARITH_TAC;
               ARITH_TAC;
               FIRST_ASSUM ACCEPT_TAC]]]);;
(* The end of the function for the error of the call (-1)                    *)

let S2N_ELJ_FINAL_CONJ_TAC =
  FIRST [S2N_ELJ_HEAP_POST_TAC; S2N_ELJ_KEX_POST_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE THEN NO_TAC];;

let S2N_ELJ_ERR_PATH_TAC =
  ARM_STEPS_TAC S2N_ELJ_EXEC (8--13) THEN
  S2N_ELJA_FINAL_TAC `s13:armstate` THEN
  DISJ1_TAC THEN REWRITE_TAC[s2n_elj_final_gcc13_O2] THEN
  REPEAT CONJ_TAC THEN
  FIRST [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         S2N_ELJ_FINAL_CONJ_TAC];;
(* The bytes and the bitmap after the type i, with its data x               *)

let S2N_ELJ_NEXT_BYTES = prove
 (`!iana resp minv b d x av rcv i.
     tls_list tls_extension
      (s2n_els_exts_gcc13_O2 iana resp minv b (\j. if j = i then x else d j)
        av rcv (SUC i)) =
     APPEND (tls_list tls_extension
              (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i))
            (if s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv
             then tls_extension(iana i,x) else [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_ELJ_EXTS_UPDATE; S2N_ELJ_TLS_LIST_APPEND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS_LIST_CLAUSES; APPEND_NIL]);;

let S2N_ELJ_NEXT_SNT = prove
 (`!iana resp minv b av rcv snt i.
     s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt (SUC i) =
     (if s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv
      then (if bit 0 (resp i)
            then s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt i
            else s2n_extension_send_mark_gcc13_O2
                  (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt i)
                  (s2n_extension_id_gcc13_O2 (iana i)))
      else s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_els_snt_gcc13_O2] THEN
  ASM_CASES_TAC
   `s2n_els_sent_gcc13_O2 ((iana:num->int16) i) ((resp:num->byte) i)
     ((minv:num->int16) i) ((b:num->bool) i) (av:byte) (rcv:num)` THEN
  ASM_CASES_TAC `bit 0 ((resp:num->byte) i)` THEN ASM_REWRITE_TAC[]);;

let S2N_ELJ_VAL_BOUND440 = prove
 (`!(a:int64) s. read (memory :> bytes(a,440)) s < 2 EXP (8 * 440)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]);;

(* The data for the next iteration: those of d with x for the type i         *)

let S2N_ELJ_NEXT_D_TAC x =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `j:num = i` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
           FIRST_ASSUM(fun th -> if concl th = mk_neg S2N_ELJ_SENT_I
             then UNDISCH_TAC S2N_ELJ_SENT_I THEN REWRITE_TAC[th]
             else NO_TAC)];
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `D:num->byte list->bool`)) (concl th) &&
      can (find_term ((=) `d:num->byte list`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`j < SUC i`; `~(j:num = i)`] THEN ARITH_TAC];;

(* The facts of the next iteration from the outcome of the call (sent: the  *)
(* extension of the data d' written; otherwise nothing): the bytes, the      *)
(* bitmap and the cursors of the type i + 1                                  *)

let S2N_ELJ_NEXT_FACTS_TAC sent =
  let dd = if sent then `d':byte list` else `(d:num->byte list) i` in
  MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `b:num->bool`; `d:num->byte list`; dd; `av:byte`; `rcv:num`;
                `i:num`] S2N_ELJ_NEXT_BYTES) THEN
  ASM_REWRITE_TAC[APPEND_NIL] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `b:num->bool`; `av:byte`; `rcv:num`; `snt:num`; `i:num`]
          S2N_ELJ_NEXT_SNT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `word(SUC i):int64 = word_add (word i) (word 1)`
  ASSUME_TAC THENL [REWRITE_TAC[ADD1; WORD_ADD]; ALL_TAC] THEN
  (if sent then
     SUBGOAL_THEN
      `word(val(wc:int32) + 2 + LENGTH(pre:byte list) + 4 + (l:num->num) i)
       :int32 = word_add wci (word(4 + l i)) /\
       word(MAX (val(hwm:int32))
             (val(wc:int32) + 2 + LENGTH(pre:byte list) + 4 + l i)):int32 =
       word(MAX (MAX (val hwm) (val wc + 2 + LENGTH pre))
             ((val wc + 2 + LENGTH pre) + 4 + l i))`
     STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL
        [EXPAND_TAC "wci" THEN REWRITE_TAC[GSYM WORD_ADD] THEN
         AP_TERM_TAC THEN ARITH_TAC;
         AP_TERM_TAC THEN REWRITE_TAC[MAX] THEN ARITH_TAC];
       ALL_TAC]
   else ALL_TAC);;

(* The case of the next iteration (the test of the loop false), and of the  *)
(* exit, as cases of the PC                                                  *)

let S2N_ELJ_PC_CASES_TAC =
  ASM_CASES_TAC `n <= i + 1` THEN
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> concl th = `n <= i + 1` ||
                                      concl th = `~(n <= i + 1)`) asl) in
    S2N_ELJ_PCREW_TAC [cth]);;

let S2N_ELJ_CONT_TAC sent =
  let dd = if sent then `d':byte list` else `(d:num->byte list) i` in
  let d1 = mk_abs(`j:num`,mk_cond(`j:num = i`,dd,`(d:num->byte list) j`)) in
  S2N_ELJ_CT_NOW_TAC `s12:armstate` THEN
  S2N_ELJA_FINAL_TAC `s12:armstate` THEN
  DISJ2_TAC THEN
  W(fun (asl,w) ->
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s') -> s' = `s12:armstate`
      | _ -> false) asl) in
    EXISTS_TAC(rand(rator(concl hth)))) THEN
  EXISTS_TAC `kx':num` THEN EXISTS_TAC d1 THEN EXISTS_TAC `fl':byte` THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; S2N_ELJ_LENGTH_EXTENSION] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [UNDISCH_TAC `~(n <= i + 1)` THEN ARITH_TAC;
    FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `kx':num`
      then SUBST1_TAC(SYM th) THEN REWRITE_TAC[S2N_ELJ_VAL_BOUND440] THEN
           NO_TAC
      else NO_TAC);
    X_GEN_TAC `bb:int64#num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      match concl th with
        Comb(Const("!",_),Abs(_,Comb(Comb(Const("==>",_),
             Comb(Comb(Const("MEM",_),_),Comb(_,Var("h",_)))),_))) -> true
      | _ -> false)) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
      `!bb. MEM bb LV ==> MEM bb ((live:H->(int64#num)list) h)`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    S2N_ELJ_NEXT_D_TAC dd THEN NO_TAC;
    (MATCH_MP_TAC(if sent then S2N_ELJ_FL_NEXT_SENT
                  else S2N_ELJ_FL_NEXT_NOTSENT) THEN
     EXISTS_TAC `fl:byte` THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    ALL_TAC];;

(* The exit after the last type (the test of the loop true): the bounds of   *)
(* the bytes for S2N_ELJ_EXIT, its call, and the end of the function        *)

let S2N_ELJ_EXIT_TAC sent =
  let dd = if sent then `d':byte list` else `(d:num->byte list) i` in
  let d1 = mk_abs(`j:num`,mk_cond(`j:num = i`,dd,`(d:num->byte list) j`)) in
  let es = list_mk_comb(`s2n_els_exts_gcc13_O2`,
    [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`; `b:num->bool`;
     d1; `av:byte`; `rcv:num`; `SUC i`]) in
  (if sent then
     SUBGOAL_THEN
      `LENGTH(APPEND (pre:byte list) (tls_extension((iana:num->int16) i,d'))) =
       LENGTH pre + 4 + (l:num->num) i /\
       LENGTH pre + 4 + l i < 2 EXP 16`
     STRIP_ASSUME_TAC THENL
      [REWRITE_TAC[LENGTH_APPEND; S2N_ELJ_LENGTH_EXTENSION] THEN
       ASM_REWRITE_TAC[] THEN
       MAP_EVERY UNDISCH_TAC
        [`LENGTH(pre:byte list) <= s2n_elsg_room_gcc13_O2 l i`;
         `s2n_elsg_room_gcc13_O2 l i + 4 + (l:num->num) i <=
          s2n_elsg_room_gcc13_O2 l n`;
         `s2n_elsg_room_gcc13_O2 l n < 2 EXP 16`] THEN
       ARITH_TAC;
       ALL_TAC]
   else
     SUBGOAL_THEN
      `val(wc:int32) + 2 + LENGTH(pre:byte list) <= val(bsize:int32) /\
       LENGTH pre < 2 EXP 16`
     STRIP_ASSUME_TAC THENL
      [MAP_EVERY UNDISCH_TAC
        [`LENGTH(pre:byte list) <= s2n_elsg_room_gcc13_O2 l i`;
         `s2n_elsg_room_gcc13_O2 l i + 4 + (l:num->num) i <=
          s2n_elsg_room_gcc13_O2 l n`;
         `s2n_elsg_room_gcc13_O2 l n < 2 EXP 16`;
         `val(wc:int32) + 2 + LENGTH(pre:byte list) + 4 + (l:num->num) i <=
          val(bsize:int32)`] THEN
       ARITH_TAC;
       ALL_TAC]) THEN
  SUBGOAL_THEN `n = SUC i` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `n <= i + 1` THEN UNDISCH_TAC `i < n` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`out:int64`; es; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `hwm:int32`; `fl':byte`; `pc:num`; `stackpointer:int64`;
    `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `ra:int64`;
    `x19:int64`; `x20:int64`; `x21:int64`; `x22:int64`; `x29:int64`]
   S2N_ELJ_EXIT) THEN
  ASM_REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_ELJ_EXEC "s13" THEN
  S2N_ELJ_CT_NOW_TAC `s13:armstate` THEN
  S2N_ELJA_FINAL_TAC `s13:armstate` THEN
  DISJ1_TAC THEN REWRITE_TAC[s2n_elj_final_gcc13_O2] THEN
  SUBGOAL_THEN
   (mk_eq(`fl':byte`,
      mk_cond(mk_eq(es,`[]:tls_exts`),`fl0:byte`,
              `word_and (fl0:byte) (word 251)`)))
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM s2n_els_flok_gcc13_O2] THEN
    MATCH_MP_TAC(if sent then S2N_ELJ_FL_NEXT_SENT
                 else S2N_ELJ_FL_NEXT_NOTSENT) THEN
    EXISTS_TAC `fl:byte` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [DISJ1_TAC THEN EXISTS_TAC d1 THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    FIRST [ASM_REWRITE_TAC[] THEN NO_TAC; S2N_ELJ_NEXT_D_TAC dd];
    S2N_ELJ_FINAL_CONJ_TAC];;
(* The iteration lemma                                                       *)

let S2N_ELJ_ITER = prove
 (S2N_ELJ_ITER_STMT,
  S2N_ELJ_ITER_SETUP_TAC THEN S2N_ELJ_BODY_TAC THEN S2N_ELJ_CALL_TAC THEN
  S2N_ELJ_OUTCOME_TAC THENL
   [S2N_ELJ_J_TAC THEN S2N_ELJ_REL_FACT_TAC true THEN
    S2N_ELJ_TEST_TAC THEN S2N_ELJ_NEXT_FACTS_TAC true THEN
    S2N_ELJ_PC_CASES_TAC THENL
     [S2N_ELJ_EXIT_TAC true; S2N_ELJ_CONT_TAC true];
    S2N_ELJ_ERR_PATH_TAC;
    S2N_ELJ_UNIFY_TAC THEN S2N_ELJ_REL_FACT_TAC false THEN
    S2N_ELJ_TEST_TAC THEN S2N_ELJ_NEXT_FACTS_TAC false THEN
    S2N_ELJ_PC_CASES_TAC THENL
     [S2N_ELJ_EXIT_TAC false; S2N_ELJ_CONT_TAC false]]);;
(* ------------------------------------------------------------------------- *)
(* The loop lemma, by induction on the number k of types after i, from the   *)
(* iteration lemma: the end of the function, or the invariant for i + 1 for  *)
(* some state, from which the induction hypothesis goes on.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_ENSURES_CASES = prove
 (`!(step:A->A->bool) (P:B->C->D->E->A->bool) Q R.
     (=) subsumed R /\ (!a b c d. ensures step (P a b c d) Q R)
     ==> ensures step (\s. Q s \/ (?a b c d. P a b c d s)) Q R`,
  REWRITE_TAC[ensures; subsumed] THEN REPEAT STRIP_TAC THENL
   [ONCE_REWRITE_TAC[eventually_CASES] THEN DISJ1_TAC THEN
    BETA_TAC THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let S2N_ELJ_FRAME_IDEMPOT = prove
 (`!stackpointer bdata bsize wc out conn ka kl tlsb regions.
     s2n_elj_frame_gcc13_O2 stackpointer bdata bsize wc out conn ka kl tlsb
      regions ,,
     s2n_elj_frame_gcc13_O2 stackpointer bdata bsize wc out conn ka kl tlsb
      regions =
     s2n_elj_frame_gcc13_O2 stackpointer bdata bsize wc out conn ka kl tlsb
      regions`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elj_frame_gcc13_O2] THEN
  W(fun (asl,w) -> ACCEPT_TAC(S2N_ELJA_FRAME_IDEMPOT_RULE(rand w))));;

let S2N_ELJ_FRAME_ID = prove
 (`!stackpointer bdata bsize wc out conn ka kl tlsb regions.
     (=) subsumed
     s2n_elj_frame_gcc13_O2 stackpointer bdata bsize wc out conn ka kl tlsb
      regions`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elj_frame_gcc13_O2] THEN
  CONV_TAC(RAND_CONV ALLOC_FRAME_CANON_CONV) THEN ALLOC_SUBSUMED_ID_TAC);;

let S2N_ELJ_LOOP = prove
 (S2N_ELJ_LOOP_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL S2N_ELJ_ITER) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THENL
   [MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    FIRST_X_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th))) THEN
      CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC th]) THEN
    GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elj_inv_gcc13_O2")) (concl th))) THEN
    REWRITE_TAC[s2n_elj_inv_gcc13_O2] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC `i + 0 + 1 = n` THEN REWRITE_TAC[IMP_IMP] THEN
    MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN ARITH_TAC;
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
    FIRST_X_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th))) THEN
      REWRITE_TAC[th; S2N_ELJ_FRAME_IDEMPOT]) THEN
    MATCH_MP_TAC S2N_ELJ_ENSURES_CASES THEN
    REWRITE_TAC[S2N_ELJ_FRAME_ID] THEN REPEAT GEN_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `i + SUC k + 1 = n` THEN ARITH_TAC]);;
(* ------------------------------------------------------------------------- *)
(* The constant data of the list as a predicate of the state, and its        *)
(* preservation by the frame of the loop: the frame without the owned        *)
(* regions (written out as a sequence of writes) and then the owned regions, *)
(* which the data are apart from.                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_elj_data_gcc13_O2 = new_definition
 `s2n_elj_data_gcc13_O2 (pc:num) (L:int64) (arr:int64) (n:num)
     (tys:num->int64) (iana:num->int16) (resp:num->byte) (minv:num->int16)
     (sendf:num->int64) (shouldf:num->int64) (s:armstate) <=>
    read (memory :> bytes64 L) s = arr /\
    read (memory :> bytes8(word_add L (word 8))) s = word n /\
    (!i. i < 60
         ==> read (memory :> bytes8
                    (word(pc + data_s2n_extension_ianas_to_ids + i))) s =
             word(s2n_extension_id_gcc13_O2(word i))) /\
    (!j. j < n
         ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s =
             tys j /\
             read (memory :> bytes16(tys j)) s = iana j /\
             read (memory :> bytes8(word_add (tys j) (word 2))) s = resp j /\
             read (memory :> bytes16(word_add (tys j) (word 4))) s =
             minv j /\
             read (memory :> bytes64(word_add (tys j) (word 8))) s =
             sendf j /\
             read (memory :> bytes64(word_add (tys j) (word 24))) s =
             shouldf j)`;;

let S2N_ELJ_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

(* Reads of bytes8, bytes16 and bytes64 over the owned regions               *)

let S2N_ELJ_MAP_READ = prove
 (`(!a regions s s'.
      ALL (nonoverlapping (a,1)) regions /\
      MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
   (!a regions s s'.
      ALL (nonoverlapping (a,2)) regions /\
      MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
      ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s) /\
   (!a regions s s'.
      ALL (nonoverlapping (a,8)) regions /\
      MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s)`,
  REWRITE_TAC[bytes8; bytes16; bytes64] THEN
  MESON_TAC[MAYCHANGE_REGIONS_PRESERVES]);;

(* A frame a ,, (b ,, ... ,, z) as ((a ,, b) ,, ...) ,, z                   *)

let S2N_ELJ_LEFT_ASSOC_CONV =
  REPEATC(GEN_REWRITE_CONV I [SEQ_ASSOC]);;

let S2N_ELJ_DATA_PRESERVED = prove
 (`!pc L arr n tys iana resp minv sendf shouldf stackpointer bdata bsize wc
    out conn ka kl tlsb regions.
     val wc <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (L,16))
         [word_sub stackpointer (word 65696),65696; bdata,val bsize; out,40;
          conn,4280; ka,kl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (L,16)) regions /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         [word_sub stackpointer (word 65696),65696; bdata,val bsize; out,40;
          conn,4280; ka,kl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         regions /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 65696),65696; bdata,val bsize; out,40;
          conn,4280; ka,kl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (arr,8 * n)) regions /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 65696),65696; bdata,val bsize;
                out,40; conn,4280; ka,kl; tlsb,libs2n_tls_size] /\
              ALL (nonoverlapping (tys j,40)) regions)
     ==> !s s'.
           s2n_elj_data_gcc13_O2 pc L arr n tys iana resp minv sendf shouldf
            s /\
           s2n_elj_frame_gcc13_O2 stackpointer bdata bsize wc out conn ka kl
            tlsb regions s s'
           ==> s2n_elj_data_gcc13_O2 pc L arr n tys iana resp minv sendf
                shouldf s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elj_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  CONV_TAC(LAND_CONV(RATOR_CONV(RATOR_CONV S2N_ELJ_LEFT_ASSOC_CONV))) THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV) [seq] THEN
  BETA_TAC THEN DISCH_THEN(X_CHOOSE_THEN `s1:armstate`
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  (* The frame without the regions, as writes *)
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_elj_data_gcc13_O2")) (concl th))) THEN
  REWRITE_TAC[s2n_elj_data_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `read (memory :> bytes64 L) s1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 S2N_ELJ_MAP_READ)) THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      ALL_NONOVERLAPPING_TAC;
      EXPAND_TAC "s1" THEN S2N_ELJ_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `read (memory :> bytes8(word_add L (word 8))) s1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1 S2N_ELJ_MAP_READ) THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      ALL_NONOVERLAPPING_TAC;
      EXPAND_TAC "s1" THEN S2N_ELJ_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `read (memory :> bytes8
                 (word(pc + data_s2n_extension_ianas_to_ids + i))) s1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1 S2N_ELJ_MAP_READ) THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      ALL_NONOVERLAPPING_TAC;
      EXPAND_TAC "s1" THEN S2N_ELJ_READ_FRAME_TAC THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `sendf:num->int64`))
       (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `t = (tys:num->int64) j` THEN
    REPEAT CONJ_TAC THEN
    W(fun (asl,w) ->
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC (subst [`s1:armstate`,`s':armstate`] (lhand w))) THEN
    CONJ_TAC THEN
    TRY(FIRST [MATCH_MP_TAC(CONJUNCT1 S2N_ELJ_MAP_READ);
               MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 S2N_ELJ_MAP_READ));
               MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 S2N_ELJ_MAP_READ))] THEN
        EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
        ALL_NONOVERLAPPING_TAC THEN NO_TAC) THEN
    EXPAND_TAC "s1" THEN S2N_ELJ_READ_FRAME_TAC THEN ASM_SIMP_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The loop from the type 0, with the invariant for the type 0 (no data yet) *)
(* and the end written out.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_LOOP0 =
  let inv0 = list_mk_comb(S2N_ELJ_INV_TM,
    [`0`; `h:H`; `kx:num`; `d:num->byte list`; `fl:byte`]) in
  let cncl = list_mk_icomb "ensures"
    [`arm`; inv0; S2N_ELJ_FINAL_TM; S2N_ELJ_FRAME_TM] in
  let body = mk_imp(mk_conj(S2N_ELJ_LOOP_HYPS,`~(n = 0)`),cncl) in
  let vs = [`h:H`;`kx:num`;`d:num->byte list`;`fl:byte`] in
  let body' = list_mk_forall(vs,body) in
  let stmt = list_mk_forall(sort (<) (frees body'),body') in
  let th = prove
   (stmt,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_ELJ_LOOP) THEN
    DISCH_THEN(fun th ->
      let vs = fst(strip_forall(concl th)) in
      let inst v = match fst(dest_var v) with
          "k" -> `n - 1` | "i" -> `0` | _ -> v in
      MP_TAC(SPECL (map inst vs) th)) THEN
    ANTS_TAC THENL [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; REWRITE_TAC[]]) in
  let bth = prove
   (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
    REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]) in
  REWRITE_RULE[s2n_elj_inv_gcc13_O2; s2n_elj_final_gcc13_O2;
               s2n_elj_frame_gcc13_O2; s2n_els_flok_gcc13_O2;
               CONJUNCT1 s2n_elsj_gcc13_O2;
               CONJUNCT1 s2n_els_snt_gcc13_O2;
               CONJUNCT1 s2n_els_exts_gcc13_O2; TLS_LIST_CLAUSES; LENGTH;
               ADD_CLAUSES; LT; bth;
               ARITH_RULE `0 < n <=> ~(n = 0)`] th;;
(* ------------------------------------------------------------------------- *)
(* The main proof: the callee-saved registers, the facts of the connection   *)
(* at s0 (its parts, the version and the bitmaps, the bound of the base cc   *)
(* and the kex_params), the constant data CT, the calls of                   *)
(* s2n_extension_type_list_get and s2n_stuffer_reserve_uint16, the count,    *)
(* and S2N_ELJ_EXIT for a list with no types or S2N_ELJ_LOOP0.             *)
(* ------------------------------------------------------------------------- *)

let S2N_ELJ_APRESERVE_TAC =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22`;;

(* The base cc of the bytes of the connection is below 2 EXP (8 * 4280)     *)

let S2N_ELJ_PUT_BOUND_INV = prove
 (`!x k l v n.
     k + l <= n /\ s2n_extension_send_put_gcc13_O2 x k l v < 2 EXP (8 * n)
     ==> x < 2 EXP (8 * n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `2 EXP (8 * n) = 2 EXP (8 * (k + l)) * 2 EXP (8 * (n - (k + l)))`
  (fun th -> SUBST1_TAC th THEN UNDISCH_TAC
     `s2n_extension_send_put_gcc13_O2 x k l v < 2 EXP (8 * n)` THEN
     SUBST1_TAC th) THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[MESON[RDIV_LT_EQ]
            `!x a b. ~(a = 0) ==> (x < a * b <=> x DIV a < b)`;
           EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_PUT_PARTS]);;

let S2N_ELJ_CONN_BOUND = prove
 (`!ins cc kx (w:int32) (h:int32) (f:byte).
     s2n_esg_conn_gcc13_O2 ins cc kx w h f < 2 EXP (8 * 4280)
     ==> cc < 2 EXP (8 * 4280)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_esg_conn_gcc13_O2; s2n_extension_send_io_gcc13_O2] THEN
  COND_CASES_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_ELJ_PUT_BOUND_INV THEN
  MAP_EVERY EXISTS_TAC [`592`; `440`; `kx:num`] THEN
  CONJ_TAC THEN TRY ARITH_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC S2N_ELJ_PUT_BOUND_INV THEN
  MAP_EVERY EXISTS_TAC
   [`1900`; `9`;
    `val(w:int32) + 2 EXP 32 * val(h:int32) + 2 EXP 64 * val(f:byte)`] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;
let S2N_ELJ_L =
  `word(pc + data_extension_lists +
        s2n_extension_type_list_size * val(list_type:int32)):int64`;;

let S2N_ELJ_DATA_TM =
  `s2n_elj_data_gcc13_O2 pc
    (word(pc + data_extension_lists +
          s2n_extension_type_list_size * val(list_type:int32)))
    arr n tys iana resp minv sendf shouldf`;;

let S2N_ELJ_WORD2 = prove
 (`!w:int32. word(val w + 2) = word_add w (word 2)`,
  REWRITE_TAC[WORD_ADD; WORD_VAL]);;

(* The kex_params at s0 from the bytes of the connection                    *)

let S2N_ELJ_KEX0_TAC =
  MP_TAC(SPECL [`conn:int64`; `ins:bool`; `cc:num`; `kx:num`; `wc:int32`;
                `hwm:int32`; `fl:byte`; `s0:armstate`] S2N_ELJ_KEX_READ) THEN
  ASM_REWRITE_TAC[GSYM s2n_esg_conn_gcc13_O2] THEN DISCH_TAC;;

(* The facts of the connection at s0: the version, the bitmaps, the bound of *)
(* the base and the parts                                                    *)

let S2N_ELJ_MAIN_FACTS_TAC =
  FIRST_ASSUM(fun cth ->
    if is_eq(concl cth) &&
       lhand(concl cth) = `read (memory :> bytes(conn,4280)) s0` then
     let part (k,m) =
       CONV_RULE(RAND_CONV S2N_ELJ_GBYTES_CONV)
        (MATCH_MP S2N_ELJ_READ_PART
          (CONJ cth (EQT_ELIM(NUM_REDUCE_CONV
            (mk_binop `(<=):num->num->bool`
              (mk_binop `(+):num->num->num` (mk_small_numeral k)
                 (mk_small_numeral m)) `4280`))))) in
     let avp = part(163,1) and rcvp = part(83,3) and sntp = part(80,3) in
     let avr = REWRITE_RULE[GSYM S2N_ELJ_READ_WORD8]
                (AP_TERM `word:num->byte` avp) in
     let bth = MATCH_MP S2N_ELJ_CONN_BOUND
                (REWRITE_RULE[REWRITE_RULE[READ_COMPONENT_COMPOSE] cth]
                  (ISPECL [`conn:int64`; `4280`; `read memory s0`]
                    READ_BYTES_BOUND)) in
     FIRST_ASSUM(fun ath ->
       if is_eq(concl ath) && lhand(concl ath) = lhand(concl avr)
       then ASSUME_TAC(TRANS (SYM avr) ath) else NO_TAC) THEN
     FIRST_ASSUM(fun rth ->
       if is_eq(concl rth) && lhand(concl rth) = lhand(concl rcvp)
       then ASSUME_TAC(TRANS (SYM rcvp) rth) else NO_TAC) THEN
     FIRST_ASSUM(fun sth ->
       if is_eq(concl sth) && lhand(concl sth) = lhand(concl sntp)
       then ASSUME_TAC(TRANS (SYM sntp) sth) else NO_TAC) THEN
     ASSUME_TAC bth
    else NO_TAC) THEN
  S2N_ELJ_GPARTS_TAC "s0";;

(* The constant data at s0, their preservation, and CT                       *)

let S2N_ELJ_DATA0_TAC =
  SUBGOAL_THEN (mk_comb(S2N_ELJ_DATA_TM,`s0:armstate`)) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_elj_data_gcc13_O2] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `val(list_type:int32) < 10`)) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `~(10 <= val(list_type:int32))` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN
     `word_add (word(pc + 1048888 + 16 * val(list_type:int32))) (word 8)
      :int64 = word(pc + 1048888 + 16 * val list_type + 8)`
    SUBST1_TAC THENL [REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; S2N_ELJ_L; `arr:int64`; `n:num`;
    `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
    `stackpointer:int64`; `bdata:int64`; `bsize:int32`; `wc:int32`;
    `out:int64`; `conn:int64`; `ka:int64`; `kl:num`; `tlsb:int64`;
    `regions:(int64#num)list`] S2N_ELJ_DATA_PRESERVED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [NONOVERLAPPING_TAC; ALL_NONOVERLAPPING_TAC;
           X_GEN_TAC `j:num` THEN DISCH_TAC THEN
           FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
             is_forall(concl th) &&
             can (find_term ((=) `tys:num->int64`)) (concl th) &&
             can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
           ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(REWRITE_RULE[s2n_elj_frame_gcc13_O2;
                              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] th))]
  THEN
  SUBGOAL_THEN
   (let ct = mk_comb(S2N_ELJ_DATA_TM,`s:armstate`) in
    mk_forall(`s:armstate`,mk_imp(ct,
      rhs(concl(REWRITE_CONV[s2n_elj_data_gcc13_O2] ct)))))
  ASSUME_TAC THENL [REWRITE_TAC[s2n_elj_data_gcc13_O2]; ALL_TAC] THEN
  ABBREV_TAC (mk_eq(`CT:armstate->bool`,S2N_ELJ_DATA_TM));;

let S2N_ELJ_SLOT_NONZERO2 = prove
 (`!sp:int64. 65696 <= val sp
     ==> ~(word_add (word_sub sp (word 80)) (word 56) = word 0) /\
         ~(word_add (word_sub sp (word 80)) (word 64) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC S2N_ELJ_SLOT_NONZERO THEN
  ASM_REWRITE_TAC[]);;

let S2N_ELJ_LIST_GET_TAC =
  S2N_ELJ_SIM S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`list_type:int32`;
    `word_add (word_sub stackpointer (word 80)) (word 56):int64`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 10;;

let S2N_ELJ_R16_TAC =
  S2N_ELJ_SIM S2N_STUFFER_RESERVE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`out:int64`;
    `word_add (word_sub stackpointer (word 80)) (word 64):int64`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   17;;

(* The ghosts of the end in the main proof                                   *)

let S2N_ELJ_MHEAP_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(snd(dest_exists w))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s') -> s' = s | _ -> false) asl) in
    let hv = rand(rator(concl hth)) in
    EXISTS_TAC hv THEN CONJ_TAC THENL
     [ACCEPT_TAC hth;
      FIRST [REWRITE_TAC[] THEN NO_TAC; FIRST_ASSUM ACCEPT_TAC]]);;

let S2N_ELJ_MKEX_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(lhand(snd(dest_exists w)))) in
    let kr = mk_comb(`read (memory :> bytes(word_add (conn:int64)
                        (word 592),440))`,s) in
    let kth = snd(find (fun (_,th) -> is_eq(concl th) &&
                         lhand(concl th) = kr) asl) in
    let kv = rand(concl kth) in
    EXISTS_TAC kv THEN CONJ_TAC THENL
     [ACCEPT_TAC kth;
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             MATCH_MP_TAC S2N_ELJ_PS_LE THEN
             MAP_EVERY EXISTS_TAC [`n:num`; `0`] THEN
             ASM_REWRITE_TAC[LE_0; LE_REFL]]]);;

let S2N_ELJ_MFINAL_TAC =
  W(fun (asl,w) -> S2N_ELJA_FINAL_TAC (rand w)) THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_ELJ_MHEAP_POST_TAC; S2N_ELJ_MKEX_POST_TAC;
         S2N_ELJ_KA_POST_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE THEN NO_TAC;
         ALL_TAC];;

(* The setup: the hypotheses, the contracts and the step of PS               *)

let S2N_ELJ_MAIN_SETUP_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  SUBGOAL_THEN
   `!j. j < n ==> !x. (PS:num->num->bool) j x ==> PS (SUC j) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
              "s2n_extension_send_send_jcontract_gcc13_O2")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))));
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ELJ_SLOT_NONZERO2 o
    check (fun th -> concl th = `65696 <= val(stackpointer:int64)`)) THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `val(wc:int32) <= val(hwm:int32)` THEN
    UNDISCH_TAC `val(hwm:int32) <= val(bsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + 2)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `val(wc:int32) + 2 + s2n_elsg_room_gcc13_O2 l n <= val(bsize:int32)` THEN
    ARITH_TAC;
    ALL_TAC];;

(* The error of s2n_extension_type_list_get for a list type 10 or more      *)

let S2N_ELJ_SAFETY_TAC =
  S2N_ELJ_APRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ELJ_KEX0_TAC THEN S2N_ELJ_SNAP0_TAC THEN
  ARM_STEPS_TAC S2N_ELJ_EXEC (1--9) THEN S2N_ELJ_LIST_GET_TAC THEN
  S2N_ELJ_RUN_TAC THEN S2N_ELJ_MFINAL_TAC;;

(* The separation of the fields of the stuffer from the parts of the        *)
(* connection that the calls leave                                           *)

let S2N_ELJ_STUFFER_SEP_TAC ins =
  SUBGOAL_THEN
   `nonoverlapping (word_add out (word 28),9) (conn:int64,80) /\
    nonoverlapping (word_add out (word 28),9) (word_add conn (word 80),3) /\
    nonoverlapping (word_add out (word 28),9)
                   (word_add conn (word 83),509) /\
    nonoverlapping (word_add out (word 28),9)
                   (word_add conn (word 592),440) /\
    nonoverlapping (word_add out (word 28),9)
                   (word_add conn (word 1032),868) /\
    nonoverlapping (word_add out (word 28),9)
                   (word_add conn (word 1909),2371) /\
    nonoverlapping (out:int64,40) (word_add conn (word 80),3) /\
    nonoverlapping (out:int64,40) (word_add conn (word 592),440)`
  STRIP_ASSUME_TAC THENL
   [(if ins then
       FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
         concl th = `word_add conn (word 1872) = out:int64`))
     else ALL_TAC) THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC];;

(* The start of the main case, to the test of the count                      *)

let S2N_ELJ_MAIN_START_TAC ins =
  S2N_ELJ_INS_TAC ins THEN S2N_ELJ_STUFFER_SEP_TAC ins THEN
  S2N_ELJ_APRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ELJ_MAIN_FACTS_TAC THEN
  S2N_ELJ_KEX0_TAC THEN S2N_ELJ_DATA0_TAC THEN S2N_ELJ_SNAP0_TAC THEN
  ARM_STEPS_TAC S2N_ELJ_EXEC (1--9) THEN S2N_ELJ_LIST_GET_TAC THEN
  ARM_STEPS_TAC S2N_ELJ_EXEC (11--16) THEN S2N_ELJ_R16_TAC THEN
  ARM_STEPS_TAC S2N_ELJ_EXEC (18--19) THEN
  S2N_ELJ_CT_NOW_TAC `s19:armstate` THEN
  S2N_ELJ_CT_FACTS_TAC `s19:armstate` THEN
  ARM_STEPS_TAC S2N_ELJ_EXEC (20--21) THEN
  FIRST_ASSUM(fun th -> if concl th = `n < 256` then
    S2N_ELJ_PCREW_TAC[MATCH_MP S2N_ELJ_CBZ th] else NO_TAC);;

(* A list with no types: the end at once                                     *)

let S2N_ELJ_BYTELIST0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

let S2N_ELJ_MEXIT_TAC =
  FIRST_ASSUM(fun th -> if concl th = `n = 0` then S2N_ELJ_PCREW_TAC[th]
                        else NO_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `n = 0`)) THEN
  MP_TAC(SPECL [`out:int64`; `[]:(int16#byte list)list`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `returnaddress:int64`; `x19_init:int64`; `x20_init:int64`;
    `x21_init:int64`; `x22_init:int64`; `x29_init:int64`] S2N_ELJ_EXIT) THEN
  REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; ADD_CLAUSES; S2N_ELJ_WORD2;
              S2N_ELJ_BYTELIST0] THEN
  ASM_REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [NONOVERLAPPING_TAC;
           UNDISCH_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN
           ARITH_TAC;
           ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_ELJ_EXEC "s22" THEN
  W(fun (asl,w) -> S2N_ELJA_FINAL_TAC (rand w)) THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_ELJ_MHEAP_POST_TAC; S2N_ELJ_MKEX_POST_TAC;
         S2N_ELJ_KA_POST_TAC;
         DISJ1_TAC THEN EXISTS_TAC `\j:num. []:byte list` THEN
         REWRITE_TAC[CONJUNCT1 s2n_els_exts_gcc13_O2;
                     CONJUNCT1 s2n_els_snt_gcc13_O2;
                     CONJUNCT1 s2n_elsj_gcc13_O2; LT] THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE THEN NO_TAC;
         ALL_TAC];;

(* A list with types: the loop from the type 0                               *)

let S2N_ELJ_LOOP0_ARGS =
  let tbl = ["L",S2N_ELJ_L;
             "LV",`(live:H->(int64#num)list) h`;
             "k0",`(ko:num->K) m`; "kx0",`kx:num`; "m0",`m:num`;
             "fl0",`fl:byte`;
             "ra",`returnaddress:int64`; "x19",`x19_init:int64`;
             "x20",`x20_init:int64`; "x21",`x21_init:int64`;
             "x22",`x22_init:int64`; "x29",`x29_init:int64`] in
  map (fun v -> try assoc (fst(dest_var v)) tbl with Failure _ -> v)
      (fst(strip_forall(concl S2N_ELJ_LOOP0)));;

let S2N_ELJ_ENTRY_CONN_TAC ins =
  SUBGOAL_THEN (vsubst [(if ins then `T` else `F`),`ins:bool`]
   `read (memory :> bytes(conn,4280)) s23 =
    s2n_esg_conn_gcc13_O2 ins (s2n_extension_send_put_gcc13_O2 cc 80 3 snt)
     kx (word_add wc (word 2)) (word(MAX (val(hwm:int32)) (val wc + 2))) fl`)
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[S2N_ELJ_WORD2]) THEN
    S2N_ELJ_GJOIN_TAC ins;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = `read (memory :> bytes(conn,4280)) s23` &&
       not(can (find_term ((=) `snt:num`)) (concl th))
    then ALL_TAC else NO_TAC));;

let S2N_ELJ_MLOOP_TAC ins =
  FIRST_ASSUM(fun th -> if concl th = `~(n = 0)` then S2N_ELJ_PCREW_TAC[th]
                        else NO_TAC) THEN
  ARM_STEPS_TAC S2N_ELJ_EXEC (22--23) THEN
  S2N_ELJ_CT_NOW_TAC `s23:armstate` THEN
  S2N_ELJ_ENTRY_CONN_TAC ins THEN
  ASSUME_TAC(SPEC `wc:int32` S2N_ELJ_WORD2) THEN
  S2N_ELJA_SUB_TAC (S2N_ELJ_EXEC, S2N_ELJ_LOOP0) S2N_ELJ_LOOP0_ARGS 24 THEN
  W(fun (asl,w) -> S2N_ELJA_FINAL_TAC (rand w)) THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_ELJ_MHEAP_POST_TAC; S2N_ELJ_MKEX_POST_TAC;
         S2N_ELJ_KA_POST_TAC;
         DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         DISJ1_TAC THEN EXISTS_TAC `d:num->byte list` THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE THEN NO_TAC;
         ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof: the error of s2n_extension_type_list_get for a list type that  *)
(* is not below 10; otherwise, for each location of the stuffer, the start   *)
(* to the test of the count, and S2N_ELJ_EXIT for a list with no types or   *)
(* S2N_ELJ_LOOP0 from the type 0.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_LIST_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let case_tac ins =
    S2N_ELJ_MAIN_START_TAC ins THEN ASM_CASES_TAC `n = 0` THENL
     [S2N_ELJ_MEXIT_TAC; S2N_ELJ_MLOOP_TAC ins] in
  S2N_ELJ_MAIN_SETUP_TAC THEN
  ASM_CASES_TAC `10 <= val(list_type:int32)` THEN ASM_REWRITE_TAC[] THENL
   [S2N_ELJ_SAFETY_TAC;
    ASM_CASES_TAC `ins:bool` THENL [case_tac true; case_tac false]]);;
