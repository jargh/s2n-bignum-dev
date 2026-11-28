(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_list_send_spec.ml. The calls of     *)
(* s2n_extension_send are proved by the loop lemma S2N_ELS_LOOP, from the    *)
(* call for the type i (at 0x44844) to the return, by induction on the       *)
(* number k = n - i - 1 of the types after i: the call fails, and the        *)
(* function returns -1 with the error of the call, which is the error of     *)
(* the list (S2N_ELS_ERROR_STAYS), or it succeeds and the code reloads the   *)
(* count, then ends the loop for i + 1 = n (s2n_stuffer_write_vector_size    *)
(* and the return, the lemma S2N_ELS_EXIT) or comes back to 0x44844 with     *)
(* i + 1, where the induction hypothesis is used as a big step. Each call    *)
(* is the big step S2N_ELS_SEND_CALL, a corollary of the theorem of          *)
(* s2n_extension_send whose ten cases are merged into an error               *)
(* (s2n_els_call_error_gcc13_O2) or a success that writes the extension or   *)
(* nothing, so that an iteration has two paths (three with the split on      *)
(* whether the type is sent) and the proof does not grow with the count.     *)
(* The corollary also carries over the call the bytes written before its     *)
(* write cursor, and gives the bytes of the connection after the call (with  *)
(* the bitmap of the requests sent and, for handshake.io, the fields of the  *)
(* stuffer) from its parts that the call leaves (S2N_ELS_CONN_JOIN); it has  *)
(* the same frame for all the calls (the region of the blob from the first  *)
(* write cursor). The bytes of the connection at the call of the type i are  *)
(* s2n_els_conn_gcc13_O2 of the spec.                                        *)
(*                                                                           *)
(* The constant data (the entry of the list, the array, the types and the    *)
(* table of the ids) are quantified facts, which the simulation drops at     *)
(* the calls. The loop lemma takes them as a predicate CT of the state that  *)
(* its frame preserves (S2N_ELS_DATA_PRESERVED shows it for the actual       *)
(* predicate s2n_els_data_gcc13_O2), with the assumption CT s0: at a state   *)
(* where they are needed, the frame of the path so far, which the loop's     *)
(* frame subsumes, gives CT there.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ELS_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_extension_list_send"];;

(* ------------------------------------------------------------------------- *)
(* Parts of a region of memory with known contents (the bytes of             *)
(* s2n_extension_send_bytes_gcc13_O2), words from bytes, a region from its   *)
(* parts, and the bytes of put and io (s2n_extension_send_spec.ml).          *)
(* ------------------------------------------------------------------------- *)

let S2N_ELS_READ_BYTES = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         (N DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_ELS_READ_PART = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_extension_send_bytes_gcc13_O2 N k m`,
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; S2N_ELS_READ_BYTES]);;

let S2N_ELS_READ_BYTES8 = prove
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

let S2N_ELS_VAL_BYTES = prove
 (`(!(a:int64) s. val(read (memory :> bytes32 a) s) =
                  read (memory :> bytes(a,4)) s) /\
   (!(a:int64) s. val(read (memory :> bytes8 a) s) =
                  read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; BYTES8_WBYTES;
              VAL_READ_WBYTES; DIMINDEX_32; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The 9 bytes of the write cursor, the high water mark and the flags        *)

let S2N_ELS_FIELDS9 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,9)) s =
     val(read (memory :> bytes32 a) s) +
     2 EXP 32 * val(read (memory :> bytes32(word_add a (word 4))) s) +
     2 EXP 64 * val(read (memory :> bytes8(word_add a (word 8))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_ELS_VAL_BYTES] THEN
  REWRITE_TAC[ARITH_RULE `9 = 4 + 4 + 1`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let S2N_ELS_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_extension_send_bytes_gcc13_O2 y p (k + m) =
     s2n_extension_send_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_extension_send_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; LEFT_ADD_DISTRIB;
              EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_ELS_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_extension_send_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_extension_send_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1;
           MOD_LT]);;

let S2N_ELS_READ_SPLIT = prove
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
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_ELS_BYTES_SPLIT]);;

let S2N_ELS_PUT_BOUND = prove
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

let S2N_ELS_PUT_PUT = prove
 (`!x k l v w.
     s2n_extension_send_put_gcc13_O2 (s2n_extension_send_put_gcc13_O2 x k l v)
      k l w =
     s2n_extension_send_put_gcc13_O2 x k l w`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [s2n_extension_send_put_gcc13_O2] THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_PUT_PARTS] THEN
  REWRITE_TAC[s2n_extension_send_put_gcc13_O2]);;

let S2N_ELS_PUT_SAME = prove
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

let S2N_ELS_IO_IO = prove
 (`!ins x (w:int32) (h:int32) (f:byte) w' h' f'.
     s2n_extension_send_io_gcc13_O2 ins
      (s2n_extension_send_io_gcc13_O2 ins x w h f) w' h' f' =
     s2n_extension_send_io_gcc13_O2 ins x w' h' f'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_extension_send_io_gcc13_O2] THEN
  COND_CASES_TAC THEN REWRITE_TAC[S2N_ELS_PUT_PUT]);;

(* The connection from its parts below, at and above the bitmap of the       *)
(* requests sent and the 9 bytes of the fields of the stuffer handshake.io   *)

let S2N_ELS_CONN_JOIN = prove
 (`!(conn:int64) y s.
     y < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,80)) s =
     s2n_extension_send_bytes_gcc13_O2 y 0 80 /\
     read (memory :> bytes(word_add conn (word 80),3)) s =
     s2n_extension_send_bytes_gcc13_O2 y 80 3 /\
     read (memory :> bytes(word_add conn (word 83),1817)) s =
     s2n_extension_send_bytes_gcc13_O2 y 83 1817 /\
     read (memory :> bytes(word_add conn (word 1900),9)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1900 9 /\
     read (memory :> bytes(word_add conn (word 1909),2371)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1909 2371
     ==> read (memory :> bytes(conn,4280)) s = y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
   [GSYM(MATCH_MP S2N_ELS_BYTES_ALL th)]) THEN
  REWRITE_TAC[ARITH_RULE `4280 = 80 + 3 + 1817 + 9 + 2371`] THEN
  REWRITE_TAC[S2N_ELS_BYTES_SPLIT] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;

(* The bytes of the connection with the bitmap v and, for handshake.io, the  *)
(* fields w, h and f, from those of x                                        *)

let S2N_ELS_IO_PUT_BYTES = prove
 (`!ins x v (w:int32) (h:int32) (f:byte).
     let y = s2n_extension_send_io_gcc13_O2 ins
              (s2n_extension_send_put_gcc13_O2 x 80 3 v) w h f in
     s2n_extension_send_bytes_gcc13_O2 y 0 80 =
     s2n_extension_send_bytes_gcc13_O2 x 0 80 /\
     s2n_extension_send_bytes_gcc13_O2 y 80 3 = v MOD 2 EXP 24 /\
     s2n_extension_send_bytes_gcc13_O2 y 83 1817 =
     s2n_extension_send_bytes_gcc13_O2 x 83 1817 /\
     s2n_extension_send_bytes_gcc13_O2 y 1900 9 =
     (if ins then val w + 2 EXP 32 * val h + 2 EXP 64 * val f
      else s2n_extension_send_bytes_gcc13_O2 x 1900 9) /\
     s2n_extension_send_bytes_gcc13_O2 y 1909 2371 =
     s2n_extension_send_bytes_gcc13_O2 x 1909 2371`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[s2n_extension_send_io_gcc13_O2] THEN
  COND_CASES_TAC THEN
  SIMP_TAC[S2N_EXTENSION_SEND_PUT_BYTES; ARITH_RULE
   `0 + 80 <= 1900 /\ 80 + 3 <= 1900 /\ 83 + 1817 <= 1900 /\
    1900 + 9 <= 1909 /\ 0 + 80 <= 80 /\ 80 + 3 <= 83 /\ 80 + 3 <= 1900 /\
    80 + 3 <= 1909`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND))
   [`w:int32`; `h:int32`; `f:byte`] THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The length of an extension, and the bytes after a prefix.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ELS_LENGTH_EXTENSION = prove
 (`!t d. LENGTH(tls_extension(t,d)) = 4 + LENGTH d`,
  REWRITE_TAC[tls_extension; LENGTH_APPEND; LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_ELS_APPEND = prove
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

let S2N_ELS_PREFIX = prove
 (`!(bdata:int64) w0 pre l s.
     read (memory :> bytelist(word_add bdata (word w0),LENGTH pre)) s =
     pre /\
     read (memory :> bytelist(word_add bdata (word(w0 + LENGTH pre)),
                              LENGTH l)) s = l
     ==> read (memory :> bytelist(word_add bdata (word w0),
                                  LENGTH pre + LENGTH l)) s =
         APPEND pre l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_ELS_APPEND] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the values of the 32-bit variables are abbreviated for *)
(* the frame (CONTAINED_TAC ignores the facts about val).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_ELS_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_ELS_FRAME_TAC =
  S2N_ELS_ABBREV_VALS_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

let S2N_ELS_FINAL_TAC = ENSURES_FINAL_STATE_TAC THEN S2N_ELS_FRAME_TAC;;

(* ------------------------------------------------------------------------- *)
(* The definitions of the spec: the bytes of the extensions of the first     *)
(* i + 1 types from those of the first i, whether they are none, the error   *)
(* of the first i + 1 calls when the first i succeed, the error once it has  *)
(* occurred, and the room as a bound of the bytes.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_ELS_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) l1 l2.
     tls_list e (APPEND l1 l2) = APPEND (tls_list e l1) (tls_list e l2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_ELS_BYTES_SUC = prove
 (`!iana resp minv b d av rcv i.
     tls_list tls_extension
      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i)) =
     APPEND (tls_list tls_extension
              (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i))
            (if s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv
             then tls_extension(iana i,d i) else [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; S2N_ELS_TLS_LIST_APPEND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS_LIST_CLAUSES; APPEND_NIL]);;

let S2N_ELS_EXTS_NIL_SUC = prove
 (`!iana resp minv b d av rcv i.
     s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i) = [] <=>
     s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i = [] /\
     ~s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_els_exts_gcc13_O2; APPEND_EQ_NIL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_CONS_NIL]);;

let S2N_ELS_ERROR_SUC = prove
 (`!iana resp minv b d err av rcv bsize w i.
     s2n_els_error_gcc13_O2 iana resp minv b d err av rcv bsize w i = NONE
     ==> s2n_els_error_gcc13_O2 iana resp minv b d err av rcv bsize w
          (SUC i) =
         s2n_els_call_error_gcc13_O2 (iana i) (resp i) (minv i) (b i) (d i)
          (err i) av rcv bsize
          (w + LENGTH(tls_list tls_extension
                       (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)))`,
  SIMP_TAC[s2n_els_error_gcc13_O2]);;

let S2N_ELS_ERROR_STAYS = prove
 (`!iana resp minv b d err av rcv bsize w i k.
     ~(s2n_els_error_gcc13_O2 iana resp minv b d err av rcv bsize w i = NONE)
     ==> s2n_els_error_gcc13_O2 iana resp minv b d err av rcv bsize w
          (i + k) =
         s2n_els_error_gcc13_O2 iana resp minv b d err av rcv bsize w i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; s2n_els_error_gcc13_O2]);;

let S2N_ELS_ROOM_BOUND = prove
 (`!iana resp minv b d av rcv i.
     LENGTH(tls_list tls_extension
             (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)) <=
     s2n_els_room_gcc13_O2 d i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; s2n_els_room_gcc13_O2;
              TLS_LIST_CLAUSES; LENGTH; LE_REFL] THEN
  REWRITE_TAC[GSYM s2n_els_exts_gcc13_O2; S2N_ELS_BYTES_SUC;
              LENGTH_APPEND] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[S2N_ELS_LENGTH_EXTENSION; LENGTH] THEN ASM_ARITH_TAC);;

let S2N_ELS_ROOM_MONO = prove
 (`!d i k. s2n_els_room_gcc13_O2 d i <= s2n_els_room_gcc13_O2 d (i + k)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; s2n_els_room_gcc13_O2; LE_REFL] THEN
  ASM_ARITH_TAC);;

(* The flags after the AND of a written extension, and a cursor value        *)

let S2N_ELS_FLAGS_AND = prove
 (`!fl:byte. word_and (word_and fl (word 251)) (word 251) =
             word_and fl (word 251) /\
             (bit 1 (word_and fl (word 251)) <=> bit 1 fl)`,
  GEN_TAC THEN CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_ELS_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MESON_TAC[MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* The test of the loop: the byte n (zero-extended through w3 and x3) and    *)
(* the counter i + 1 (in x19) compared by CMP, and the condition LE, which   *)
(* holds iff n <= i + 1 (the condition GT of CMP m, n is ival n < ival m).   *)
(* ------------------------------------------------------------------------- *)

let S2N_ELS_INT3 = prove
 (`!k:int. -- &2 < k /\ k < &2 ==> k = -- &1 \/ k = &0 \/ k = &1`,
  INT_ARITH_TAC);;

let S2N_ELS_GT = prove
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
  DISCH_THEN(MP_TAC o MATCH_MP S2N_ELS_INT3) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC);;

let S2N_ELS_IVAL_WORD = prove
 (`!n. n < 2 EXP 31 ==> ival(word n:int32) = &n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_IWORD] THEN
  MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let S2N_ELS_ZX_COUNT = prove
 (`!n. n < 256
       ==> word_zx(word_zx(word_zx(word n:byte):int32):int64):int32 =
           word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 8 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
  (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_ELS_ZX_NEXT = prove
 (`!i. word_zx(word_add (word i) (word 1):int64):int32 = word(i + 1)`,
  GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_ELS_LE = prove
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
  ASM_SIMP_TAC[S2N_ELS_ZX_COUNT; S2N_ELS_ZX_NEXT; S2N_ELS_GT] THEN
  SUBGOAL_THEN `ival(word n:int32) = &n /\ ival(word(i + 1):int32) = &(i + 1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_ELS_IVAL_WORD THEN ASM_ARITH_TAC;
    REWRITE_TAC[INT_OF_NUM_LT] THEN ARITH_TAC]);;

(* A call of s2n_extension_send that succeeds for a type that is sent, and   *)
(* the high water mark after an extension                                    *)

let S2N_ELS_CALL_OK = prove
 (`!iana resp minv b d err av rcv bsize w.
     s2n_els_call_error_gcc13_O2 iana resp minv b d err av rcv bsize w =
     NONE /\
     s2n_els_sent_gcc13_O2 iana resp minv b av rcv
     ==> w + 4 + LENGTH d <= bsize`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_els_call_error_gcc13_O2] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  ASM_ARITH_TAC);;

let S2N_ELS_MAX2 = prove
 (`!h n x. MAX (MAX h n) (n + x) = MAX h (n + x)`,
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

(* The count byte at the loop entry: CBZ w1 on it                            *)

let S2N_ELS_CBZ = prove
 (`!n. n < 256
       ==> (val(word_zx(word_zx(word_zx(word n:byte):int32):int64):int32) =
            0 <=> n = 0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_ELS_ZX_COUNT] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the cases of the corollary: the facts of the connection that  *)
(* the theorem of s2n_extension_send needs and its parts (below, at and      *)
(* above the bitmap of the requests sent and the 9 bytes of the fields of    *)
(* handshake.io), from its bytes at s0, which the big step carries over; the *)
(* big step with that theorem (an assumption); and the ends of the paths: an *)
(* error, nothing written, an extension written.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ELS_NOT_SENT = prove
 (`!iana resp minv b av rcv.
     (bit 0 resp /\ ~ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 iana) \/
      val(av:byte) < val(minv:int16) \/ ~b) <=>
     ~s2n_els_sent_gcc13_O2 iana resp minv b av rcv`,
  REWRITE_TAC[s2n_els_sent_gcc13_O2] THEN CONV_TAC TAUT);;

let S2N_ELS_READ_WORD8 = prove
 (`!(a:int64) s.
     read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[bytes8; asword; through; read; READ_COMPONENT_COMPOSE]);;

let S2N_ELS_BYTES_CONV =
  SIMP_CONV[S2N_EXTENSION_SEND_IO_BYTES; S2N_EXTENSION_SEND_PUT_BYTES;
            ARITH];;

(* The parts of the connection at the state sname from its bytes c          *)

let S2N_ELS_PARTS_TAC sname =
  let s = mk_var(sname,`:armstate`) in
  let lhs = mk_comb(`read (memory :> bytes(conn:int64,4280))`,s) in
  FIRST_ASSUM(fun cth ->
    if is_eq(concl cth) && lhand(concl cth) = lhs then
     let part (k,m) =
       let th = MATCH_MP S2N_ELS_READ_PART
                 (CONJ cth (EQT_ELIM(NUM_REDUCE_CONV
                   (mk_binop `(<=):num->num->bool`
                     (mk_binop `(+):num->num->num` (mk_small_numeral k)
                        (mk_small_numeral m)) `4280`)))) in
       CONV_RULE(RAND_CONV(TRY_CONV S2N_ELS_BYTES_CONV) THENC
                 LAND_CONV(REWRITE_CONV[WORD_ADD_0])) th in
     MAP_EVERY (fun km -> ASSUME_TAC(part km))
      [0,80; 83,1817; 1909,2371; 1900,9]
    else NO_TAC);;

let S2N_ELS_CC_FACTS_TAC =
  S2N_ELS_PARTS_TAC "s0" THEN
  FIRST_ASSUM(fun cth ->
    if is_eq(concl cth) &&
       lhand(concl cth) = `read (memory :> bytes(conn,4280)) s0` then
     let part (k,m) =
       let th = MATCH_MP S2N_ELS_READ_PART
                 (CONJ cth (EQT_ELIM(NUM_REDUCE_CONV
                   (mk_binop `(<=):num->num->bool`
                     (mk_binop `(+):num->num->num` (mk_small_numeral k)
                        (mk_small_numeral m)) `4280`)))) in
       CONV_RULE(RAND_CONV S2N_ELS_BYTES_CONV) th in
     let av = part (163,1) and rcv = part (83,3) in
     let av' = REWRITE_RULE[GSYM S2N_ELS_READ_WORD8]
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

let S2N_ELS_ENSURES_TAC ttac =
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
           (concl th) then ttac th else NO_TAC);;

let S2N_ELS_CALL0_TAC =
  DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_ELS_CC_FACTS_TAC THEN
  S2N_ELS_ENSURES_TAC MP_TAC THEN ARM_BIGSTEP_TAC S2N_ELS_EXEC "s1";;

let S2N_ELS_ERR_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[option_DISTINCT; s2n_els_code_gcc13_O2] THEN S2N_ELS_FRAME_TAC;;

let S2N_ELS_NOT_SENT_TAC =
  S2N_ELS_CALL0_TAC THEN
  SUBGOAL_THEN `MAX (val(hwm:int32)) (val(wc:int32)) = val hwm`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `b <= a ==> MAX a b = a`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[LENGTH; ADD_CLAUSES; APPEND_NIL; WORD_ADD_0; WORD_VAL] THEN
  S2N_ELS_FRAME_TAC;;

(* The bytes of the connection at s1 after an extension written, from its    *)
(* parts: those that the call leaves, the bitmap and the fields              *)

let S2N_ELS_READ_BOUND3 = prove
 (`!(a:int64) x s.
     read (memory :> bytes(a,3)) s = x ==> x < 2 EXP 24 /\ x < 16777216`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`a:int64`; `3`; `read memory (s:armstate)`]
    READ_BYTES_BOUND) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[]);;

let S2N_ELS_FIELDS_BOUND = prove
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

let S2N_ELS_INS_TAC ins =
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

(* The 9 bytes of the fields of the stuffer in the connection at a state     *)

let S2N_ELS_PART1900_TAC ins =
  if ins then
    REWRITE_TAC[s2n_extension_send_io_gcc13_O2; S2N_ELS_FIELDS9] THEN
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
    REWRITE_TAC[S2N_ELS_FIELDS_BOUND]
  else
    REWRITE_TAC[s2n_extension_send_io_gcc13_O2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[s2n_extension_send_io_gcc13_O2]) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(BINOP_CONV S2N_ELS_BYTES_CONV) THEN
    REFL_TAC;;

(* A goal read (memory :> bytes(conn,4280)) s = y with y as from io and put: *)
(* from the parts at s                                                       *)

let S2N_ELS_JOIN_TAC ins =
  W(fun (asl,w) ->
    let s = rand(lhand w) in
    let bm = mk_comb(
      `read (memory :> bytes(word_add (conn:int64) (word 80),3))`,s) in
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ELS_READ_BOUND3 o
      check (fun th -> is_eq(concl th) && lhand(concl th) = bm))) THEN
  MATCH_MP_TAC S2N_ELS_CONN_JOIN THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[s2n_extension_send_io_gcc13_O2] THEN TRY COND_CASES_TAC THEN
    REPEAT(MATCH_MP_TAC S2N_ELS_PUT_BOUND THEN
           CONJ_TAC THENL [ALL_TAC; CONV_TAC NUM_REDUCE_CONV]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN CONV_TAC(RAND_CONV S2N_ELS_BYTES_CONV) THEN
    REFL_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC(RAND_CONV S2N_ELS_BYTES_CONV) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN CONV_TAC(RAND_CONV S2N_ELS_BYTES_CONV) THEN
    REFL_TAC;
    S2N_ELS_PART1900_TAC ins;
    ASM_REWRITE_TAC[] THEN CONV_TAC(RAND_CONV S2N_ELS_BYTES_CONV) THEN
    REFL_TAC];;

let S2N_ELS_CONN1_TAC ins =
  SUBGOAL_THEN (vsubst [(if ins then `T` else `F`),`ins:bool`]
   `read (memory :> bytes(conn,4280)) s1 =
    s2n_extension_send_io_gcc13_O2 ins
     (s2n_extension_send_put_gcc13_O2 base 80 3
       (if bit 0 (resp:byte) then snt
        else s2n_extension_send_mark_gcc13_O2 snt
              (s2n_extension_id_gcc13_O2 iana)))
     (word_add wc (word(4 + LENGTH(d:byte list))))
     (word(MAX (val(hwm:int32)) (val(wc:int32) + 4 + LENGTH d)))
     (word_and fl (word 251))`)
  ASSUME_TAC THENL [S2N_ELS_JOIN_TAC ins; ALL_TAC];;

let S2N_ELS_SUCCESS_TAC ins =
  MP_TAC(SPECL [`bdata:int64`; `w0:num`; `pre:byte list`;
                `tls_extension(iana,d)`; `s1:armstate`] S2N_ELS_PREFIX) THEN
  ASM_REWRITE_TAC[S2N_ELS_LENGTH_EXTENSION] THEN DISCH_TAC THEN
  S2N_ELS_CONN1_TAC ins THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[S2N_ELS_LENGTH_EXTENSION; COND_SWAP] THEN
  S2N_ELS_FRAME_TAC;;

(* ------------------------------------------------------------------------- *)
(* The merged corollary of the theorem of s2n_extension_send for a type:     *)
(* either the error of s2n_els_call_error_gcc13_O2, or the success, with the *)
(* extension written (or nothing), the bytes pre before the write cursor     *)
(* (from w0), the bitmap of the requests sent with the bit of a request sent *)
(* and the connection with that bitmap and the new fields of the stuffer, in *)
(* one frame whose region of the blob starts at w1 <= w0. The bytes of the   *)
(* connection are given as base with the bitmap snt and the fields.          *)
(* ------------------------------------------------------------------------- *)

let S2N_ELS_SEND_CALL_STMT =
 `!ext conn out ins iana resp minv sendf shouldf base av rcv snt b d err
   bdata bsize rc wc hwm fl w1 w0 pre pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev xa xl xv.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 336 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_extension_send_should_send_xcontract_gcc13_O2 shouldf 256 pc
      tga mmf msf tlsb ea el ev xa xl xv conn
      (s2n_extension_send_io_gcc13_O2 ins
        (s2n_extension_send_put_gcc13_O2 base 80 3 snt) wc hwm fl) b /\
     s2n_extension_send_send_xcontract_gcc13_O2 sendf 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn
      (s2n_extension_send_io_gcc13_O2 ins
        (s2n_extension_send_put_gcc13_O2 base 80 3 snt)
        (word_add wc (word 4)) (word(MAX (val hwm) (val wc + 4))) fl) d /\
     s2n_extension_send_send_error_xcontract_gcc13_O2 sendf 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn
      (s2n_extension_send_io_gcc13_O2 ins
        (s2n_extension_send_put_gcc13_O2 base 80 3 snt)
        (word_add wc (word 4)) (word(MAX (val hwm) (val wc + 4))) fl)
      d err /\
     ~(ext = word 0) /\ ~(shouldf = word 0) /\ ~(sendf = word 0) /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     word(s2n_extension_send_bytes_gcc13_O2 base 163 1) = av /\
     s2n_extension_send_bytes_gcc13_O2 base 83 3 = rcv /\
     snt < 2 EXP 24 /\ base < 2 EXP (8 * 4280) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     (val bsize < val wc + 4 + LENGTH d ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\
     w1 <= w0 /\ w0 + LENGTH pre = val wc /\
     (if ins then out = word_add conn (word 1872)
      else nonoverlapping (out,40) (conn,4280)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 336),336))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl] /\
     ALL (nonoverlapping (ext,40))
         [word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
          ea,el; ext,40; xa,xl] /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize; ext,40; xa,xl] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size; ext,40; xa,xl]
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
               read (memory :> bytes(conn,s2n_connection_size)) s =
               s2n_extension_send_io_gcc13_O2 ins
                (s2n_extension_send_put_gcc13_O2 base 80 3 snt) wc hwm fl /\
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
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv)
          (\s. read PC s = returnaddress /\
               (if s2n_els_call_error_gcc13_O2 iana resp minv b d err av rcv
                     (val bsize) (val wc) = NONE
                then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc
                   (word(LENGTH(if s2n_els_sent_gcc13_O2 iana resp minv b av
                                     rcv
                                then tls_extension(iana,d) else []))) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm)
                    (val wc +
                     LENGTH(if s2n_els_sent_gcc13_O2 iana resp minv b av rcv
                            then tls_extension(iana,d) else []))) /\
                  read (memory :> bytes8(word_add out (word 36))) s =
                  (if s2n_els_sent_gcc13_O2 iana resp minv b av rcv
                   then word_and fl (word 251) else fl) /\
                  read (memory :> bytelist(word_add bdata (word w0),
                    LENGTH pre +
                    LENGTH(if s2n_els_sent_gcc13_O2 iana resp minv b av rcv
                           then tls_extension(iana,d) else []))) s =
                  APPEND pre (if s2n_els_sent_gcc13_O2 iana resp minv b av rcv
                              then tls_extension(iana,d) else []) /\
                  read (memory :> bytes(conn,s2n_connection_size)) s =
                  s2n_extension_send_io_gcc13_O2 ins
                   (s2n_extension_send_put_gcc13_O2 base 80 3
                     (if s2n_els_sent_gcc13_O2 iana resp minv b av rcv /\
                         ~bit 0 resp
                      then s2n_extension_send_mark_gcc13_O2 snt
                            (s2n_extension_id_gcc13_O2 iana)
                      else snt))
                   (word_add wc
                     (word(LENGTH(if s2n_els_sent_gcc13_O2 iana resp minv b
                                       av rcv
                                  then tls_extension(iana,d) else []))))
                   (word(MAX (val hwm)
                     (val wc +
                      LENGTH(if s2n_els_sent_gcc13_O2 iana resp minv b av rcv
                             then tls_extension(iana,d) else []))))
                   (if s2n_els_sent_gcc13_O2 iana resp minv b av rcv
                    then word_and fl (word 251) else fl) /\
                  read (memory :> bytes(word_add conn (word 80),3)) s =
                  (if s2n_els_sent_gcc13_O2 iana resp minv b av rcv /\
                      ~bit 0 resp
                   then s2n_extension_send_mark_gcc13_O2 snt
                         (s2n_extension_id_gcc13_O2 iana)
                   else snt)
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_els_code_gcc13_O2
                        (s2n_els_call_error_gcc13_O2 iana resp minv b d err av
                          rcv (val bsize) (val wc)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 336),336);
                      memory :> bytes(word_add bdata (word w1),val bsize - w1);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn (word 80),3);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_ELS_SEND_CALL = prove
 (S2N_ELS_SEND_CALL_STMT,
  let case_tac ins =
    S2N_ELS_INS_TAC ins THEN
    (* The separation of the 9 bytes of the fields from the parts of the    *)
    (* connection that the call leaves                                       *)
    SUBGOAL_THEN
     `nonoverlapping (word_add out (word 28),9) (conn:int64,80) /\
      nonoverlapping (word_add out (word 28),9)
                     (word_add conn (word 83),1817) /\
      nonoverlapping (word_add out (word 28),9)
                     (word_add conn (word 1909),2371)`
    STRIP_ASSUME_TAC THENL
     [(if ins then
         FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
           concl th = `word_add conn (word 1872) = out:int64`))
       else ALL_TAC) THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`ext:int64`; `conn:int64`; `out:int64`; `ins:bool`; `iana:int16`;
      `resp:byte`; `minv:int16`; `sendf:int64`; `shouldf:int64`;
      `s2n_extension_send_put_gcc13_O2 base 80 3 snt`; `av:byte`;
      `rcv:num`; `snt:num`; `b:bool`; `d:byte list`; `err:num`;
      `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
      `fl:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
      `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`]
     S2N_EXTENSION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[S2N_ELS_NOT_SENT; s2n_els_call_error_gcc13_O2] THEN
    ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THEN
    ASM_REWRITE_TAC[option_DISTINCT; s2n_els_code_gcc13_O2] THENL
     [ALL_TAC; S2N_ELS_CALL0_TAC THEN S2N_ELS_ERR_FINAL_TAC] THEN
    ASM_CASES_TAC `s2n_els_sent_gcc13_O2 iana resp minv b av rcv` THEN
    ASM_REWRITE_TAC[] THENL [ALL_TAC; S2N_ELS_NOT_SENT_TAC] THEN
    ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 4` THEN
    ASM_REWRITE_TAC[COND_ID] THENL
     [S2N_ELS_CALL0_TAC THEN S2N_ELS_ERR_FINAL_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + 2)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC
     `val(bsize:int32) < val(wc:int32) + 4 + LENGTH(d:byte list)`
    THEN ASM_REWRITE_TAC[] THENL
     [S2N_ELS_CALL0_TAC THEN S2N_ELS_ERR_FINAL_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `2 EXP 16 <= LENGTH(d:byte list)` THEN
    ASM_REWRITE_TAC[] THENL
     [S2N_ELS_CALL0_TAC THEN S2N_ELS_ERR_FINAL_TAC; ALL_TAC] THEN
    S2N_ELS_CALL0_TAC THEN S2N_ELS_SUCCESS_TAC ins in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  ASM_CASES_TAC `ins:bool` THENL [case_tac true; case_tac false]);;

(* ------------------------------------------------------------------------- *)
(* The end of the function at 0x44874, after the loop or for a list with no  *)
(* types: s2n_stuffer_write_vector_size for the reservation of 2 bytes at    *)
(* sp + 64 (the address in x21), the result 0 or -1 by an ASR of w0, and the *)
(* return. The bytes l of the extensions are at wc + 2, after the 2 bytes    *)
(* reserved at the write cursor wc of the start, the cursors and the flags   *)
(* are those that the calls of s2n_extension_send left, and the bitmap of    *)
(* the requests sent is carried over.                                        *)
(* ------------------------------------------------------------------------- *)

(* s2n_stuffer_write_vector_size for a reservation of 2 bytes                *)

let S2N_ELS_VECTOR_SIZE =
  let th = SPECL [`reservation:int64`; `st:int64`; `rwc:int32`; `word 2:byte`]
             S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let nth = prove(`val(word 2:byte) = 2 /\ ~(word 2:byte = word 0) /\
                   (4 < 2 <=> F) /\ 2 EXP (8 * 2) = 65536`,
                  CONV_TAC(DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV)) in
  GENL [`reservation:int64`; `st:int64`; `rwc:int32`] (REWRITE_RULE[nth] th);;

(* Calls of functions in the image, steps to the return, the local slots of  *)
(* the frame (the list pointer at sp + 56 and the reservation at sp + 64)    *)
(* are not NULL, and the value of the high water mark                        *)

let S2N_ELS_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ELS_EXEC, th);;

let S2N_ELS_RUN_TAC = S2N_RUN_TAC (S2N_ELS_EXEC, []);;

let S2N_ELS_SLOT_NONZERO = prove
 (`!sp:int64. 416 <= val sp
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
  ASM_SIMP_TAC[ARITH_RULE `416 <= n ==> 24 <= n /\ 16 <= n`] THEN
  ASM_ARITH_TAC);;

let S2N_ELS_VAL_MAX32 = prove
 (`!(h:int32) n.
     n < 2 EXP 32 ==> val(word(MAX (val h) n):int32) = MAX (val h) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `h:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32; MAX] THEN ASM_ARITH_TAC);;

let S2N_ELS_EXIT_STMT =
 `!conn out es snt bdata bsize rc wc hwm fl pc stackpointer
   tga tlsb ea el ev ra x19 x20 x21 x22 x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 416 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(out = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val(hwm:int32) /\ val hwm <= val bsize /\
     val wc + 2 + LENGTH(tls_list tls_extension es) <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 416),416))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_add conn (word 80),3))
         [word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          out,40; bdata,val bsize] /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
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
               read (memory :> bytes(word_add conn (word 80),3)) s = snt /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s =
               word(val wc + 2 + LENGTH(tls_list tls_extension es)) /\
               read (memory :> bytes32(word_add out (word 32))) s =
               word(MAX (val hwm)
                        (val wc + 2 + LENGTH(tls_list tls_extension es))) /\
               read (memory :> bytes8(word_add out (word 36))) s =
               (if es = [] then fl else word_and fl (word 251)) /\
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
               (if 2 EXP 16 <= LENGTH(tls_list tls_extension es) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SIZE_MISMATCH
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word(LENGTH(tls_extensions es))) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + LENGTH(tls_extensions es))) /\
                  read (memory :> bytes8(word_add out (word 36))) s =
                  (if es = [] then fl else word_and fl (word 251)) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                         LENGTH(tls_extensions es))) s =
                  tls_extensions es /\
                  read (memory :> bytes(word_add conn (word 80),3)) s = snt))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 416),416);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn (word 80),3);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_ELS_VAL2 = prove(`val(word 2:byte) = 2`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_ELS_EXIT = prove
 (S2N_ELS_EXIT_STMT,
  let call_tac =
    SUBGOAL_THEN
     `val(wcn:int32) - val(wc:int32) - 2 = LENGTH(l:byte list) /\
      ~(val wcn < val wc + 2) /\ ~(val wc < val(rc:int32)) /\
      val wc + 2 + LENGTH l <= MAX (val(hwm:int32)) (val wc + 2 + LENGTH l) /\
      MAX (val hwm) (val wc + 2 + LENGTH l) <= val(bsize:int32)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MAX] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    S2N_ELS_SIM S2N_ELS_VECTOR_SIZE
     [`word_add (word_sub stackpointer (word 80)) (word 64):int64`;
      `out:int64`; `wc:int32`; `bdata:int64`; `bsize:int32`; `rc:int32`;
      `wcn:int32`; `hwmn:int32`; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 3 THEN
    S2N_ELS_RUN_TAC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              tls_extensions; LENGTH_TLS_VECTOR] THEN
  STRIP_TAC THEN
  ABBREV_TAC `l = tls_list tls_extension es` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ELS_SLOT_NONZERO) THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word(val(wc:int32) + 2 + LENGTH(l:byte list)):int32) =
                val wc + 2 + LENGTH l` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELS_VAL_WORD32 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word(MAX (val(hwm:int32))
                  (val(wc:int32) + 2 + LENGTH(l:byte list))):int32) =
                MAX (val hwm) (val wc + 2 + LENGTH l)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELS_VAL_MAX32 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add wc (word (2 + LENGTH(l:byte list))) =
                word(val(wc:int32) + 2 + LENGTH l)` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  ABBREV_TAC `wcn:int32 = word(val(wc:int32) + 2 + LENGTH(l:byte list))` THEN
  ABBREV_TAC `hwmn:int32 = word(MAX (val(hwm:int32))
                  (val(wc:int32) + 2 + LENGTH(l:byte list)))` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_ELS_EXEC (1--2) THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 16 = 65536`] THEN
  ASM_CASES_TAC `65536 <= LENGTH(l:byte list)` THEN ASM_REWRITE_TAC[] THEN
  call_tac THENL
   [S2N_ELS_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;
    MP_TAC(SPECL [`bdata:int64`; `wc:int32`; `word 2:byte`; `wcn:int32`;
                  `l:byte list`; `s8:armstate`]
      S2N_STUFFER_WRITE_VECTOR_SIZE_TLS_VECTOR) THEN
    ASM_REWRITE_TAC[S2N_ELS_VAL2; ADD_SUB2] THEN DISCH_TAC THEN
    S2N_ELS_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The loop, from the call of s2n_extension_send for the type i at 0x44844   *)
(* to the return. CT is a predicate of the state that gives the constant     *)
(* data (the entry of the list at L with the array arr and the number n, the *)
(* table of the ids, the array and the types) and that the frame preserves.  *)
(* ------------------------------------------------------------------------- *)

let s2n_els_frame_gcc13_O2 = new_definition
 `s2n_els_frame_gcc13_O2 (stackpointer:int64) (bdata:int64) (bsize:int32)
                         (wc:int32) (out:int64) (conn:int64) (tlsb:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 416),416);
              memory :> bytes(word_add bdata (word(val wc)),
                              val bsize - val wc);
              memory :> bytes(word_add out (word 28),9);
              memory :> bytes(word_add conn (word 80),3);
              memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_ELS_LOOP_STMT =
 `!n conn out ins L arr tys iana resp minv sendf shouldf b d err cc av rcv
   snt bdata bsize rc wc hwm fl CT pc stackpointer tga mmf msf tlsb ea el ev
   xa xl xv ra x19 x20 x21 x22 x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 416 <= val stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!j. j < n
          ==> s2n_extension_send_should_send_xcontract_gcc13_O2 (shouldf j)
               256 pc tga mmf msf tlsb ea el ev xa xl xv conn
               (s2n_els_conn_gcc13_O2 ins cc wc hwm fl
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 2)
               (b j) /\
              s2n_extension_send_send_xcontract_gcc13_O2 (sendf j)
               256 pc tga mmf msf tlsb ea el ev xa xl xv ins conn
               (s2n_els_conn_gcc13_O2 ins cc wc hwm fl
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 6)
               (d j) /\
              s2n_extension_send_send_error_xcontract_gcc13_O2 (sendf j)
               256 pc tga mmf msf tlsb ea el ev xa xl xv ins conn
               (s2n_els_conn_gcc13_O2 ins cc wc hwm fl
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 6)
               (d j) (err j) /\
              ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
              ~(sendf j = word 0)) /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     word(s2n_extension_send_bytes_gcc13_O2 cc 163 1) = av /\
     s2n_extension_send_bytes_gcc13_O2 cc 83 3 = rcv /\
     cc < 2 EXP (8 * 4280) /\
     val rc <= val wc /\ val wc <= val(hwm:int32) /\ val hwm <= val bsize /\
     (val bsize < val wc + 2 + s2n_els_room_gcc13_O2 d n ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\
     (if ins then out = word_add conn (word 1872)
      else nonoverlapping (out,40) (conn,4280)) /\
     nonoverlapping (out,40) (word_add conn (word 80),3) /\
     (!s s'. CT s /\
             s2n_els_frame_gcc13_O2 stackpointer bdata bsize wc out conn tlsb
              s s'
             ==> CT s') /\
     (!s. CT s
          ==> read (memory :> bytes64 L) s = arr /\
              read (memory :> bytes8(word_add L (word 8))) s = word n /\
              (!i. i < 60
                   ==> read (memory :> bytes8
                              (word(pc + data_s2n_extension_ianas_to_ids +
                                    i))) s =
                       word(s2n_extension_id_gcc13_O2(word i))) /\
              (!j. j < n
                   ==> read (memory :> bytes64(word_add arr (word(8 * j))))
                            s = tys j /\
                       read (memory :> bytes16(tys j)) s = iana j /\
                       read (memory :> bytes8(word_add (tys j)
                              (word s2n_extension_type__is_response))) s =
                       resp j /\
                       read (memory :> bytes16(word_add (tys j)
                              (word s2n_extension_type__minimum_version)))
                            s = minv j /\
                       read (memory :> bytes64(word_add (tys j)
                              (word s2n_extension_type__send))) s =
                       sendf j /\
                       read (memory :> bytes64(word_add (tys j)
                              (word s2n_extension_type__should_send))) s =
                       shouldf j)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 416),416))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el; xa,xl] /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize; xa,xl] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size; xa,xl] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
                conn,s2n_connection_size; out,40; bdata,val bsize])
     ==> !k i.
           i + k + 1 = n /\
           s2n_els_error_gcc13_O2 iana resp minv b d err av rcv (val bsize)
            (val wc + 2) i = NONE /\
           val wc + 2 +
           LENGTH(tls_list tls_extension
                   (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)) <=
           val bsize
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s = word(pc + 0x44844) /\
                     read SP s = word_sub stackpointer (word 80) /\
                     read X0 s = L /\ read X19 s = word i /\
                     read X20 s = out /\
                     read X21 s =
                     word_add (word_sub stackpointer (word 80)) (word 64) /\
                     read X22 s = conn /\
                     read (memory :> bytes64(word_sub stackpointer (word 80)))
                          s = x29 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 8))) s = ra /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 16))) s =
                     x19 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 24))) s =
                     x20 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 32))) s =
                     x21 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 40))) s =
                     x22 /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 56))) s = L /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 64))) s =
                     out /\
                     read (memory :> bytes32(word_add
                       (word_sub stackpointer (word 80)) (word 72))) s =
                     wc /\
                     read (memory :> bytes8(word_add
                       (word_sub stackpointer (word 80)) (word 76))) s =
                     word 2 /\
                     CT s /\
                     read (memory :> bytes(conn,s2n_connection_size)) s =
                     s2n_els_conn_gcc13_O2 ins cc wc hwm fl
                      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)
                      (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt i)
                      2 /\
                     read (memory :> bytes(word_add conn (word 80),3)) s =
                     s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt i /\
                     read (memory :> bytes64 out) s = bdata /\
                     read (memory :> bytes32(word_add out (word 8))) s =
                     bsize /\
                     read (memory :> bytes32(word_add out (word 24))) s =
                     rc /\
                     read (memory :> bytes32(word_add out (word 28))) s =
                     word(val wc + 2 +
                          LENGTH(tls_list tls_extension
                           (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                             i))) /\
                     read (memory :> bytes32(word_add out (word 32))) s =
                     word(MAX (val hwm)
                       (val wc + 2 +
                        LENGTH(tls_list tls_extension
                         (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                           i)))) /\
                     read (memory :> bytes8(word_add out (word 36))) s =
                     (if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i = []
                      then fl else word_and fl (word 251)) /\
                     read (memory :> bytelist
                       (word_add bdata (word(val wc + 2)),
                        LENGTH(tls_list tls_extension
                         (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                           i)))) s =
                     tls_list tls_extension
                      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i) /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes64(word(pc + got_memmove))) s =
                     mmf /\
                     read (memory :> bytes64(word(pc + got_memset))) s =
                     msf /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev /\
                     read (memory :> bytes(xa,xl)) s = xv)
                (\s. read PC s = ra /\ read SP s = stackpointer /\
                     read X19 s = x19 /\ read X20 s = x20 /\
                     read X21 s = x21 /\ read X22 s = x22 /\
                     read X29 s = x29 /\ read X30 s = ra /\
                     (if ~(s2n_els_error_gcc13_O2 iana resp minv b d err av rcv
                            (val bsize) (val wc + 2) n = NONE) then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word(s2n_els_code_gcc13_O2
                              (s2n_els_error_gcc13_O2 iana resp minv b d err
                                av rcv
                                (val bsize) (val wc + 2) n))
                      else if 2 EXP 16 <=
                              LENGTH(tls_list tls_extension
                               (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                 rcv n))
                      then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_SIZE_MISMATCH
                      else
                        read X0 s = word 0 /\
                        read (memory :> bytes32(word_add out (word 28))) s =
                        word_add wc
                         (word(LENGTH(tls_extensions
                           (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                             n)))) /\
                        read (memory :> bytes32(word_add out (word 32))) s =
                        word(MAX (val hwm)
                          (val wc + LENGTH(tls_extensions
                           (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                             n)))) /\
                        read (memory :> bytes8(word_add out (word 36))) s =
                        (if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                          n = []
                         then fl else word_and fl (word 251)) /\
                        read (memory :> bytelist(word_add bdata (word(val wc)),
                          LENGTH(tls_extensions
                           (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                             n))))
                             s =
                        tls_extensions
                         (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n) /\
                        read (memory :> bytes(word_add conn (word 80),3)) s =
                        s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n))
                (s2n_els_frame_gcc13_O2 stackpointer bdata bsize wc out conn
                  tlsb)`;;

(* ------------------------------------------------------------------------- *)
(* Tactics for an iteration: the facts of the type i (from CT at s0, the     *)
(* pointer of the type abbreviated, as NONOVERLAPPING_TAC needs a variable), *)
(* the arithmetic before the simulation (it is slow with the facts of the    *)
(* states), the steps to the call of s2n_extension_send and the instance of  *)
(* S2N_ELS_SEND_CALL, CT at the current state (from CT s0 and the frame so   *)
(* far), and the test of the loop.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_ELS_ROOM_MONO2 = prove
 (`!d m n. m <= n ==> s2n_els_room_gcc13_O2 d m <= s2n_els_room_gcc13_O2 d n`,
  MESON_TAC[LE_EXISTS; S2N_ELS_ROOM_MONO]);;

let S2N_ELS_GROW = prove
 (`!bs w l m r (f:byte) (g:byte).
     (bs < w + 2 + r ==> ~bit 1 f) /\ l + 4 + m <= r /\ (bit 1 g <=> bit 1 f)
     ==> (bs < (w + 2 + l) + 4 + m ==> ~bit 1 g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_ELS_FL_BIT1 = prove
 (`!p (fl:byte).
     bit 1 (if p then fl else word_and fl (word 251)) <=> bit 1 fl`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[S2N_ELS_FLAGS_AND]);;

let S2N_ELS_CT_FACTS_TAC s =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `CT:armstate->bool`)) (concl th) &&
       not(can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "s2n_els_frame_gcc13_O2")) (concl th))
    then MP_TAC(SPEC s th) else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

let S2N_ELS_ITER_SETUP_TAC =
  SUBGOAL_THEN `i < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `i < 256` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `shouldf:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
            "s2n_extension_send_should_send_xcontract_gcc13_O2")) (concl th)
    then MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  RULE_ASSUM_TAC(fun th ->
    if not(is_forall(concl th)) &&
       can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "s2n_els_conn_gcc13_O2")) (concl th)
    then REWRITE_RULE[s2n_els_conn_gcc13_O2] th else th) THEN
  REWRITE_TAC[s2n_els_conn_gcc13_O2] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
            "nonoverlapping")) (concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th)
    then MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ALL] THEN STRIP_TAC] THEN
  ABBREV_TAC `pre = tls_list tls_extension
                     (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)` THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word(val(wc:int32) + 2 + LENGTH(pre:byte list)):int32) =
                val wc + 2 + LENGTH pre` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELS_VAL_WORD32 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word(MAX (val(hwm:int32))
                  (val(wc:int32) + 2 + LENGTH(pre:byte list))):int32) =
                MAX (val hwm) (val wc + 2 + LENGTH pre)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELS_VAL_MAX32 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(rc:int32) <= val(wc:int32) + 2 + LENGTH(pre:byte list) /\
    val wc + 2 + LENGTH pre <=
    MAX (val(hwm:int32)) (val wc + 2 + LENGTH pre) /\
    MAX (val hwm) (val wc + 2 + LENGTH pre) <= val(bsize:int32) /\
    val wc <= val wc + 2 /\
    336 <= val(word_sub stackpointer (word 80):int64) /\
    aligned 16 (word_sub stackpointer (word 80):int64)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC; ARITH_TAC; REWRITE_TAC[MAX] THEN ASM_ARITH_TAC;
      ARITH_TAC;
      REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      ALIGNED_WORD_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(pre:byte list) + 4 + LENGTH((d:num->byte list) i) <=
                s2n_els_room_gcc13_O2 d n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                  `b:num->bool`; `d:num->byte list`; `av:byte`; `rcv:num`;
                  `i:num`] S2N_ELS_ROOM_BOUND) THEN
    MP_TAC(SPECL [`d:num->byte list`; `SUC i`; `n:num`]
      S2N_ELS_ROOM_MONO2) THEN
    ASM_REWRITE_TAC[s2n_els_room_gcc13_O2] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(bsize:int32) < (val(wc:int32) + 2 + LENGTH(pre:byte list)) + 4 +
                       LENGTH((d:num->byte list) i)
    ==> ~bit 1 (if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i = []
                then fl:byte else word_and fl (word 251))` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELS_GROW THEN
    EXISTS_TAC `s2n_els_room_gcc13_O2 d n` THEN EXISTS_TAC `fl:byte` THEN
    ASM_REWRITE_TAC[S2N_ELS_FL_BIT1];
    ALL_TAC];;

let S2N_ELS_IO_CONG = prove
 (`!ins x (a:int32) (b:int32) (c:byte) a' b' c'.
     a = a' /\ b = b' /\ c = c'
     ==> s2n_extension_send_io_gcc13_O2 ins x a b c =
         s2n_extension_send_io_gcc13_O2 ins x a' b' c'`,
  SIMP_TAC[]);;

(* The send contracts of the type i at the bytes that s2n_extension_send     *)
(* gives them (the cursors after the reservation of 4 bytes)                 *)

let S2N_ELS_CONTRACT6_TAC =
  let field_tac =
    FIRST [REFL_TAC;
           REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN
           ASM_REWRITE_TAC[] THEN ARITH_TAC;
           AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[MAX] THEN
           ARITH_TAC] in
  let peel k = funpow k (fun t -> AP_THM_TAC THEN t) AP_TERM_TAC in
  FIRST_ASSUM(fun th ->
    let c = concl th in
    let name t = is_const t &&
      (fst(dest_const t) = "s2n_extension_send_send_xcontract_gcc13_O2" ||
       fst(dest_const t) =
       "s2n_extension_send_send_error_xcontract_gcc13_O2") in
    if not(is_forall c) && can (find_term name) c then
      let k = if fst(dest_const(fst(strip_comb c))) =
                 "s2n_extension_send_send_xcontract_gcc13_O2" then 1 else 2 in
      MP_TAC th THEN MATCH_MP_TAC EQ_IMP THEN peel k THEN
      MATCH_MP_TAC S2N_ELS_IO_CONG THEN REPEAT CONJ_TAC THEN field_tac
    else NO_TAC);;

let S2N_ELS_BODY_TAC =
  REWRITE_TAC[s2n_els_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_ELS_CT_FACTS_TAC `s0:armstate` THEN
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = `read (memory :> bytes(conn,4280)) s0`
    then REWRITE_RULE[s2n_els_conn_gcc13_O2] th else th) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ELS_READ_BOUND3 o
    check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      `read (memory :> bytes(word_add conn (word 80),3)) s0`)) THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
     can (find_term ((=) `tys:num->int64`)) (concl th) &&
     can (find_term ((=) `s0:armstate`)) (concl th)
    then MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `ty = (tys:num->int64) i` THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add arr
                  (word (8 * val (word i:int64))))) s0 = ty`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `val(word i:int64) = i` SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < n` THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ARM_STEPS_TAC S2N_ELS_EXEC (1--6) THEN
  MP_TAC(SPECL [`ty:int64`; `conn:int64`; `out:int64`; `ins:bool`;
    `(iana:num->int16) i`; `(resp:num->byte) i`; `(minv:num->int16) i`;
    `(sendf:num->int64) i`; `(shouldf:num->int64) i`; `cc:num`; `av:byte`;
    `rcv:num`; `s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt i`;
    `(b:num->bool) i`; `(d:num->byte list) i`; `(err:num->num) i`;
    `bdata:int64`; `bsize:int32`; `rc:int32`;
    `word(val(wc:int32) + 2 + LENGTH(pre:byte list)):int32`;
    `word(MAX (val(hwm:int32))
              (val(wc:int32) + 2 + LENGTH(pre:byte list))):int32`;
    `(if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i = [] then fl
      else word_and fl (word 251)):byte`;
    `val(wc:int32)`; `val(wc:int32) + 2`; `pre:byte list`; `pc:num`;
    `word(pc + 280668):int64`; `word_sub stackpointer (word 80):int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`] S2N_ELS_SEND_CALL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [ARITH_TAC; NONOVERLAPPING_TAC; S2N_ELS_CONTRACT6_TAC];
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]];;

let S2N_ELS_CT_NOW_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_comb(`CT:armstate->bool`,s)) ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_els_frame_gcc13_O2")) (concl th))) THEN
      EXISTS_TAC `s0:armstate` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[s2n_els_frame_gcc13_O2;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_MONOTONE_MAYCHANGE_TAC];
      ALL_TAC] THEN
    S2N_ELS_CT_FACTS_TAC s);;

let S2N_ELS_LE_TAC =
  FIRST_ASSUM(fun th -> if concl th = `n < 256` then
    FIRST_ASSUM(fun th2 -> if concl th2 = `i < 256` then
      S2N_PC_TAC[MATCH_MP S2N_ELS_LE (CONJ th th2)] else NO_TAC)
    else NO_TAC);;

(* The facts for the next iteration (index SUC i), at the current state,     *)
(* from the postcondition of S2N_ELS_SEND_CALL (the old facts are removed,   *)
(* or the rewriting in the big steps takes them instead)                     *)

let S2N_ELS_NEXT_TAC =
  let tm_wc = `read (memory :> bytes32(word_add out (word 28))) s =
     word(val(wc:int32) + 2 +
          LENGTH(tls_list tls_extension
                  (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i))))`
  and tm_hwm = `read (memory :> bytes32(word_add out (word 32))) s =
     word(MAX (val(hwm:int32)) (val(wc:int32) + 2 +
          LENGTH(tls_list tls_extension
                  (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i)))))`
  and tm_fl = `read (memory :> bytes8(word_add out (word 36))) s =
     (if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i) = []
      then fl:byte else word_and fl (word 251))`
  and tm_bytes = `read (memory :> bytelist
       (word_add bdata (word(val(wc:int32) + 2)),
        LENGTH(tls_list tls_extension
                (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i)))))
                  s =
     tls_list tls_extension
      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i))`
  and tm_conn = `read (memory :> bytes(conn,4280)) s =
     s2n_els_conn_gcc13_O2 ins cc wc hwm fl
      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i))
      (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt (SUC i)) 2`
  and tm_snt = `read (memory :> bytes(word_add conn (word 80),3)) s =
     s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt (SUC i)`
  and tm_x19 = `read X19 s = word(SUC i)`
  and tm_err = `s2n_els_error_gcc13_O2 iana resp minv b d err av rcv
                  (val(bsize:int32)) (val(wc:int32) + 2) (SUC i) = NONE`
  and tm_bound = `val(wc:int32) + 2 +
     LENGTH(tls_list tls_extension
             (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i))) <=
     val(bsize:int32)` in
  let replace_read tm tac =
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = lhand tm then
        SUBGOAL_THEN tm ASSUME_TAC THENL [SUBST1_TAC th THEN tac; ALL_TAC]
      else NO_TAC) in
  let wc_tac =
    REWRITE_TAC[S2N_ELS_BYTES_SUC; LENGTH_APPEND] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC
  and hwm_tac =
    REWRITE_TAC[S2N_ELS_BYTES_SUC; LENGTH_APPEND] THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN REWRITE_TAC[S2N_ELS_MAX2; ADD_ASSOC]
  and fl_tac =
    ASM_REWRITE_TAC[S2N_ELS_EXTS_NIL_SUC] THEN
    TRY(COND_CASES_TAC THEN REWRITE_TAC[S2N_ELS_FLAGS_AND]) in
  W(fun (asl,w) ->
    let s = rand w in
    let inst t = subst [s,`s:armstate`] t in
    replace_read (inst tm_conn)
     (REWRITE_TAC[s2n_els_conn_gcc13_O2; s2n_els_snt_gcc13_O2] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_ELS_IO_CONG THEN
      REPEAT CONJ_TAC THENL [wc_tac; hwm_tac; fl_tac]) THEN
    replace_read (inst tm_snt)
     (REWRITE_TAC[s2n_els_snt_gcc13_O2] THEN ASM_REWRITE_TAC[]) THEN
    replace_read (inst tm_wc) wc_tac THEN
    replace_read (inst tm_hwm) hwm_tac THEN
    replace_read (inst tm_fl) fl_tac THEN
    SUBGOAL_THEN (inst tm_bytes) ASSUME_TAC THENL
     [REWRITE_TAC[S2N_ELS_BYTES_SUC; LENGTH_APPEND] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    replace_read (inst tm_x19) (REWRITE_TAC[ADD1; WORD_ADD]) THEN
    SUBGOAL_THEN tm_err ASSUME_TAC THENL
     [MP_TAC(REWRITE_RULE[GSYM ADD_ASSOC]
       (SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
               `b:num->bool`; `d:num->byte list`; `err:num->num`; `av:byte`;
               `rcv:num`; `val(bsize:int32)`; `val(wc:int32) + 2`; `i:num`]
         S2N_ELS_ERROR_SUC)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN tm_bound ASSUME_TAC THENL
     [REWRITE_TAC[S2N_ELS_BYTES_SUC; LENGTH_APPEND] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[LENGTH; ADD_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`(iana:num->int16) i`; `(resp:num->byte) i`;
                    `(minv:num->int16) i`;
                    `(b:num->bool) i`; `(d:num->byte list) i`;
                    `(err:num->num) i`; `av:byte`; `rcv:num`;
                    `val(bsize:int32)`;
                    `val(wc:int32) + 2 + LENGTH(pre:byte list)`]
        S2N_ELS_CALL_OK) THEN
      ASM_REWRITE_TAC[S2N_ELS_LENGTH_EXTENSION] THEN ARITH_TAC;
      ALL_TAC]);;

(* The ends of an iteration: the last type (S2N_ELS_EXIT), the error of the  *)
(* call (which stays the error of the list), and the next type (the          *)
(* induction hypothesis)                                                     *)

let S2N_ELS_EXIT_CALL_TAC =
  SUBGOAL_THEN `n = SUC i` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `i + 0 + 1 = n` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`conn:int64`; `out:int64`;
    `s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i)`;
    `s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt (SUC i)`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `pc:num`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `ra:int64`; `x19:int64`; `x20:int64`;
    `x21:int64`; `x22:int64`; `x29:int64`] S2N_ELS_EXIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_ELS_EXEC "s13" THEN S2N_ELS_FINAL_TAC;;
let S2N_ELS_ERRN_TAC =
  SUBGOAL_THEN
   `s2n_els_error_gcc13_O2 iana resp minv b d err av rcv (val(bsize:int32))
     (val(wc:int32) + 2) n =
    s2n_els_call_error_gcc13_O2 ((iana:num->int16) i) ((resp:num->byte) i)
     ((minv:num->int16) i) ((b:num->bool) i) ((d:num->byte list) i)
     ((err:num->num) i) av rcv
     (val bsize) (val wc + 2 + LENGTH(pre:byte list))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                  `b:num->bool`; `d:num->byte list`; `err:num->num`;
                  `av:byte`; `rcv:num`; `val(bsize:int32)`;
                  `val(wc:int32) + 2`; `SUC i`; `n - SUC i`]
      S2N_ELS_ERROR_STAYS) THEN
    MP_TAC(REWRITE_RULE[GSYM ADD_ASSOC]
     (SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
             `b:num->bool`; `d:num->byte list`; `err:num->num`; `av:byte`;
             `rcv:num`; `val(bsize:int32)`; `val(wc:int32) + 2`; `i:num`]
       S2N_ELS_ERROR_SUC)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `SUC i + (n - SUC i) = n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC];;
let S2N_ELS_IH_TAC =
  S2N_ELS_CT_NOW_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
          (concl th)
    then MP_TAC(SPEC `SUC i` th) else NO_TAC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `i + SUC k + 1 = n` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_els_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_ELS_EXEC "s13" THEN S2N_ELS_FINAL_TAC;;

(* The loop lemma, by induction on k                                         *)

let S2N_ELS_LOOP = prove
 (S2N_ELS_LOOP_STMT,
  let ok_tac final =
    ASM_CASES_TAC `s2n_els_sent_gcc13_O2 ((iana:num->int16) i)
                    ((resp:num->byte) i) ((minv:num->int16) i)
                    ((b:num->bool) i) av rcv` THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC S2N_ELS_EXEC "s7" THEN ARM_STEPS_TAC S2N_ELS_EXEC [8] THEN
    S2N_ELS_CT_NOW_TAC THEN ARM_STEPS_TAC S2N_ELS_EXEC (9--12) THEN
    S2N_ELS_LE_TAC THEN S2N_ELS_NEXT_TAC THEN final
  and err_tac =
    ARM_BIGSTEP_TAC S2N_ELS_EXEC "s7" THEN S2N_ELS_RUN_TAC THEN
    S2N_ELS_ERRN_TAC THEN S2N_ELS_FINAL_TAC THEN REPEAT CONJ_TAC THEN
    CONV_TAC WORD_RULE in
  let iter_tac le_fact hyp final =
    S2N_ELS_ITER_SETUP_TAC THEN
    SUBGOAL_THEN le_fact ASSUME_TAC THENL
     [UNDISCH_TAC hyp THEN ARITH_TAC; ALL_TAC] THEN
    S2N_ELS_BODY_TAC THEN
    ASM_CASES_TAC
     `s2n_els_call_error_gcc13_O2 ((iana:num->int16) i) ((resp:num->byte) i)
       ((minv:num->int16) i) ((b:num->bool) i) ((d:num->byte list) i)
       ((err:num->num) i) av rcv
       (val(bsize:int32)) (val(wc:int32) + 2 + LENGTH(pre:byte list)) =
      NONE` THEN
    ASM_REWRITE_TAC[] THENL [ok_tac final; err_tac] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  INDUCT_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THENL
   [iter_tac `n <= i + 1` `i + 0 + 1 = n` S2N_ELS_EXIT_CALL_TAC;
    iter_tac `~(n <= i + 1)` `i + SUC k + 1 = n` S2N_ELS_IH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For the main proof: the write cursor after the reservation, the bound of  *)
(* the bytes cc of the connection, the separation of the fields of the       *)
(* stuffer from the parts of the connection, and the facts of the connection *)
(* at s0.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_ELS_WORD2 = prove
 (`!w:int32. word(val w + 2) = word_add w (word 2)`,
  REWRITE_TAC[WORD_ADD; WORD_VAL]);;

let S2N_ELS_IO_BOUND = prove
 (`!ins cc (w:int32) (h:int32) (f:byte).
     s2n_extension_send_io_gcc13_O2 ins cc w h f < 2 EXP (8 * 4280)
     ==> cc < 2 EXP (8 * 4280)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_extension_send_io_gcc13_O2] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `2 EXP (8 * 4280) = 2 EXP (8 * (1900 + 9)) * 2 EXP (8 * 2371)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[MESON[RDIV_LT_EQ]
            `!x a b. ~(a = 0) ==> (x < a * b <=> x DIV a < b)`;
           EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_PUT_PARTS]);;

let S2N_ELS_STUFFER_SEP_TAC =
  SUBGOAL_THEN
   `nonoverlapping (word_add out (word 28),9) (conn:int64,80) /\
    nonoverlapping (word_add out (word 28),9) (word_add conn (word 80),3) /\
    nonoverlapping (word_add out (word 28),9)
                   (word_add conn (word 83),1817) /\
    nonoverlapping (word_add out (word 28),9)
                   (word_add conn (word 1909),2371) /\
    nonoverlapping (out:int64,40) (word_add conn (word 80),3)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> is_cond(concl th) &&
      lhand(rator(concl th)) = `ins:bool`)) THEN
    COND_CASES_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC];;

let S2N_ELS_MAIN_FACTS_TAC =
  FIRST_ASSUM(fun cth ->
    if is_eq(concl cth) &&
       lhand(concl cth) = `read (memory :> bytes(conn,4280)) s0` then
     let part (k,m) =
       CONV_RULE(RAND_CONV S2N_ELS_BYTES_CONV)
        (MATCH_MP S2N_ELS_READ_PART
          (CONJ cth (EQT_ELIM(NUM_REDUCE_CONV
            (mk_binop `(<=):num->num->bool`
              (mk_binop `(+):num->num->num` (mk_small_numeral k)
                 (mk_small_numeral m)) `4280`))))) in
     let avp = part(163,1) and rcvp = part(83,3) in
     let avr = REWRITE_RULE[GSYM S2N_ELS_READ_WORD8]
                (AP_TERM `word:num->byte` avp) in
     let bth = MATCH_MP S2N_ELS_IO_BOUND
                (REWRITE_RULE[REWRITE_RULE[READ_COMPONENT_COMPOSE] cth]
                  (ISPECL [`conn:int64`; `4280`; `read memory s0`]
                    READ_BYTES_BOUND)) in
     FIRST_ASSUM(fun ath ->
       if is_eq(concl ath) && lhand(concl ath) = lhand(concl avr)
       then ASSUME_TAC(TRANS (SYM avr) ath) else NO_TAC) THEN
     FIRST_ASSUM(fun rth ->
       if is_eq(concl rth) && lhand(concl rth) = lhand(concl rcvp)
       then ASSUME_TAC(TRANS (SYM rcvp) rth) else NO_TAC) THEN
     ASSUME_TAC bth
    else NO_TAC) THEN
  S2N_ELS_PARTS_TAC "s0";;

(* ------------------------------------------------------------------------- *)
(* The constant data of the list as a predicate of the state, and its        *)
(* preservation by the frame of the loop.                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_els_data_gcc13_O2 = new_definition
 `s2n_els_data_gcc13_O2 (pc:num) (L:int64) (arr:int64) (n:num)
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
             read (memory :> bytes8(word_add (tys j)
                    (word s2n_extension_type__is_response))) s = resp j /\
             read (memory :> bytes16(word_add (tys j)
                    (word s2n_extension_type__minimum_version))) s = minv j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__send))) s = sendf j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__should_send))) s = shouldf j)`;;

(* A read over the writes of a frame, with the nonoverlapping facts of the   *)
(* assumptions                                                               *)

let S2N_ELS_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_ELS_DATA_PRESERVED = prove
 (`!pc L arr n tys iana resp minv sendf shouldf stackpointer bdata bsize wc
    out conn tlsb.
     val wc <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (L,16))
         [word_sub stackpointer (word 416),416; bdata,val bsize; out,40;
          conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         [word_sub stackpointer (word 416),416; bdata,val bsize; out,40;
          conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 416),416; bdata,val bsize; out,40;
          conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 416),416; bdata,val bsize;
                out,40; conn,s2n_connection_size; tlsb,libs2n_tls_size])
     ==> !s s'.
           s2n_els_data_gcc13_O2 pc L arr n tys iana resp minv sendf shouldf
            s /\
           s2n_els_frame_gcc13_O2 stackpointer bdata bsize wc out conn tlsb
            s s'
           ==> s2n_els_data_gcc13_O2 pc L arr n tys iana resp minv sendf
                shouldf s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[s2n_els_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_els_data_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_ELS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    S2N_ELS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN S2N_ELS_READ_FRAME_TAC THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `t = (tys:num->int64) j` THEN
    S2N_ELS_READ_FRAME_TAC THEN EXPAND_TAC "t" THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The main proof: the callee-saved registers, the start (the frame, the     *)
(* call of s2n_extension_type_list_get), the hypotheses, the calls of        *)
(* s2n_stuffer_reserve_uint16 for a NULL out and for out, CT at the current  *)
(* state, the nonoverlapping facts of a type, and the facts of the stuffer   *)
(* for the type 0 at the entry of the loop.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ELS_PRESERVE_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22`;;

let S2N_ELS_START_TAC =
  S2N_ELS_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN ARM_STEPS_TAC S2N_ELS_EXEC (1--9) THEN
  S2N_ELS_SIM S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`list_type:int32`;
    `word_add (word_sub stackpointer (word 80)) (word 56):int64`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 10;;

let S2N_ELS_MAIN_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`list_type:int32`; `conn:int64`; `out:int64`;
    `ins:bool`; `n:num`; `arr:int64`; `tys:num->int64`; `iana:num->int16`;
    `resp:num->byte`; `minv:num->int16`; `sendf:num->int64`;
    `shouldf:num->int64`; `b:num->bool`; `d:num->byte list`;
    `err:num->num`; `cc:num`; `av:byte`; `rcv:num`; `snt:num`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spnz,rest = CONJ_PAIR rest in
    let nlt,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spnz THEN ASSUME_TAC nlt THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ELS_SLOT_NONZERO o
    check (fun th -> concl th = `416 <= val(stackpointer:int64)`));;

let S2N_ELS_L =
  `word(pc + data_extension_lists +
        s2n_extension_type_list_size * val(list_type:int32)):int64`;;

let S2N_ELS_R16_NULL_TAC =
  S2N_ELS_SIM S2N_STUFFER_RESERVE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word 0:int64`;
    `word_add (word_sub stackpointer (word 80)) (word 64):int64`;
    `read (memory :> bytes64 (word 0)) s`;
    `read (memory :> bytes32 (word_add (word 0) (word 8))) s`;
    `read (memory :> bytes32 (word_add (word 0) (word 28))) s`;
    `read (memory :> bytes32 (word_add (word 0) (word 32))) s`;
    `read (memory :> bytes8 (word_add (word 0) (word 36))) s`;
    `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   17;;

let S2N_ELS_R16_TAC =
  S2N_ELS_SIM S2N_STUFFER_RESERVE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`out:int64`;
    `word_add (word_sub stackpointer (word 80)) (word 64):int64`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   17;;

let S2N_ELS_DATA_TM =
  `s2n_els_data_gcc13_O2 pc
    (word(pc + data_extension_lists +
          s2n_extension_type_list_size * val(list_type:int32)))
    arr n tys iana resp minv sendf shouldf`;;

let S2N_ELS_DATA_NOW_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let cs = mk_comb(S2N_ELS_DATA_TM,s) in
    SUBGOAL_THEN cs ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_els_frame_gcc13_O2")) (concl th))) THEN
      EXISTS_TAC `s0:armstate` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[s2n_els_frame_gcc13_O2;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_ELS_ABBREV_VALS_TAC THEN S2N_MONOTONE_MAYCHANGE_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_els_data_gcc13_O2] o
      check (fun th -> concl th = cs)));;

let S2N_ELS_TYS_TAC =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
                      fst(dest_const t) = "nonoverlapping")) (concl th) &&
    can (find_term ((=) `tys:num->int64`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];;

let S2N_ELS_ENTRY_TAC ins =
  let inst = if ins then `T` else `F` in
  let tm_wc = `read (memory :> bytes32(word_add out (word 28))) s =
     word(val(wc:int32) + 2 +
          LENGTH(tls_list tls_extension
                  (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv 0)))`
  and tm_hwm = `read (memory :> bytes32(word_add out (word 32))) s =
     word(MAX (val(hwm:int32)) (val(wc:int32) + 2 +
          LENGTH(tls_list tls_extension
                  (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv 0))))`
  and tm_fl = `read (memory :> bytes8(word_add out (word 36))) s =
     (if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv 0 = []
      then fl:byte else word_and fl (word 251))`
  and tm_bytes = `read (memory :> bytelist
       (word_add bdata (word(val(wc:int32) + 2)),
        LENGTH(tls_list tls_extension
                (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv 0)))) s =
     tls_list tls_extension (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
       0)`
  and tm_snt = `read (memory :> bytes(word_add conn (word 80),3)) s =
     s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt 0`
  and tm_conn = vsubst [inst,`ins:bool`]
    `read (memory :> bytes(conn,4280)) s =
     s2n_els_conn_gcc13_O2 ins cc wc hwm fl
      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv 0)
      (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt 0) 2`
  and clauses = [s2n_els_exts_gcc13_O2; TLS_LIST_CLAUSES; LENGTH;
                 ADD_CLAUSES] in
  let replace_read tm tac =
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = lhand tm then
        SUBGOAL_THEN tm ASSUME_TAC THENL [SUBST1_TAC th THEN tac; ALL_TAC]
      else NO_TAC) in
  W(fun (asl,w) ->
    let s = rand w in
    let inst t = subst [s,`s:armstate`] t in
    replace_read (inst tm_wc)
     (REWRITE_TAC clauses THEN REWRITE_TAC[WORD_ADD; WORD_VAL])
    THEN
    replace_read (inst tm_hwm) (REWRITE_TAC clauses) THEN
    replace_read (inst tm_fl) (REWRITE_TAC clauses) THEN
    SUBGOAL_THEN (inst tm_bytes) ASSUME_TAC THENL
     [REWRITE_TAC(READ_COMPONENT_COMPOSE :: bytelist_clauses :: clauses);
      ALL_TAC] THEN
    SUBGOAL_THEN (inst tm_conn) ASSUME_TAC THENL
     [REWRITE_TAC(s2n_els_conn_gcc13_O2 :: s2n_els_snt_gcc13_O2 ::
                  S2N_ELS_WORD2 :: clauses) THEN
      RULE_ASSUM_TAC(REWRITE_RULE(S2N_ELS_WORD2 :: clauses)) THEN
      S2N_ELS_JOIN_TAC ins;
      ALL_TAC] THEN
    (* The fact replaces the one from s0 (which stays when out is not in    *)
    (* the connection)                                                      *)
    TRY(FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = lhand(inst tm_conn) &&
         not(concl th = inst tm_conn) then ALL_TAC else NO_TAC)) THEN
    replace_read (inst tm_snt) (REWRITE_TAC[s2n_els_snt_gcc13_O2]));;

(* ------------------------------------------------------------------------- *)
(* The proof: the error of s2n_extension_type_list_get for a list type that  *)
(* is not below 10, the errors of s2n_stuffer_reserve_uint16 for a NULL out  *)
(* and for a full stuffer; otherwise the data of the connection and the      *)
(* constant data at s0, the two calls, the count, and the lemma S2N_ELS_EXIT *)
(* for a list with no types or S2N_ELS_LOOP from the type 0.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let finish_tac =
    S2N_ELS_RUN_TAC THEN S2N_ELS_FINAL_TAC THEN REPEAT CONJ_TAC THEN
    CONV_TAC WORD_RULE in
  (* The count is 0: s2n_stuffer_write_vector_size at once *)
  let exit_tac ins =
    S2N_PC_TAC[] THEN S2N_ELS_ENTRY_TAC ins THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `n = 0`)) THEN
    REWRITE_TAC[s2n_els_error_gcc13_O2] THEN
    MP_TAC(SPECL [`conn:int64`; `out:int64`;
      `s2n_els_exts_gcc13_O2 iana resp minv b d av rcv 0`;
      `s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt 0`;
      `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
      `fl:byte`; `pc:num`; `stackpointer:int64`; `tga:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `returnaddress:int64`;
      `x19_init:int64`; `x20_init:int64`; `x21_init:int64`;
      `x22_init:int64`; `x29_init:int64`] S2N_ELS_EXIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      TRY NONOVERLAPPING_TAC THEN
      REWRITE_TAC[s2n_els_exts_gcc13_O2; TLS_LIST_CLAUSES; LENGTH;
                  ADD_CLAUSES] THEN
      UNDISCH_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ARM_BIGSTEP_TAC S2N_ELS_EXEC "s22" THEN S2N_ELS_FINAL_TAC
  (* The count is not 0: the loop from the type 0 *)
  and loop_tac ins =
    S2N_PC_TAC[] THEN ARM_STEPS_TAC S2N_ELS_EXEC (22--23) THEN
    S2N_ELS_DATA_NOW_TAC THEN S2N_ELS_ENTRY_TAC ins THEN
    MP_TAC(SPECL [`n:num`; `conn:int64`; `out:int64`;
      (if ins then `T` else `F`); S2N_ELS_L;
      `arr:int64`; `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
      `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
      `b:num->bool`; `d:num->byte list`; `err:num->num`; `cc:num`;
      `av:byte`; `rcv:num`; `snt:num`; `bdata:int64`; `bsize:int32`;
      `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; S2N_ELS_DATA_TM;
      `pc:num`; `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`; `xl:num`;
      `xv:num`; `returnaddress:int64`;
      `x19_init:int64`; `x20_init:int64`; `x21_init:int64`;
      `x22_init:int64`; `x29_init:int64`] S2N_ELS_LOOP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      FIRST [NONOVERLAPPING_TAC;
             REWRITE_TAC[s2n_els_data_gcc13_O2] THEN NO_TAC;
             S2N_ELS_TYS_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`n - 1`; `0`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[s2n_els_error_gcc13_O2; s2n_els_exts_gcc13_O2;
                  TLS_LIST_CLAUSES; LENGTH; ADD_CLAUSES] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC;
        UNDISCH_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN
        ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[s2n_els_frame_gcc13_O2;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ARM_BIGSTEP_TAC S2N_ELS_EXEC "s24" THEN S2N_ELS_FINAL_TAC in
  (* The 2 bytes of the length reserved: the count of the list *)
  let main_case_tac ins =
    S2N_ELS_INS_TAC ins THEN
    S2N_ELS_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
    S2N_PCREL_MEMORY_TAC THEN S2N_ELS_MAIN_FACTS_TAC THEN
    SUBGOAL_THEN (mk_comb(S2N_ELS_DATA_TM,`s0:armstate`)) ASSUME_TAC THENL
     [REWRITE_TAC[s2n_els_data_gcc13_O2] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `val(list_type:int32) < 10`)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ADD_CLAUSES] THEN
      SUBGOAL_THEN
       `word_add (word(pc + 1048888 + 16 * val(list_type:int32))) (word 8)
        :int64 = word(pc + 1048888 + 16 * val list_type + 8)`
      SUBST1_TAC THENL [REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`; S2N_ELS_L; `arr:int64`; `n:num`;
      `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
      `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
      `stackpointer:int64`; `bdata:int64`; `bsize:int32`; `wc:int32`;
      `out:int64`; `conn:int64`; `tlsb:int64`] S2N_ELS_DATA_PRESERVED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      FIRST [NONOVERLAPPING_TAC; S2N_ELS_TYS_TAC];
      DISCH_TAC] THEN
    ARM_STEPS_TAC S2N_ELS_EXEC (1--9) THEN
    S2N_ELS_SIM S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`list_type:int32`;
      `word_add (word_sub stackpointer (word 80)) (word 56):int64`;
      `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] 10 THEN
    ARM_STEPS_TAC S2N_ELS_EXEC (11--16) THEN S2N_ELS_R16_TAC THEN
    ARM_STEPS_TAC S2N_ELS_EXEC (18--19) THEN S2N_ELS_DATA_NOW_TAC THEN
    ARM_STEPS_TAC S2N_ELS_EXEC (20--21) THEN
    FIRST_ASSUM(fun th -> if concl th = `n < 256` then
      S2N_PC_TAC[MATCH_MP S2N_ELS_CBZ th] else NO_TAC) THEN
    ASM_CASES_TAC `n = 0` THENL [exit_tac ins; loop_tac ins] in
  let main_tac =
    SUBGOAL_THEN `~(bdata:int64 = word 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_imp(concl th) && lhand(concl th) = `bdata:int64 = word 0`)) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_ELS_STUFFER_SEP_TAC THEN
    ASM_CASES_TAC `ins:bool` THENL
     [main_case_tac true; main_case_tac false] in
  S2N_ELS_MAIN_SETUP_TAC THEN
  ASM_CASES_TAC `S2N_EXTENSION_LIST_IDS_COUNT <= val(list_type:int32)` THEN
  ASM_REWRITE_TAC[] THENL [S2N_ELS_START_TAC THEN finish_tac; ALL_TAC] THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_ELS_START_TAC THEN ARM_STEPS_TAC S2N_ELS_EXEC (11--16) THEN
    S2N_ELS_R16_NULL_TAC THEN finish_tac;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
      lhand(concl th) = `~(out:int64 = word 0)` then MP_TAC th
    else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `val(wc:int32) <= val(hwm:int32)` THEN
    UNDISCH_TAC `val(hwm:int32) <= val(bsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_els_room_gcc13_O2")) (concl th))) THEN
      UNDISCH_TAC `val(bsize:int32) < val(wc:int32) + 2` THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_ELS_START_TAC THEN ARM_STEPS_TAC S2N_ELS_EXEC (11--16) THEN
    S2N_ELS_R16_TAC THEN finish_tac;
    main_tac]);;
