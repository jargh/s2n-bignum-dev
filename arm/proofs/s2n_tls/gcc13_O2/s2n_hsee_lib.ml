(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Helpers of the lifts of the handlers of EncryptedExtensions, Certificate  *)
(* and CertificateVerify to the repaired contract s2n_hs_send_contract_rep   *)
(* (s2n_contracts_discharged_hsee.ml).                                       *)
(*                                                                           *)
(* Generic lemmas: the events of the message types, the decoding of a        *)
(* handshake message, the empty allocator model (for the handlers that do    *)
(* not allocate), slices of the bytes of a structure read as fields, the     *)
(* nonoverlapping and containment facts between fields of the connection and *)
(* between the regions of the frames, the arithmetic of the cursors of a     *)
(* stuffer. Tactics: the introduction of the contract (the ghost state in    *)
(* pieces, the environment unfolded), the ghost values of the fields of      *)
(* handshake.io, the facts of the precondition, the nonoverlapping goals of  *)
(* the antecedents.                                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_msg.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_nocookie.ml";;

(* ------------------------------------------------------------------------- *)
(* The message types as bytes are pairwise different; the events that the    *)
(* handlers send.                                                            *)
(* ------------------------------------------------------------------------- *)

let hsee_msg_neq =
  let ns = [1; 2; 8; 11; 13; 15; 20] in
  let eq a b = mk_eq(mk_comb(`word:num->byte`,mk_small_numeral a),
                     mk_comb(`word:num->byte`,mk_small_numeral b)) in
  itlist (fun a acc -> itlist (fun b acc2 ->
    if a = b then acc2 else
    (EQF_INTRO(EQF_ELIM(WORD_REDUCE_CONV(eq a b)))) :: acc2) ns acc) ns [];;

let hsee_send_ev_tac =
  REWRITE_TAC[s2n_hsl_send_ev; tls_msg_server_hello;
              tls_msg_encrypted_extensions; tls_msg_certificate_request;
              tls_msg_certificate; tls_msg_certificate_verify;
              tls_msg_finished] THEN
  REWRITE_TAC hsee_msg_neq;;

let S2N_HSEE_SEND_EV_EE = prove
 (`s2n_hsl_send_ev tls_msg_encrypted_extensions F =
   HandshakeEvent (SendEncryptedExtensions F)`, hsee_send_ev_tac);;

let S2N_HSEE_SEND_EV_CERT = prove
 (`s2n_hsl_send_ev tls_msg_certificate F = HandshakeEvent SendCertificate`,
  hsee_send_ev_tac);;

let S2N_HSEE_SEND_EV_CV = prove
 (`s2n_hsl_send_ev tls_msg_certificate_verify F =
   HandshakeEvent SendCertificateVerify`, hsee_send_ev_tac);;

(* a well-formed handshake message decodes to its type and body *)

let S2N_HSEE_HS_DEC = prove
 (`!t body. tls_handshake_wf (t,body)
            ==> tls_decode tls_get_handshake (tls_handshake (t,body)) =
                SOME (t,body)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`tls_handshake (t:byte,body:byte list)`;
                `(t:byte,body:byte list)`] HS_DEC) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The allocator model with no blocks (for the handlers that call no         *)
(* allocator function, the callees' models are instances of it).             *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_EMPTY_MODEL = prove
 (`!align. allocator_model ([]:(int64#num)list) align
             (\(h:H) (s:armstate). T) (\(h:H). ([]:(int64#num)list))
             (\(h:H) (n:num). (word 0:int64,h)) (\(h:H) (p:int64). h)`,
  GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ALL; PAIRWISE; FILTER; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_neg(concl th) then
      MP_TAC th THEN ASM_REWRITE_TAC[] else NO_TAC)));;

(* ------------------------------------------------------------------------- *)
(* Fields of a structure read from the bytes of the structure.               *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_READ_BYTES64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> read (memory :> bytes64(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 = 8 * 8`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 8 = MIN 8 8` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_HSEE_READ_BYTES32 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 4 <= n
     ==> read (memory :> bytes32(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 = 8 * 4`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 4 = MIN 4 4` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_HSEE_READ_BYTES16 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 2 <= n
     ==> read (memory :> bytes16(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES16_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_16; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_16; ARITH_RULE `16 = 8 * 2`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 2 = MIN 2 2` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_HSEE_READ_BYTES8 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 1 <= n
     ==> read (memory :> bytes8(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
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

let S2N_HSEE_READ_BYTES = prove
 (`!(a:int64) n d k m s.
     read (memory :> bytes(a,n)) s = d /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         (d DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

(* the blob of handshake.io has at least 17413 bytes until the handshake is *)
(* complete (s2n_int_hio): the room of the messages that the handlers write  *)

let S2N_HSEE_HIO_CAP = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s:armstate).
     s2n_int_hio conn live h ms s /\ ~(tls_nfin ms = 2)
     ==> 17413 <= val(read (memory :> bytes32 (word_add conn
           (word s2n_connection__handshake__io__blob__size))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection with the bitmap of the requests sent and the  *)
(* fields of handshake.io put back are the bytes of the connection.          *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_PUT_ID = prove
 (`!x k l. s2n_extension_send_put_gcc13_O2 x k l
             (s2n_extension_send_bytes_gcc13_O2 x k l) = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_put_gcc13_O2;
              s2n_extension_send_bytes_gcc13_O2] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; MOD_MOD_REFL] THEN
  ABBREV_TAC `A = 2 EXP (8 * k)` THEN ABBREV_TAC `B = 2 EXP (8 * l)` THEN
  SUBGOAL_THEN `~(A = 0) /\ ~(B = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN
  ABBREV_TAC `q = x DIV A` THEN
  MP_TAC(SPECL [`x:num`; `A:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`q:num`; `B:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = q DIV B` THEN ABBREV_TAC `e = q MOD B` THEN
  ABBREV_TAC `r = x MOD A` THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if lhand(concl th) = `x:num` then
     GEN_REWRITE_TAC (RAND_CONV) [th] else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if lhand(concl th) = `q:num` then
     MP_TAC th else NO_TAC) THEN
  CONV_TAC NUM_RING);;

let S2N_HSEE_IO9_BYTES = prove
 (`!cc k.
     val(word(cc DIV 2 EXP (8 * k)):int32) +
     2 EXP 32 * val(word(cc DIV 2 EXP (8 * (k + 4))):int32) +
     2 EXP 64 * val(word(cc DIV 2 EXP (8 * (k + 8))):byte) =
     s2n_extension_send_bytes_gcc13_O2 cc k 9`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; VAL_WORD; DIMINDEX_8;
              DIMINDEX_32] THEN
  ABBREV_TAC `X = cc DIV 2 EXP (8 * k)` THEN
  SUBGOAL_THEN
   `cc DIV 2 EXP (8 * (k + 4)) = X DIV 2 EXP 32 /\
    cc DIV 2 EXP (8 * (k + 8)) = (X DIV 2 EXP 32) DIV 2 EXP 32`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Y = X DIV 2 EXP 32` THEN
  SUBGOAL_THEN `2 EXP (8 * 9) = 2 EXP 32 * 2 EXP 40` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[MOD_MULT_MOD] THEN
  SUBGOAL_THEN `2 EXP 40 = 2 EXP 32 * 2 EXP 8` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[MOD_MULT_MOD] THEN
  REWRITE_TAC[ARITH_RULE `8 * 1 = 8`] THEN
  ARITH_TAC);;

let S2N_HSEE_IO_ID = prove
 (`!cc. s2n_extension_send_io_gcc13_O2 T cc
          (word(cc DIV 2 EXP (8 * 1900)):int32)
          (word(cc DIV 2 EXP (8 * 1904)):int32)
          (word(cc DIV 2 EXP (8 * 1908)):byte) = cc`,
  GEN_TAC THEN
  MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
          (SPECL [`cc:num`; `1900`] S2N_HSEE_IO9_BYTES)) THEN
  REWRITE_TAC[s2n_extension_send_io_gcc13_O2] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[S2N_HSEE_PUT_ID]);;

(* ------------------------------------------------------------------------- *)
(* Words and values.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_WORD_NZ = prove
 (`!n:num. 0 < n /\ n < 2 EXP 64 ==> ~(word n:int64 = word 0)`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ASM_ARITH_TAC]);;

let S2N_HSEE_WORD_OFF = prove
 (`!p a b. word_add (word(p + a):int64) (word b) = word(p + (a + b))`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_RULE);;

let S2N_HSEE_VAL_OFF = prove
 (`!(c:int64) a. a < 2 EXP 64 /\ val c + a < 2 EXP 64
                 ==> val(word_add c (word a)) = val c + a`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `a MOD 2 EXP 64 = a` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_HSEE_VAL_ADD32 = prove
 (`!(w:int32) l. val w + l < 2 EXP 32
                 ==> val(word_add w (word l):int32) = val w + l`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `l MOD 2 EXP 32 = l` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_HSEE_VAL_WORD32 = prove
 (`!x. x < 2 EXP 32 ==> val(word x:int32) = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Regions: a byte is outside a region or inside it; the regions of the      *)
(* frames and the fields of the connection.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_NOV_OR_CONT = prove
 (`!a:int64 b n. nonoverlapping (a,1) (b,n) \/ contained (a,1) (b,n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_QFREE; CONTAINED_QFREE; DIMINDEX_64] THEN
  MP_TAC(ISPEC `word_sub (a:int64) b` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC);;

let S2N_HSEE_CONTAINED_BYTE_EQ = prove
 (`!a:int64 b n s s'.
     contained (a,1) (b,n) /\
     read (memory :> bytes(b,n)) s' = read (memory :> bytes(b,n)) s
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `0`) ASSUME_TAC) THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `a = word_add b (word j):int64` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> try is_eq(concl th) &&
        has_const_named "word_add" (lhand(concl th)) with _ -> false)) THEN
    REWRITE_TAC[WORD_ADD_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`b:int64`; `n:num`; `read (memory :> bytes(b,n)) s`;
                `j:num`; `s:armstate`] S2N_HSEE_READ_BYTES8) THEN
  MP_TAC(SPECL [`b:int64`; `n:num`; `read (memory :> bytes(b,n)) s`;
                `j:num`; `s':armstate`] S2N_HSEE_READ_BYTES8) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSEE_ALL_NOV_CONT = prove
 (`!(x:int64#num) (y:int64#num) l.
     contained x y /\ ALL (nonoverlapping y) l ==> ALL (nonoverlapping x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `y:int64#num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HSEE_ALL_NOV_EMPTY = prove
 (`!(a:int64) (l:(int64#num)list). ALL (nonoverlapping (a,0)) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  CONJ_TAC THENL
   [SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN
    REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_HSEE_EX_CONT_LIVE = prove
 (`!(x:int64#num) (y:int64#num) l.
     MEM y l /\ contained x y ==> EX (contained x) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN STRIP_TAC THEN
  EXISTS_TAC `y:int64#num` THEN ASM_REWRITE_TAC[]);;

(* a window of a frame inside a bigger window: the frames are subsumed *)

let S2N_HSEE_STACK_SUBSUME = prove
 (`!(a1:int64) k1 (a2:int64) k2 (L:((armstate,num)component)list).
     contained (a1,k1) (a2,k2)
     ==> MAYCHANGE (CONS (memory :> bytes(a1,k1)) L) subsumed
         MAYCHANGE (CONS (memory :> bytes(a2,k2)) L)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MAYCHANGE] THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN ASM_REWRITE_TAC[];
    MATCH_ACCEPT_TAC SUBSUMED_REFL]);;

(* two fields of the connection (inside its 4280 bytes) are apart *)

let S2N_HSEE_NOV_OFFSETS = prove
 (`!(c:int64) a m b n.
     0 < m /\ 0 < n /\ a + m <= b /\ b + n <= 4280 /\
     val c + 4280 <= 2 EXP 64
     ==> nonoverlapping (word_add c (word a),m) (word_add c (word b),n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add (c:int64) (word a)`; `m:num`;
                 `word_add (c:int64) (word b)`; `n:num`]
           ALLOC_IB_NONOVERLAPPING_SIMPLE) THEN
  SUBGOAL_THEN `val(word_add (c:int64) (word a)) = val c + a`
   SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_HSEE_VAL_OFF THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (c:int64) (word b)) = val c + b`
   SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_HSEE_VAL_OFF THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  ASM_ARITH_TAC);;

(* the first m bytes of a block and the following k bytes are apart *)

let S2N_HSEE_NOV_HEAD = prove
 (`!(c:int64) m k N.
     0 < m /\ 0 < k /\ m + k <= N /\ val c + N <= 2 EXP 64
     ==> nonoverlapping (c,m) (word_add c (word m),k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:int64`; `m:num`; `word_add (c:int64) (word m)`; `k:num`]
           ALLOC_IB_NONOVERLAPPING_SIMPLE) THEN
  SUBGOAL_THEN `val(word_add (c:int64) (word m)) = val c + m`
   SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_HSEE_VAL_OFF THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  ARITH_TAC);;

(* the bytes of a list written at a cursor are those of the lists joined *)

let S2N_HSEE_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_HSEE_BYTELIST_KEPT = prove
 (`!(a:int64) k (s:armstate) (s':armstate).
     read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s
     ==> read (memory :> bytelist(a,k)) s' =
         read (memory :> bytelist(a,k)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* the facts (given as terms) among the assumptions, as antecedents *)

let HSEE_USE tms =
  MAP_EVERY (fun tm -> hsl_with_asm (hsl_asm_is tm) MP_TAC) tms;;

(* a tactic that applies only to goals of a given shape *)

let hsee_when pred (tac:tactic) : tactic =
  fun (asl,w) -> if pred w then tac (asl,w) else failwith "hsee_when";;

let hsee_fst_const w =
  try fst(dest_const(fst(strip_comb w))) with _ -> "";;

(* nonoverlapping goals: an assumption (or its symmetric), an empty region, *)
(* two fields of the connection, or regions contained in regions that have   *)
(* the fact                                                                  *)

let hsee_is_contained_of tm th =
  try let c = concl th in
      fst(dest_const(rator(rator c))) = "contained" && rand(rator c) = tm
  with _ -> false;;

let rec HSEE_NOV_TAC depth : tactic =
  let basic = FIRST [FIRST_ASSUM ACCEPT_TAC;
                     (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
                      FIRST_ASSUM ACCEPT_TAC);
                     (MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN
                      REWRITE_TAC[] THEN NO_TAC);
                     (MATCH_MP_TAC S2N_HSEE_NOV_OFFSETS THEN
                      REPEAT CONJ_TAC THEN
                      FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC] THEN NO_TAC);
                     (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
                      MATCH_MP_TAC S2N_HSEE_NOV_OFFSETS THEN
                      REPEAT CONJ_TAC THEN
                      FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC] THEN
                      NO_TAC)] in
  if depth = 0 then basic else
  FIRST [basic;
    (fun (asl,w) ->
      let x = rand(rator w) in
      tryfind (fun (_,th) ->
        if hsee_is_contained_of x th then
          (MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
           EXISTS_TAC (rand(concl th)) THEN
           CONJ_TAC THENL [ACCEPT_TAC th; HSEE_NOV_TAC (depth - 1)]) (asl,w)
        else failwith "no") asl);
    (fun (asl,w) ->
      let y = rand w in
      tryfind (fun (_,th) ->
        if hsee_is_contained_of y th then
          (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
           MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
           EXISTS_TAC (rand(concl th)) THEN
           CONJ_TAC THENL [ACCEPT_TAC th; HSEE_NOV_TAC (depth - 1)]) (asl,w)
        else failwith "no") asl)];;

(* the equation of two facts with a common left side *)

let HSEE_EQ_FROM tm1 tm2 =
  hsl_with_asm (hsl_asm_is tm1) (fun h1 ->
  hsl_with_asm (hsl_asm_is tm2) (fun h2 -> ACCEPT_TAC(TRANS (SYM h1) h2)));;

(* the introduction: the ghost state in pieces, the environment unfolded *)

let hsee_intro_tac =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hs_send_contract_rep] THEN
  MAP_EVERY X_GEN_TAC [`sp:int64`; `ra:int64`; `h:H`; `g:tls_ghost`;
                       `kepto:num list`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `g:tls_ghost` TLS_GHOST_EX) THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list`
   (X_CHOOSE_THEN `tr:tls_ev list`
   (X_CHOOSE_THEN `fl:tls_ev list`
   (X_CHOOSE_THEN `ri:tls_rec list`
   (X_CHOOSE_THEN `ro:tls_rec list`
   (X_CHOOSE_THEN `R:byte list`
   (X_CHOOSE_THEN `rest:byte list`
   (X_CHOOSE_THEN `S:byte list`
   (X_CHOOSE_THEN `inp:byte list` SUBST_ALL_TAC))))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri;
                              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
                              tls_g_inp]) THEN
  REWRITE_TAC[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R;
              tls_g_rest; tls_g_S; tls_g_inp] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `fl:tls_ev list = []`)) THEN
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_env_hyp" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC);;

(* the fields of the output stuffer, which the handlers do not write: the    *)
(* list s2n_hsl_keepo of the state after is that of the state before, as the *)
(* eight fields are kept (facts about each of them at the two states)        *)

let hsee_keepo_tac =
  hsl_with_asm (hsl_asm_is `s2n_hsl_keepo conn s = kepto`) (fun k0 ->
    REWRITE_TAC[s2n_hsl_keepo] THEN
    ASM_REWRITE_TAC[REWRITE_RULE[s2n_hsl_keepo] k0]);;

(* the ghost values of the connection, of the data of the library and of the *)
(* fields of handshake.io                                                    *)

let hsee_ghost_tac =
  GHOST_INTRO_TAC `cc:num`
   `read (memory :> bytes(conn,s2n_connection_size))` THEN
  GHOST_INTRO_TAC `dv:num`
   `read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))` THEN
  GHOST_INTRO_TAC `bdata:int64`
   `read (memory :> bytes64 (word_add conn
      (word s2n_connection__handshake__io__blob__data)))` THEN
  GHOST_INTRO_TAC `bsize:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__blob__size)))` THEN
  GHOST_INTRO_TAC `rc:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__read_cursor)))` THEN
  GHOST_INTRO_TAC `wc:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__write_cursor)))` THEN
  GHOST_INTRO_TAC `hwm:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__high_water_mark)))` THEN
  GHOST_INTRO_TAC `fl:byte`
   `read (memory :> bytes8 (word_add conn
      (word s2n_connection__handshake__io__growable)))`;;

let hsee_conn_v = mk_var("conn",`:int64`)
and hsee_bdata_v = mk_var("bdata",`:int64`);;

(* the facts of the precondition: the invariant in pieces, the environment, *)
(* the live blocks of the connection and of the blob of handshake.io and    *)
(* their disjointness from the regions                                      *)

let HSEE_PRE_FACTS_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_inv_send_in" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[S2N_HSL_INV_SPLIT] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hsl_rest" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in;
                                   s2n_srv_heap] th) else NO_TAC) THEN
  hsl_with_asm (hsl_is_app "s2n_srv_io_msg") (fun th ->
    let th' = REWRITE_RULE[s2n_srv_io_msg; LENGTH] th in
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes32 (word_add conn (word 1900))) s = wc`)
     (fun ghw -> STRIP_ASSUME_TAC (REWRITE_RULE[ghw] th'))) THEN
  hsl_with_asm (hsl_is_app "s2n_hsl_hio_ok") (fun th ->
    let th' = REWRITE_RULE[s2n_hsl_hio_ok; LET_DEF; LET_END_DEF] th in
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
     (fun g1 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
     (fun g2 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes8 (word_add conn (word 1908))) s = fl`)
     (fun g3 -> STRIP_ASSUME_TAC (REWRITE_RULE[g1;g2;g3] th'))))) THEN
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_ENV_GOT th)) THEN
  hsl_with_asm (hsl_is_app "allocator_model") (fun th ->
    hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      STRIP_ASSUME_TAC(MP (SPECL [`h:H`; `s:armstate`]
        (CONJUNCT1(REWRITE_RULE[allocator_model] th))) hr))) THEN
  hsl_with_asm hsl_is_all_live_blocks (fun allth ->
   hsl_with_asm (hsl_is_mem_of hsee_conn_v) (fun memc ->
   hsl_with_asm (hsl_is_mem_of hsee_bdata_v) (fun memb ->
     let cf = hsl_blockfacts allth memc (lhand(concl memc)) in
     let bf = hsl_blockfacts allth memb (lhand(concl memb)) in
     MAP_EVERY STRIP_ASSUME_TAC [cf; bf]))) THEN
  SUBGOAL_THEN `~((conn:int64,4280) = (bdata:int64,val(bsize:int32)))`
   ASSUME_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN
    FIRST_ASSUM(fun th -> if concl th = `~(bdata:int64 = conn)` then
                  MP_TAC th else NO_TAC) THEN MESON_TAC[];
    ALL_TAC] THEN
  hsl_with_asm hsl_is_pairwise_nov (fun pw ->
   hsl_with_asm (hsl_is_mem_of hsee_conn_v) (fun memc ->
   hsl_with_asm (hsl_is_mem_of hsee_bdata_v) (fun memb ->
   hsl_with_asm (fun th -> is_neg (concl th) && is_eq(rand(concl th)) &&
                            is_pair(lhand(rand(concl th)))) (fun neq ->
     ASSUME_TAC (MATCH_MP S2N_HSL_PAIRWISE_NONOV
       (CONJ pw (CONJ memc (CONJ memb neq)))))))) THEN
  W(fun (asl,_) ->
    let alls = filter hsl_is_all_nov_regions (map snd asl) in
    let exc = snd(find (fun (_,th) -> hsl_is_ex_contained hsee_conn_v th) asl)
    and exb = snd(find (fun (_,th) -> hsl_is_ex_contained hsee_bdata_v th)
                       asl) in
    MAP_EVERY (fun a -> MAP_EVERY (fun ex ->
      ASSUME_TAC (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ ex a)))
      [exc; exb]) alls);;

(* the stuffer of the state as the fields of the connection *)

let hsee_norm_stuffer_rule th =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[s2n_int_stuffer; LET_DEF; LET_END_DEF;
                 GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th);;

(* the fields of the connection of the state that are slices of the bytes   *)
(* cc (the equation read (memory :> bytes (conn,4280)) s = cc is among the  *)
(* assumptions)                                                             *)

let hsee_slice_fact k m =
  let ths tm = EQT_ELIM(NUM_REDUCE_CONV tm) in
  let leq a b = mk_comb(mk_comb(`(<=):num->num->bool`,
                  mk_binop `(+):num->num->num` (mk_small_numeral a)
                                               (mk_small_numeral b)),`4280`) in
  hsl_with_asm (hsl_asm_is `read (memory :> bytes (conn,4280)) s = cc`)
   (fun cth ->
     let lem = match m with
         1 -> S2N_HSEE_READ_BYTES8 | 4 -> S2N_HSEE_READ_BYTES32
       | 8 -> S2N_HSEE_READ_BYTES64 | _ -> failwith "hsee_slice_fact" in
     ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
       (MP (SPECL [`conn:int64`; `4280`; `cc:num`; mk_small_numeral k;
                   `s:armstate`] lem)
           (CONJ cth (ths (leq k m))))));;

let hsee_slice8 k = hsee_slice_fact k 1
and hsee_slice32 k = hsee_slice_fact k 4
and hsee_slice64 k = hsee_slice_fact k 8;;

(* the bytes of the field (k,m) of the connection as a function of cc *)

let hsee_slice_tac k m =
  hsl_with_asm (hsl_asm_is `read (memory :> bytes (conn,4280)) s = cc`)
   (fun cth ->
    REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN
    ACCEPT_TAC (MP (SPECL [`conn:int64`; `4280`; `cc:num`;
                           mk_small_numeral k; mk_small_numeral m;
                           `s:armstate`] S2N_HSEE_READ_BYTES)
                   (CONJ cth (EQT_ELIM(NUM_REDUCE_CONV
                     (mk_comb(mk_comb(`(<=):num->num->bool`,
                        mk_binop `(+):num->num->num` (mk_small_numeral k)
                                                     (mk_small_numeral m)),
                        `4280`)))))));;

(* the write cursor of handshake.io is 4 (the header of the message was      *)
(* written), and the fields of handshake.io, the protocol version as slices  *)
(* of cc                                                                     *)

let HSEE_FIELDS_TAC =
  FIRST_X_ASSUM(fun th ->
    if concl th = `wc = word (SUC (SUC (SUC (SUC 0)))):int32` then
      ASSUME_TAC(REWRITE_RULE[ARITH_RULE `SUC(SUC(SUC(SUC 0))) = 4`] th)
    else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `SUC(SUC(SUC(SUC 0))) = 4`]) THEN
  hsee_slice32 1900 THEN hsee_slice32 1904 THEN hsee_slice32 1896 THEN
  hsee_slice32 1880 THEN hsee_slice8 1908 THEN hsee_slice8 163;;

(* an assumption that is a ghost equation of a field of the connection *)

let hsee_is_ghost_eq th =
  try let c = concl th in
      is_eq c && is_var(rand c) &&
      (let l = lhand c in
       fst(dest_const(rator(rator l))) = "read" && rand l = `s:armstate` &&
       has_const_named "word_add" l)
  with _ -> false;;

(* ------------------------------------------------------------------------- *)
(* What the library state and the conjunct s2n_int_hio of the invariant      *)
(* give. The table that maps the iana value of an extension to its id is one *)
(* of the static data of the image that the environment has                  *)
(* (s2n_lib_static). A handler that leaves the data pointer, the size, the   *)
(* allocated size and the growable flag of the blob of handshake.io alone    *)
(* and keeps bits 0 and 1 of its flags byte keeps s2n_int_hio                *)
(* (S2N_HSL_INT_HIO_KEEP): the tactic closes that conjunct of the invariant  *)
(* at the final state s' from the facts kept (the reads of the four fields   *)
(* of the blob at s' are those at s; the flags by the tactic given, which    *)
(* resolves "bits 0 and 1 of the flags at s imply those of the flags at      *)
(* s'").                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_ENV_IDS = prove
 (`!pc imp hs12 sm12 s.
     s2n_srv_env pc imp hs12 sm12 s
     ==> !i. i < 60
             ==> read (memory :> bytes8(word(pc +
                   data_s2n_extension_ianas_to_ids + i))) s =
                 word(s2n_extension_id_gcc13_O2 (word i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env; s2n_lib_static] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HSEE_HIO_KEEP_TAC (flagtac:tactic) =
  REWRITE_TAC[tls_g_tr] THEN
  MATCH_MP_TAC S2N_HSL_INT_HIO_KEEP THEN EXISTS_TAC `s:armstate` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [flagtac; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if hsl_is_app "s2n_int_hio" th
                        then ACCEPT_TAC(REWRITE_RULE[tls_g_tr] th)
                        else NO_TAC);;
