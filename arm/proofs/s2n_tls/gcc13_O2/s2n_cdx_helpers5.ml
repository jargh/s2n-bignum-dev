(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Helpers of the proofs of the lemmas of the receive callbacks supported_   *)
(* versions, supported_groups and application_layer_protocol_negotiation for *)
(* the narrow contract with a second region (s2n_cdx_recv_contract_gcc13_O2  *)
(* of s2n_cdx_lift_spec.ml): lemmas and tactics, no statements. They are the *)
(* helpers of s2n_contracts_discharged_5.ml (copies, with the prefix         *)
(* S2N_CDX5_), except for the tactics that use the environment (ea,el),      *)
(* which are those of s2n_cdx_env.ml (the three regions of s2n_cdx_env_      *)
(* gcc13_O2).                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cdx_env.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas: fields of a region with known contents, the bytes of      *)
(* numbers built with s2n_elp_put_gcc13_O2, regions from their pieces, words *)
(* as bytes, and the value of an option.                                     *)
(* ------------------------------------------------------------------------- *)

(* The value of an option                                                    *)

let S2N_CDX5_THE = new_recursive_definition option_RECURSION
 `s2n_cdx5_the_gcc13_O2 (SOME (x:A)) = x`;;

(* Fields of a region with known contents (as S2N_CD3_READ_BYTES8 of         *)

(* s2n_contracts_discharged_3.ml)                                            *)

let S2N_CDX5_READ_BYTES8 = prove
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

let S2N_CDX5_READ_BYTES16 = prove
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

let S2N_CDX5_READ_BYTES32 = prove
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

let S2N_CDX5_READ_BYTES64 = prove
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

(* The bytes of numbers (copies of the lemmas of                             *)

(* s2n_extension_list_process_proof.ml)                                      *)

let S2N_CDX5_BYTES_BOUND = prove
 (`!x k l. s2n_elp_bytes_gcc13_O2 x k l < 2 EXP (8 * l)`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

let S2N_CDX5_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_elp_bytes_gcc13_O2 y p (k + m) =
     s2n_elp_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_elp_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; LEFT_ADD_DISTRIB; EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_CDX5_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_elp_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_elp_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1; MOD_LT]);;

let S2N_CDX5_BYTES_MOD = prove
 (`!z p m q. p + m <= q
             ==> s2n_elp_bytes_gcc13_O2 (z MOD 2 EXP (8 * q)) p m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `8 * q = 8 * p + 8 * (q - p)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_CDX5_BYTES_DIV = prove
 (`!z p m q. q <= p
             ==> s2n_elp_bytes_gcc13_O2 (z DIV 2 EXP (8 * q)) (p - q) m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_DIV] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CDX5_PUT_PARTS = prove
 (`!x k l v.
     s2n_elp_put_gcc13_O2 x k l v MOD 2 EXP (8 * k) = x MOD 2 EXP (8 * k) /\
     s2n_elp_put_gcc13_O2 x k l v DIV 2 EXP (8 * (k + l)) =
     x DIV 2 EXP (8 * (k + l)) /\
     s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) k l =
     v MOD 2 EXP (8 * l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elp_put_gcc13_O2; s2n_elp_bytes_gcc13_O2] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN
  ABBREV_TAC `A = 2 EXP (8 * k)` THEN ABBREV_TAC `B = 2 EXP (8 * l)` THEN
  SUBGOAL_THEN `~(A = 0) /\ ~(B = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `x MOD A < A /\ v MOD B < B` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  ABBREV_TAC `q = x DIV (A * B)` THEN ABBREV_TAC `r = x MOD A` THEN
  ABBREV_TAC `w = v MOD B` THEN
  SUBGOAL_THEN `r + A * w + (A * B) * q = r + A * (w + B * q)`
  SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT];
    SUBGOAL_THEN `r + A * (w + B * q) = (r + A * w) + (A * B) * q`
    SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; MULT_EQ_0] THEN
    REWRITE_TAC[ARITH_RULE `a + b = b <=> a = 0`] THEN
    MATCH_MP_TAC DIV_LT THEN
    MATCH_MP_TAC(ARITH_RULE
     `r < A /\ A * (w + 1) <= A * B ==> r + A * w < A * B`) THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[DIV_MULT_ADD; DIV_LT; ADD_CLAUSES] THEN
    REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT]]);;

let S2N_CDX5_BYTES_PUT = prove
 (`(!x k l v p m.
      p + m <= k
      ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) p m =
          s2n_elp_bytes_gcc13_O2 x p m) /\
   (!x k l v p m.
      k + l <= p
      ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) p m =
          s2n_elp_bytes_gcc13_O2 x p m) /\
   (!x k l v.
      s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) k l =
      v MOD 2 EXP (8 * l))`,
  REWRITE_TAC[S2N_CDX5_PUT_PARTS] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_CDX5_BYTES_MOD th)]) THEN
    REWRITE_TAC[S2N_CDX5_PUT_PARTS];
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_CDX5_BYTES_DIV th)]) THEN
    REWRITE_TAC[S2N_CDX5_PUT_PARTS]]);;

let S2N_CDX5_PUT_BOUND = prove
 (`!x k l v n.
     x < 2 EXP (8 * n) /\ k + l <= n
     ==> s2n_elp_put_gcc13_O2 x k l v < 2 EXP (8 * n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `2 EXP (8 * n) = 2 EXP (8 * (k + l)) * 2 EXP (8 * (n - (k + l)))`
  (fun th -> SUBST1_TAC th THEN
             UNDISCH_TAC `x < 2 EXP (8 * n)` THEN SUBST1_TAC th) THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`; `x:num`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`; `s2n_elp_put_gcc13_O2 x k l v`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ; S2N_CDX5_PUT_PARTS] THEN
  MESON_TAC[]);;

(* A piece of a region with known contents, and a region from two pieces,    *)

(* at the offset b from the base a (the region at a + b + p, as the bytes    *)

(* of y from p)                                                              *)

let S2N_CDX5_READ_PIECE = prove
 (`!(a:int64) b n X k m s.
     read (memory :> bytes(word_add a (word b),n)) s = X /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word(b + k)),m)) s =
         s2n_elp_bytes_gcc13_O2 X k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_CDX5_READ_SPLIT = prove
 (`!(a:int64) b y p k m s.
     read (memory :> bytes(word_add a (word(b + p)),k)) s =
     s2n_elp_bytes_gcc13_O2 y p k /\
     read (memory :> bytes(word_add a (word((b + p) + k)),m)) s =
     s2n_elp_bytes_gcc13_O2 y (p + k) m
     ==> read (memory :> bytes(word_add a (word(b + p)),k + m)) s =
         s2n_elp_bytes_gcc13_O2 y p (k + m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_CDX5_BYTES_SPLIT]);;

let S2N_CDX5_READ_WHOLE = prove
 (`!(a:int64) b n y s.
     y < 2 EXP (8 * n) /\
     read (memory :> bytes(word_add a (word(b + 0)),n)) s =
     s2n_elp_bytes_gcc13_O2 y 0 n
     ==> read (memory :> bytes(word_add a (word b),n)) s = y`,
  SIMP_TAC[ADD_CLAUSES; S2N_CDX5_BYTES_ALL]);;

let S2N_CDX5_READ_WORDS = prove
 (`(!(a:int64) s. read (memory :> bytes64 a) s =
                  word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s. read (memory :> bytes32 a) s =
                  word(read (memory :> bytes(a,4)) s)) /\
   (!(a:int64) s. read (memory :> bytes16 a) s =
                  word(read (memory :> bytes(a,2)) s)) /\
   (!(a:int64) s. read (memory :> bytes8 a) s =
                  word(read (memory :> bytes(a,1)) s))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE]);;

let S2N_CDX5_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_CDX5_UNWIND1 = prove
 (`!P (a:A). (!x. SOME a = SOME x ==> P x) <=> P a`,
  REWRITE_TAC[option_INJ] THEN MESON_TAC[]);;

let S2N_CDX5_SOME = prove
 (`!x:(A)option. ~(x = NONE) <=> ?y. x = SOME y`,
  MESON_TAC[cases "option"; option_DISTINCT]);;

(* Words read as bytes, and the bytes of a number as a word                  *)

let S2N_CDX5_WORD_BYTES = prove
 (`(!(a:int64) s x. read (memory :> bytes64 a) s = x
                   ==> read (memory :> bytes(a,8)) s = val x) /\
   (!(a:int64) s x. read (memory :> bytes32 a) s = x
                   ==> read (memory :> bytes(a,4)) s = val x) /\
   (!(a:int64) s x. read (memory :> bytes16 a) s = x
                   ==> read (memory :> bytes(a,2)) s = val x) /\
   (!(a:int64) s x. read (memory :> bytes8 a) s = x
                   ==> read (memory :> bytes(a,1)) s = val x)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; BYTES32_WBYTES;
              BYTES16_WBYTES; BYTES8_WBYTES; VAL_READ_WBYTES; DIMINDEX_64;
              DIMINDEX_32; DIMINDEX_16; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CDX5_VAL_MOD = prove
 (`(!w:int64. val w MOD 2 EXP (8 * 8) = val w) /\
   (!w:int32. val w MOD 2 EXP (8 * 4) = val w) /\
   (!w:int16. val w MOD 2 EXP (8 * 2) = val w) /\
   (!w:byte. val w MOD 2 EXP (8 * 1) = val w)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  W(MP_TAC o PART_MATCH lhand VAL_BOUND o lhand o snd) THEN
  REWRITE_TAC[DIMINDEX_64; DIMINDEX_32; DIMINDEX_16; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_CDX5_VAL_WORD_BYTES = prove
 (`(!x p. val(word(s2n_elp_bytes_gcc13_O2 x p 8):int64) =
          s2n_elp_bytes_gcc13_O2 x p 8) /\
   (!x p. val(word(s2n_elp_bytes_gcc13_O2 x p 4):int32) =
          s2n_elp_bytes_gcc13_O2 x p 4) /\
   (!x p. val(word(s2n_elp_bytes_gcc13_O2 x p 2):int16) =
          s2n_elp_bytes_gcc13_O2 x p 2) /\
   (!x p. val(word(s2n_elp_bytes_gcc13_O2 x p 1):byte) =
          s2n_elp_bytes_gcc13_O2 x p 1)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; DIMINDEX_32; DIMINDEX_16;
              DIMINDEX_8] THEN
  MATCH_MP_TAC MOD_LT THEN
  W(MP_TAC o PART_MATCH lhand S2N_CDX5_BYTES_BOUND o lhand o snd) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* A region inside a structure that does not wrap around the end of the      *)

(* address space and is not at 0 does not contain the address 0              *)

let S2N_CDX5_NOT_ZERO_RANGE = prove
 (`!(a:int64) n k m.
     ~(a = word 0) /\ val a + n <= 2 EXP 64 /\ k + m <= n
     ==> nonoverlapping (word_add a (word k),m) (word 0,1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  REWRITE_TAC[ARITH_RULE `j < 1 <=> j = 0`] THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
  ASM_CASES_TAC `i < m` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  UNDISCH_TAC `~(a:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ i MOD 2 EXP 64 = i /\
                (val(a:int64) + k) MOD 2 EXP 64 = val a + k /\
                ((val a + k) + i) MOD 2 EXP 64 = (val a + k) + i`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let S2N_CDX5_NOT_ZERO_PTR = prove
 (`!(a:int64) n k.
     ~(a = word 0) /\ val a + n <= 2 EXP 64 /\ k < n
     ==> ~(word_add a (word k) = word 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `k:num`; `1`] S2N_CDX5_NOT_ZERO_RANGE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `k + 1 <= n <=> k < n`] THEN
  REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_CDX5_ADDR = prove
 (`!(p:int64) n k. word_add (word_add p (word n)) (word k) =
                   word_add p (word(n + k))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_CDX5_ADDR_CONV =
  GEN_REWRITE_CONV I [S2N_CDX5_ADDR] THENC
  RAND_CONV(RAND_CONV NUM_ADD_CONV);;

(* ------------------------------------------------------------------------- *)
(* Generic tactics: the assembly of a region from its pieces, the facts of   *)
(* the connection and of the environment at s0, the pieces of the region at  *)
(* s0, and the end of a proof of the contract.                               *)
(* ------------------------------------------------------------------------- *)

(* The bytes at p of a number built by s2n_elp_put_gcc13_O2 from numerals    *)

(* offsets: the bytes of the number below (pieces apart), or the value put   *)

(* (the same piece)                                                          *)

let S2N_CDX5_BYTES_PUT_CONV =
  let [th1; th2; th3] = CONJUNCTS S2N_CDX5_BYTES_PUT in
  fun tm ->
    match tm with
      Comb(Comb(Comb(Const("s2n_elp_bytes_gcc13_O2",_),
        Comb(Comb(Comb(Comb(Const("s2n_elp_put_gcc13_O2",_),x),k),l),v)),p),m)
      when is_numeral k && is_numeral l && is_numeral p && is_numeral m ->
        let kn = dest_small_numeral k and ln = dest_small_numeral l
        and pn = dest_small_numeral p and mn = dest_small_numeral m in
        if pn = kn && mn = ln then SPECL [x;k;l;v] th3
        else if pn + mn <= kn then
          MP (SPECL [x;k;l;v;p;m] th1)
             (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool`
                         (mk_binop `(+):num->num->num` p m) k)))
        else if kn + ln <= pn then
          MP (SPECL [x;k;l;v;p;m] th2)
             (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool`
                         (mk_binop `(+):num->num->num` k l) p)))
        else failwith "S2N_CDX5_BYTES_PUT_CONV: overlapping pieces"
    | _ -> failwith "S2N_CDX5_BYTES_PUT_CONV";;

(* The goal read (memory :> bytes(word_add a (word b),n)) s = y proved from  *)

(* the pieces of lengths ls (summing to n): y is abbreviated to Y, its bound *)

(* is proved by bound_tac, and each piece by piece_tac, on the goal          *)

(* read (memory :> bytes(word_add a (word(b + p)),l)) s =                    *)

(* s2n_elp_bytes_gcc13_O2 Y p l with the numerals reduced.                   *)

let S2N_CDX5_ASSEMBLE_TAC (ls:int list) bound_tac piece_tac : tactic =
  fun (asl,w as gl) ->
    let lt,y = dest_eq w in
    let s = rand lt in
    let ba,nt = dest_pair(rand(rand(rand(rator lt)))) in
    let a = lhand ba and bt = rand(rand ba) in
    let yv = mk_var("Y",`:num`) in
    let red th = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th in
    let rec split p ls =
      match ls with
        [] -> failwith "S2N_CDX5_ASSEMBLE_TAC: no pieces"
      | [l] -> piece_tac
      | l::rest ->
          let m = itlist (+) rest 0 in
          let th = red(SPECL [a; bt; yv; mk_small_numeral p;
                              mk_small_numeral l;
                              mk_small_numeral m; s] S2N_CDX5_READ_SPLIT) in
          MATCH_MP_TAC th THEN CONJ_TAC THENL
           [piece_tac; split (p + l) rest] in
    let th0 = red(SPECL [a; bt; nt; yv; s] S2N_CDX5_READ_WHOLE) in
    let eqt = mk_eq(y,yv) in
    (SUBGOAL_THEN (mk_exists(yv,eqt)) (X_CHOOSE_TAC yv) THENL
      [EXISTS_TAC y THEN REFL_TAC; ALL_TAC] THEN
     FIRST_ASSUM(fun th -> if concl th = eqt
                 then GEN_REWRITE_TAC RAND_CONV [th] else NO_TAC) THEN
     MATCH_MP_TAC th0 THEN CONJ_TAC THENL
      [EXPAND_TAC "Y" THEN bound_tac; split 0 ls]) gl;;

(* The bound of numbers built by puts over a number with a known bound       *)

let S2N_CDX5_BOUND_TAC defs =
  REWRITE_TAC defs THEN
  REPEAT(MATCH_MP_TAC S2N_CDX5_PUT_BOUND THEN
         CONJ_TAC THENL [ALL_TAC; CONV_TAC NUM_REDUCE_CONV]) THEN
  FIRST_ASSUM ACCEPT_TAC;;

(* v < 2 EXP (8 * n) for the contents v of a region of n bytes (as           *)

(* S2N_CD3_REGION_BOUND_TAC)                                                 *)

let S2N_CDX5_REGION_BOUND_TAC v n =
  let nt = mk_small_numeral n in
  let bnd = subst [nt,`n:num`] `2 EXP (8 * n)` in
  SUBGOAL_THEN (mk_comb(mk_comb(`(<):num->num->bool`,v),bnd))
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = v
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND];
    ALL_TAC];;

(* The field facts of the connection at s0, with the names of the fields     *)

let S2N_CDX5_FIELDS_TAC fields =
  W(fun (asl,w) ->
    let hyps = filter (fun th -> let c = concl th in
       is_eq c && is_var(rhs c) &&
       can (find_term ((=) `cc:num`)) (lhs c)) (map snd asl) in
    let cth = snd(find (fun (_,th) -> is_eq(concl th) &&
                          rhs(concl th) = `cc:num`) asl) in
    MAP_EVERY (fun (rule,k) ->
      let th1 = SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                       k; `s0:armstate`] rule in
      let th2 = MP th1 (CONJ cth
                  (EQT_ELIM(NUM_REDUCE_CONV(rand(lhand(concl th1)))))) in
      let th3 = if k = `0` then
                  REWRITE_RULE[WORD_ADD_0; MULT_CLAUSES; EXP; DIV_1] th2
                else th2 in
      ASSUME_TAC(REWRITE_RULE hyps th3)) fields);;

(* The pieces (k,m) of the region at conn + b whose contents at s0 are cw,   *)

(* at the addresses conn + (b + k)                                           *)

let S2N_CDX5_PIECES_TAC b n cw pieces =
  MAP_EVERY (fun (k,m) ->
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = cw &&
         can (find_term ((=) `s0:armstate`)) (concl th) then
        let th1 = SPECL [`conn:int64`; mk_small_numeral b; mk_small_numeral n;
                         cw; mk_small_numeral k; mk_small_numeral m;
                         `s0:armstate`] S2N_CDX5_READ_PIECE in
        let th2 = MP th1 (CONJ th
                    (EQT_ELIM(NUM_REDUCE_CONV(rand(lhand(concl th1)))))) in
        ASSUME_TAC(CONV_RULE(LAND_CONV(DEPTH_CONV NUM_ADD_CONV)) th2)
      else NO_TAC)) pieces;;

(* The facts of words at s as facts of bytes (for the pieces)                *)

let S2N_CDX5_WORDS_TO_BYTES_TAC s =
  let [r64;r32;r16;r8] = CONJUNCTS S2N_CDX5_WORD_BYTES in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_eq c && can (find_term ((=) s)) (lhand c) then
      FIRST (map (fun r -> try ASSUME_TAC(MATCH_MP r th)
                           with Failure _ -> NO_TAC) [r64;r32;r16;r8])
      ORELSE ALL_TAC
    else ALL_TAC) ths);;

(* val v = p, from the facts read (memory :> bytesN a) s = v and             *)

(* read (memory :> bytes(a,N DIV 8)) s = p (N the size of v)                 *)

let S2N_CDX5_SAME_TAC (v:term) =
  let [r64;r32;r16;r8] = CONJUNCTS S2N_CDX5_WORD_BYTES in
  let ty = type_of v in
  let rl = if ty = `:int64` then r64 else if ty = `:int32` then r32
           else if ty = `:int16` then r16 else r8 in
  FIRST_ASSUM(fun wth ->
    if is_eq(concl wth) && rhs(concl wth) = v then
      let bth = MATCH_MP rl wth in
      FIRST_ASSUM(fun pth ->
        if is_eq(concl pth) && lhs(concl pth) = lhs(concl bth) &&
           not(rhs(concl pth) = rhs(concl bth))
        then ASSUME_TAC(TRANS (SYM bth) pth) else NO_TAC)
    else NO_TAC);;

(* The contract's W0 and the region, at the end                              *)

let S2N_CDX5_W0_TAC =
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32; S2N_CDX5_THE] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

let S2N_CDX5_END_TAC region_tac =
  REPEAT CONJ_TAC THEN
  W(fun (asl,w) ->
    if can (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
                                     "bytes" with Failure _ -> false)) w
    then region_tac else S2N_CDX5_W0_TAC);;


(* A goal nonoverlapping (a,m) (c,n) where one region is in the environment*)

(* and the other is apart from the image, the data segment and (xa,xl)     *)

let S2N_CDX5_APART_TAC =
  W(fun (asl,w) ->
    let a,b = dest_pair(lhand w) and c,d = dest_pair(rand w) in
    let env a b c d =
      MP_TAC(SPECL [`pc:num`; `xa:int64`; `xl:num`; a; b; c; d]
                   S2N_CDX_ENV_APART) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        FIRST [ASM_REWRITE_TAC[] THEN NO_TAC; NONOVERLAPPING_TAC];
        SIMP_TAC[]] in
    FIRST [NONOVERLAPPING_TAC; env a b c d; env c d a b]);;

(* Implications whose antecedents are assumptions, resolved                  *)

let S2N_CDX5_MP_ASMS_TAC =
  ASSUM_LIST(fun ths ->
    let ants = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_imp c && mem (lhand c) ants
      then STRIP_ASSUME_TAC(MP th (ASSUME(lhand c)))
      else ALL_TAC) ths);;

(* Instances at x of the universally quantified implications with the        *)

(* antecedent x < n of the assumption x < n                                  *)

let S2N_CDX5_INST_TAC x n =
  let ant = mk_binop `(<):num->num->bool` x n in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_forall c then
      try let th1 = SPEC x th in
          if is_imp(concl th1) && lhand(concl th1) = ant
          then STRIP_ASSUME_TAC(MP th1 (ASSUME ant)) else ALL_TAC
      with Failure _ -> ALL_TAC
    else ALL_TAC) ths);;

let S2N_CDX5_RESOLVE_TAC ant =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = ant)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

(* Implications among the assumptions whose antecedents the case facts       *)

(* decide, resolved                                                          *)

let S2N_CDX5_RESOLVE_WITH_TAC facts =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_imp c then
      let th' = REWRITE_RULE facts th in
      let c' = concl th' in
      if c' = c || c' = `T` || is_imp c' then ALL_TAC
      else STRIP_ASSUME_TAC th'
    else ALL_TAC) ths);;
