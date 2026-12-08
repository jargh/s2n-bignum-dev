(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of s2n_extension_recv_gen_spec.ml: the lifting lemma of the narrow *)
(* recv contract (a callback that meets it meets the generalized contract    *)
(* with the outcome relations R m c' m' <=> b /\ c' = s2n_elp_put cc wo wl   *)
(* cw' /\ m' = m and E m e m' <=> ~b /\ e = err /\ m' = m), and the theorem  *)
(* of s2n_extension_recv(ext,                                                *)
(* conn, in) with the generalized contract of the callback.                  *)
(*                                                                           *)
(* The lifting lemma applies the narrow contract at the state of the         *)
(* generalized one, with ARM_BIGSTEP_TAC (the allocator, AWS-LC's region and *)
(* the blocks of the caller are untouched by a callback that only changes    *)
(* the region (conn + wo,wl), the stuffer's cursors, the thread-local block  *)
(* and its 512 bytes of stack), and the bytes of the connection afterwards   *)
(* are those of cc with the region replaced (a splice of three pieces).      *)
(*                                                                           *)
(* The theorem of s2n_extension_recv is proved as that of                    *)
(* s2n_extension_recv_proof.ml (the helpers are copies of those of that file *)
(* with the prefix S2N_ERGR_), with the allocator tactics of                 *)
(* s2n_extension_recv_gen_helpers.ml for the frame and the state of the      *)
(* allocator. The call of the callback, from 0x45490, is the lemma           *)
(* S2N_ERGR_CALL (as in the narrow proof): it calls the callback through its *)
(* generalized contract (the window of 65536 bytes, with the allocator, the  *)
(* blocks of the caller and AWS-LC's region carried through), splits on its  *)
(* outcome, and on success sets the bit of the id in the bitmap (the load,   *)
(* the or and the store of one byte, by cases of the byte id DIV 8), and     *)
(* the connection afterwards is the bytes c' that the callback left with the *)
(* three bytes of the bitmap replaced. The main proof does the tests of the  *)
(* pointers (not NULL here), the computation of the id, the test of the      *)
(* request sent for a response and that of the minimum version, as the       *)
(* narrow proof does, and uses S2N_ERGR_CALL as its last step.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ERGR_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_recv"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The lifting lemma of the narrow recv contract.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ERG_NARROW_LIFT = prove
 (S2N_ERG_NARROW_LIFT_STMT,
  MAP_EVERY X_GEN_TAC [`f:int64`; `pc:num`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
    `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `conn:int64`; `cc:num`; `wo:num`; `wl:num`; `d:byte list`; `b:bool`;
    `cw':num`; `err:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x")))))
    THEN
  REWRITE_TAC[s2n_extension_recv_recv_gcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `m:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  REMOVE_THEN "x" (MP_TAC o
    REWRITE_RULE[s2n_extension_recv_recv_contract_gcc13_O2]) THEN
  DISCH_THEN(MP_TAC o SPECL [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`]) THEN
  ASM_REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (conn:int64,wo) (word_add conn (word wo),wl)
    /\ nonoverlapping (word_add conn (word(wo + wl)),4280 - (wo + wl))
    (word_add conn (word wo),wl)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `4280`; `wo:num`; `wl:num`]
     S2N_ERGA_PIECES_NONOV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun xth ->
    ENSURES_INIT_TAC "s0" THEN S2N_ERGA_SNAP0_TAC THEN
    SUBGOAL_THEN `cc < 2 EXP (8 * 4280)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `s0:armstate`]
       S2N_ERGA_READ_BOUND) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytes(conn,wo)) s0 = s2n_elp_bytes_gcc13_O2
      cc 0 wo` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `0`; `wo:num`;
       `s0:armstate`] S2N_ERGA_READ_BYTES) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_ARITH_TAC];
        REWRITE_TAC[WORD_ADD_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytes(word_add conn (word(wo + wl)),4280 -
      (wo + wl))) s0 = s2n_elp_bytes_gcc13_O2 cc (wo + wl) (4280 - (wo + wl))`
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `wo + wl:num`; `4280 - (wo
       + wl):num`; `s0:armstate`] S2N_ERGA_READ_BYTES) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_ARITH_TAC];
        REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] xth) THEN
    ARM_BIGSTEP_TAC S2N_ERGR_EXEC "s1") THENL
   [MATCH_MP_TAC S2N_ERGA_READ_BYTES THEN EXISTS_TAC `4280` THEN
     ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `wo + wl <= 80 \/ (89 <= wo /\ wo + wl <= 2808) \/ 3512 <= wo`
   MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
  S2N_ERGA_FINAL_TAC `s1:armstate` THEN
  (FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[alloc_snapshot] o check (fun
    th -> is_alloc_snapshot (concl th))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]]) THEN
  (SUBGOAL_THEN `cw' < 2 EXP (8 * wl)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add conn (word wo):int64`; `wl:num`; `cw':num`;
     `s1:armstate`] S2N_ERGA_READ_BOUND) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `b:bool` THENL
   [DISJ1_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `bit 31 (read W0 s1)
       <=> ~b`)) THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `s2n_elp_put_gcc13_O2 cc wo wl cw'` THEN ASM_REWRITE_TAC[]
        THEN
      MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `wo:num`; `wl:num`;
        `cw':num`; `s1:armstate`] S2N_ERGA_SPLICE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    DISJ2_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `bit 31 (read W0 s1)
       <=> ~b`)) THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `err:num` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]));;

(* ------------------------------------------------------------------------- *)
(* Zero extensions, and the helpers of the narrow proof (copies,             *)
(* with the prefix S2N_ERGR_): numbers, ids of the extensions,               *)
(* the table of the image and the search loop.                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Zero extensions, and the byte id DIV 8 and the bit id MOD 8 as the code   *)
(* computes them for the bitmaps (UBFX, LSR, AND, LSL, ASR).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGR_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_ERGR_ZX_CONV =
  SIMP_CONV[S2N_ERGR_ZX_GEN; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_ERGR_INDEX = prove
 (`!n. n < 21
       ==> word_zx (word_ushr (word_zx (word n:int64):int32) 3):int64 =
           word(n DIV 8) /\
           word_and (word_jshl (word 1:int32)
                      (word_and (word_zx (word n:int64)) (word 7)))
                    (word 255) =
           word(2 EXP (n MOD 8)) /\
           word_subword (word n:int64) (3,5):int64 = word(n DIV 8) /\
           word_and (word_zx (word n:int64):int32) (word 7) = word(n MOD 8)`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV));;

let S2N_ERGR_RBIT = prove
 (`!(b:byte) j. j < 8
     ==> (bit 0 (word_zx (word_zx (word_jshr
            (word_zx (word_zx (word_zx b:int32):int64):int32)
            (word_zx (word_zx (word j:int32):int64):int32)):int64):int32) <=>
          bit j b)`,
  REPEAT STRIP_TAC THEN
  CONV_TAC(LAND_CONV S2N_ERGR_ZX_CONV) THEN
  REWRITE_TAC[word_jshr; BIT_WORD_ISHR; BIT_WORD_ZX; DIMINDEX_8;
              DIMINDEX_32] THEN
  SUBGOAL_THEN `val(word j:int32) MOD 32 = j` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `j MOD 2 EXP 32 = j` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `j < 8 ==> j < 32`]);;

let S2N_ERGR_NEWBYTE = prove
 (`!(b:byte) j. j < 8
     ==> word_zx (word_zx (word_zx (word_or
           (word_zx (word_zx (word(2 EXP j):int32):int64):int32)
           (word_zx (word_zx (word_zx b:int32):int64):int32)):int64):int32)
         :byte =
         word_or b (word(2 EXP j))`,
  REPEAT STRIP_TAC THEN
  CONV_TAC(LAND_CONV S2N_ERGR_ZX_CONV) THEN
  REWRITE_TAC[WORD_ZX_OR] THEN
  CONV_TAC(LAND_CONV S2N_ERGR_ZX_CONV) THEN
  GEN_REWRITE_TAC LAND_CONV [WORD_OR_SYM] THEN AP_TERM_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MOD_LT THEN TRANS_TAC LTE_TRANS `2 EXP 8` THEN
  ASM_REWRITE_TAC[LT_EXP] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bitmaps: a region of 3 bytes as its parts below, at and above the     *)
(* byte k, the test of the bit id of a bitmap as the bit id MOD 8 of its     *)
(* byte id DIV 8, and the setting of that bit.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGR_BYTES3 = prove
 (`!(a:int64) k s.
     k < 3
     ==> read (memory :> bytes(a,3)) s =
         read (memory :> bytes(a,k)) s +
         2 EXP (8 * k) * val(read (memory :> bytes8(word_add a (word k))) s) +
         2 EXP (8 * (k + 1)) *
         read (memory :> bytes(word_add a (word(k + 1)),2 - k)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  MP_TAC(ISPECL [`a:int64`; `k:num`; `1 + (2 - k)`;
                 `read memory (s:armstate)`] READ_BYTES_COMBINE) THEN
  MP_TAC(ISPECL [`word_add (a:int64) (word k)`; `1`; `2 - k`;
                `read memory (s:armstate)`] READ_BYTES_COMBINE) THEN
  SUBGOAL_THEN `k + 1 + 2 - k = 3` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ARITH_RULE `8 * (k + 1) = 8 * k + 8 * 1`; EXP_ADD] THEN
  ARITH_TAC);;

let S2N_ERGR_VAL_OR_POW2 = prove
 (`!(b:byte) j. j < 8
       ==> val(word_or b (word(2 EXP j))) =
           if bit j b then val b else val b + 2 EXP j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_and (b:byte) (word(2 EXP j)) =
                (if bit j b then word(2 EXP j) else word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_POW2; DIMINDEX_8] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[BIT_WORD_POW2; BIT_WORD_0; DIMINDEX_8] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(2 EXP j):byte) = 2 EXP j` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP 8` THEN ASM_REWRITE_TAC[LT_EXP] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:byte`; `word(2 EXP j):byte`] VAL_WORD_ADD_AND_OR) THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC);;

let S2N_ERGR_SPLIT = prove
 (`!lo (b:byte) hi id.
     lo < 2 EXP (8 * (id DIV 8))
     ==> (lo + 2 EXP (8 * (id DIV 8)) * val b +
          2 EXP (8 * (id DIV 8 + 1)) * hi) DIV 2 EXP id =
         val b DIV 2 EXP (id MOD 8) + 2 EXP (8 - id MOD 8) * hi`,
  REPEAT GEN_TAC THEN
  MAP_EVERY ABBREV_TAC [`k = id DIV 8`; `j = id MOD 8`] THEN
  SUBGOAL_THEN `id = 8 * k + j /\ j < 8` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["k"; "j"] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 EXP (8 * (k + 1)) = 2 EXP (8 * k) * 256 /\
                2 EXP (8 * k + j) = 2 EXP (8 * k) * 2 EXP j`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `p = 2 EXP (8 * k)` THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN
  SUBGOAL_THEN `(lo + p * val(b:byte) + (p * 256) * hi) DIV p =
                val b + 256 * hi`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `lo:num` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `256 * hi = 2 EXP j * (2 EXP (8 - j) * hi)` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_ASSOC; GSYM EXP_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `j < 8 ==> j + 8 - j = 8`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ]);;

let S2N_ERGR_ODD_BIT = prove
 (`!(b:byte) hi j.
     j < 8
     ==> (ODD(val b DIV 2 EXP j + 2 EXP (8 - j) * hi) <=> bit j b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIT_VAL; ODD_ADD; ODD_MULT; ODD_EXP] THEN
  ASM_SIMP_TAC[ARITH_RULE `j < 8 ==> ~(8 - j = 0)`] THEN
  REWRITE_TAC[ARITH]);;

let S2N_ERGR_RECEIVED = prove
 (`!lo (b:byte) hi id.
     lo < 2 EXP (8 * (id DIV 8))
     ==> (ODD((lo + 2 EXP (8 * (id DIV 8)) * val b +
               2 EXP (8 * (id DIV 8 + 1)) * hi) DIV 2 EXP id) <=>
          bit (id MOD 8) b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_ERGR_SPLIT] THEN
  MATCH_MP_TAC S2N_ERGR_ODD_BIT THEN
  REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC);;

let S2N_ERGR_MARK = prove
 (`!lo (b:byte) hi id.
     lo < 2 EXP (8 * (id DIV 8))
     ==> lo +
         2 EXP (8 * (id DIV 8)) * val(word_or b (word(2 EXP (id MOD 8)))) +
         2 EXP (8 * (id DIV 8 + 1)) * hi =
         s2n_extension_send_mark_gcc13_O2
          (lo + 2 EXP (8 * (id DIV 8)) * val b +
           2 EXP (8 * (id DIV 8 + 1)) * hi) id`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_mark_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_ERGR_RECEIVED] THEN
  SUBGOAL_THEN `id MOD 8 < 8` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_ERGR_VAL_OR_POW2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 EXP id = 2 EXP (8 * (id DIV 8)) * 2 EXP (id MOD 8)`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The ids of the extensions (as in s2n_extension_send_proof.ml): at most    *)
(* 21, and below 21 just for the supported types; those of the three         *)
(* supported types of 60 or more; the comparisons of the IANA value with 59  *)
(* and with the entries of the table, of the id with 21 and of the versions. *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGR_INDEX_BOUND = prove
 (`!(t:int16) l. s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; LT_REFL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LT_0; LT_SUC]);;

let S2N_ERGR_INDEX_LE = prove
 (`!(t:int16) l. s2n_extension_index_gcc13_O2 t l <= LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; LE_REFL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_0; LE_SUC]);;

let S2N_ERGR_ID_LT = prove
 (`!t. s2n_extension_id_gcc13_O2 t < 21 <=>
       MEM t s2n_supported_extensions_gcc13_O2`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(ISPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_ERGR_INDEX_BOUND) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_ERGR_ID_LE = prove
 (`!t. s2n_extension_id_gcc13_O2 t <= 21`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(ISPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_ERGR_INDEX_LE) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_ERGR_ID_21 = prove
 (`!t. s2n_extension_id_gcc13_O2 t = 21 <=>
       ~MEM t s2n_supported_extensions_gcc13_O2`,
  GEN_TAC THEN REWRITE_TAC[GSYM S2N_ERGR_ID_LT] THEN
  MP_TAC(SPEC `t:int16` S2N_ERGR_ID_LE) THEN ARITH_TAC);;

let S2N_ERGR_IDS_LARGE = prove
 (`s2n_extension_id_gcc13_O2 (word 0xff01) = 0 /\
   s2n_extension_id_gcc13_O2 (word 0xfe01) = 1 /\
   s2n_extension_id_gcc13_O2 (word 0x3374) = 19`,
  REWRITE_TAC[s2n_extension_id_gcc13_O2; s2n_supported_extensions_gcc13_O2;
              s2n_extension_index_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_ERGR_HI59 = prove
 (`!w:int32.
     (&(val w) - &59:int = &(val(word_sub w (word 59))) /\
      ~(val(word_sub w (word 59)) = 0)) <=> 59 < val w`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32; VAL_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD] THEN ASM_ARITH_TAC);;

let S2N_ERGR_VAL16 = prove
 (`!y:int16. val(word_zx y:int32) = val y`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_ERGR_VAL8 = prove
 (`!y:byte. val(word_zx y:int32) = val y`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_ERGR_EQ = prove
 (`!(y:int16) c.
     c < 65536
     ==> (val(word_sub (word c) (word_zx y):int32) = 0 <=> val y = c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  REWRITE_TAC[S2N_ERGR_VAL16; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `c MOD 2 EXP 32 = c` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC]);;

let S2N_ERGR_NE = prove
 (`!n c. c < 60 /\ ~(n < 60) ==> ~(n = c)`,
  ARITH_TAC);;

let S2N_ERGR_WEQ = prove
 (`!(y:int16) c.
     c < 65536
     ==> ((y = word c <=> val y = c) /\ (word c = y <=> val y = c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC);;

let S2N_ERGR_BYTE_ZX = prove
 (`!n. n < 256 ==> word_zx(word_zx(word n:byte):int32):int64 = word n /\
                   (word n:byte = word 21 <=> n = 21)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `n < 2 EXP 8 /\ n MOD 2 EXP 8 < 2 EXP 32` STRIP_ASSUME_TAC
  THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC LTE_TRANS `2 EXP 8` THEN REWRITE_TAC[MOD_LT_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT];
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
    ASM_SIMP_TAC[MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let S2N_ERGR_ID21 = prove
 (`!n. n < 22
       ==> (val(word_sub (word_zx (word n:int64):int32) (word 21)) = 0 <=>
            n = 21)`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV));;

let S2N_ERGR_SX = prove
 (`!y:int16. word_sx(word_zx y:int32):int64 = word_zx y`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_ERGR_TABLE_ADDR = prove
 (`!pc (iana:int16).
     word_add (word_add (word pc) (word data_s2n_extension_ianas_to_ids))
      (word_sx (word_zx (word_zx (word_zx iana:int32):int64):int32):int64) =
     word(pc + data_s2n_extension_ianas_to_ids + val iana)`,
  REPEAT GEN_TAC THEN
  CONV_TAC(LAND_CONV S2N_ERGR_ZX_CONV) THEN
  REWRITE_TAC[S2N_ERGR_SX] THEN
  REWRITE_TAC[word_zx; GSYM WORD_ADD; ADD_ASSOC]);;

let S2N_ERGR_VERSION_CONV =
  S2N_ERGR_ZX_CONV THENC
  REWRITE_CONV[S2N_WORD_HI_LEMMA; S2N_ERGR_VAL8;
               S2N_ERGR_VAL16];;

(* ------------------------------------------------------------------------- *)
(* The table rodata_s2n_supported_extensions of the image and the search     *)
(* loop, for IANA values of 60 or more (as in s2n_extension_send_proof.ml).  *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGR_BYTES16 = prove
 (`!(a:int64) n N k s.
     read (memory :> bytes(a,n)) s = N /\ k + 2 <= n
     ==> read (memory :> bytes16 (word_add a (word k))) s =
         word((N DIV 2 EXP (8 * k)) MOD 2 EXP 16)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes16; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 16 = 2 EXP (8 * 2)`; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k + 2 <= n ==> MIN (n - k) 2 = 2`]);;

let S2N_ERGR_ENTRIES =
  let chunk = "rodata_s2n_supported_extensions" in
  let base = layout chunk in
  let th1 = REWRITE_RULE
   [s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk; bytes_loaded;
    READ_BYTELIST_EQ_BYTES]
   (SPEC_ALL(S2N_TLS_GCC13_O2_DATA_RULE chunk)) in
  let th2 = UNDISCH(CONV_RULE (RAND_CONV
   (DEPTH_CONV LENGTH_CONV THENC REWRITE_CONV[] THENC
    REWRITE_CONV[num_of_bytelist] THENC DEPTH_CONV WORD_NUM_RED_CONV THENC
    NUM_REDUCE_CONV)) th1) in
  let n = snd(dest_pair(rand(rand(rand(rator(lhand(concl th2))))))) in
  let addr_conv t =
    if is_comb t &&
       (try fst(dest_const(fst(strip_comb t))) = "word_add"
        with Failure _ -> false)
    then (REWRITE_CONV[GSYM WORD_ADD; GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV) t
    else failwith "addr_conv" in
  let entry i =
    let th3 = SPECL [mk_comb(`word:num->int64`,
                       mk_binop `(+):num->num->num` `pc:num`
                        (mk_small_numeral base));
                     n; rand(concl th2); mk_small_numeral(2 * i);
                     `s:armstate`]
                    S2N_ERGR_BYTES16 in
    let th4 = MP th3 (CONJ th2 (EQT_ELIM(NUM_REDUCE_CONV
                (rand(lhand(concl th3)))))) in
    CONV_RULE (RAND_CONV(RAND_CONV NUM_REDUCE_CONV) THENC
               LAND_CONV(ONCE_DEPTH_CONV addr_conv)) th4 in
  let k = dest_small_numeral n / 2 in
  GEN_ALL(DISCH_ALL(end_itlist CONJ (map entry (0--(k - 1)))));;

let s2n_ergr_entries =
  map (dest_small_numeral o rand)
      (dest_list(rhs(concl s2n_supported_extensions_gcc13_O2)));;

let S2N_ERGR_SMALL f =
  let ytm = `val(iana:int16)` in
  let bound = mk_neg(mk_binop `(<):num->num->bool` ytm `60`) in
  let small = filter (fun c -> c < 60) s2n_ergr_entries in
  FIRST_ASSUM(fun bth ->
    if concl bth = bound then
      f (map (fun c ->
           let ctm = mk_small_numeral c in
           MP (SPECL [ytm; ctm] S2N_ERGR_NE)
              (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                       (mk_binop `(<):num->num->bool` ctm `60`))) bth))
         small)
    else NO_TAC);;

let S2N_ERGR_COND_CONV =
  SIMP_CONV[S2N_ERGR_ZX_GEN; WORD_ZX_TRIVIAL;
            S2N_ERGR_EQ;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_ERGR_LOOP_PC_TAC =
  let ytm = `val(iana:int16)` in
  let is_case t =
    (is_eq t && lhand t = ytm) ||
    (is_neg t && is_eq(dest_neg t) && lhand(dest_neg t) = ytm) in
  S2N_ERGR_SMALL (fun ths ->
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let cases = filter (is_case o concl) (map snd asl) in
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = pct then
          ASSUME_TAC(CONV_RULE(RAND_CONV
           (S2N_ERGR_COND_CONV THENC
            REWRITE_CONV (ths @ cases))) th)
        else failwith "the PC")));;

(* The steps from the comparison with the entry i at step k = k0 + 6 i (the  *)
(* LDRH of the entry): found_tac i after the test of the response flag when  *)
(* found, notfound_tac at the error report after the last entry              *)

let S2N_ERGR_LOOP_TAC ex k0 found_tac notfound_tac =
  let ytm = `val(iana:int16)`
  and entries = s2n_ergr_entries in
  let last = length entries - 1
  and branch = S2N_ERGR_LOOP_PC_TAC in
  let rec loop i =
    let k = k0 + 6 * i and c = el i entries in
    let found =
      ARM_STEPS_TAC ex ((k + 3)--(k + 5)) THEN found_tac i
    and next =
      ARM_STEPS_TAC ex ((k + 3)--(k + 5)) THEN
      (if i = last then notfound_tac else loop (i + 1)) in
    ARM_STEPS_TAC ex [k; k + 1; k + 2] THEN
    (if c < 60 then branch THEN next
     else ASM_CASES_TAC (mk_eq(ytm,mk_small_numeral c)) THEN
          branch THENL [found; next]) in
  loop 0;;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers: steps relative to the current state, the              *)
(* conversion of the condition of the PC, the W0 results.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGR_STATE_NUM (asl,w) =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "S2N_ERGR_STATE_NUM";;

let S2N_ERGR_STEPS_TAC n =
  W(fun g -> let k = S2N_ERGR_STATE_NUM g in
             ARM_STEPS_TAC S2N_ERGR_EXEC
              ((k + 1)--(k + n)));;

let S2N_ERGR_NEXT_TAC f =
  W(fun g -> f (S2N_ERGR_STATE_NUM g + 1));;

let S2N_ERGR_PC_CONV_TAC conv =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct
      then ASSUME_TAC(CONV_RULE(RAND_CONV conv) th)
      else failwith "PC"));;

let S2N_ERGR_PC_BIT_TAC =
  S2N_ERGR_PC_CONV_TAC
   (REWRITE_CONV[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
                 DIMINDEX_64; ARITH]);;

let S2N_ERGR_W0_TAC =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `W0`)) (concl th)
    then REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] th
    else th);;

let S2N_ERGR_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_ERGR_CS =
  S2N_CALCULATE_STACKTRACE_TAC S2N_ERGR_EXEC;;

let S2N_ERGR_RUN_TAC =
  S2N_RUN_TAC (S2N_ERGR_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> S2N_ERGR_CS [`pc:num`; `read X30 s`] k)]);;

(* ------------------------------------------------------------------------- *)
(* The bitmap at conn + base (3 bytes) for the byte j = id DIV 8: its 3      *)
(* bytes at the state s as the bytes below j (lo), the byte j (bb) and those *)
(* above (hi); and the 3 bytes at the end from the same parts.               *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGR_BM_PRE_TAC base j s =
  let n = mk_small_numeral in
  let jtm = n j in
  let a = mk_comb(`word_add (conn:int64)`,
                  mk_comb(`word:num->int64`,n base))
  and cadd k = mk_comb(`word_add (conn:int64)`,
                       mk_comb(`word:num->int64`,n k)) in
  let rdb t = list_mk_comb(`read:(armstate,num)component->armstate->num`,
                [mk_comb(`(:>) memory:(int64->byte,num)component->
                                      (armstate,num)component`,
                         mk_comb(`bytes:int64#num->
                                  (int64->byte,num)component`, t)); s])
  and rd8 t = list_mk_comb(`read:(armstate,byte)component->armstate->byte`,
                [mk_comb(`(:>) memory:(int64->byte,byte)component->
                                      (armstate,byte)component`,
                         mk_comb(`bytes8:int64->
                                  (int64->byte,byte)component`, t)); s]) in
  FIRST_ASSUM(fun th -> if concl th = mk_eq(`id DIV 8`, jtm)
     then RULE_ASSUM_TAC(fun th' -> if th' = th then th'
                                    else REWRITE_RULE[th] th')
     else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  MP_TAC(SPECL [a; jtm; s] S2N_ERGR_BYTES3) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV NUM_RED_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o
    CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ABBREV_TAC(mk_eq(`lo:num`, rdb(mk_pair(a,jtm)))) THEN
  ABBREV_TAC(mk_eq(`bb:byte`, rd8(cadd(base + j)))) THEN
  ABBREV_TAC(mk_eq(`hi:num`, rdb(mk_pair(cadd(base + j + 1),n(2 - j))))) THEN
  SUBGOAL_THEN (subst [jtm,`j:num`] `lo < 2 EXP (8 * j)`) ASSUME_TAC THENL
   [EXPAND_TAC "lo" THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND];
    ALL_TAC];;

let S2N_ERGR_BM_FINAL_TAC base j =
  let n = mk_small_numeral in
  let a = mk_comb(`word_add (conn:int64)`,
                  mk_comb(`word:num->int64`,n base)) in
  W(fun (asl,w) ->
    let tm = find_term (fun t -> match t with
        Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const("bytes",_),bn))),Var(_,_)) ->
          fst(dest_pair bn) = a && snd(dest_pair bn) = `3`
      | _ -> false) w in
    let s = rand tm in
    MP_TAC(SPECL [a; n j; s] S2N_ERGR_BYTES3) THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV NUM_RED_CONV)) THEN
    DISCH_THEN(SUBST1_TAC o
      CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `id MOD 8 < 8` ASSUME_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_ERGR_NEWBYTE] THEN
    MP_TAC(SPECL [`lo:num`; `bb:byte`; `hi:num`; `id:num`]
                 S2N_ERGR_MARK) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The call of the callback, from 0x45490 (with the id in x19, the           *)
(* pointers in x1, x2, x20 and x21, and the saved registers in the           *)
(* frame) to the return of s2n_extension_recv, for the bitmap at             *)
(* conn + k (the responses received for a response, the requests             *)
(* received otherwise) with bits bm: the generalized contract of             *)
(* the callback, then the outcome.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGR_CALL_STMT =
 `!ext conn stuffer resp recvf cc k bm d (R:num->num->num->bool)
   (E:num->num->num->bool) bdata bsize rc wc hwm fl id h blocks cont mka pc
   stackpointer
   tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions align
   (heap_repr:H->armstate->bool) live alloc free ra x19 x20 x21 x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65584 <= val stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_extension_recv_recv_gcontract_gcc13_O2 recvf 65536 pc tga mmf msf
      tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live conn cc d
      R E /\
     id < 21 /\ k = (if bit 0 resp then 86 else 83) /\
     ~(ext = word 0) /\ ~(recvf = word 0) /\ ~(conn = word 0) /\
     ~(stuffer = word 0) /\ ~(bdata = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val bdata + val bsize < 2 EXP 64 /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65584),65584;
       ext,40; conn,s2n_connection_size; stuffer,40; bdata,val bsize]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65584),65584))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; ext,40; conn,s2n_connection_size;
       stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       ext,40; conn,s2n_connection_size; stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size; stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40] /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x45490) /\
               read SP s = word_sub stackpointer (word 48) /\
               read X1 s = stuffer /\ read X2 s = recvf /\
               read X19 s = word id /\ read X20 s = ext /\
               read X21 s = conn /\
               read (memory :> bytes64(word_sub stackpointer (word 48))) s =
               x29 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 48)) (word 8))) s = ra /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 48)) (word 16))) s = x19 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 48)) (word 24))) s = x20 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 48)) (word 32))) s = x21 /\
               read (memory :> bytes8(word_add ext (word 2))) s = resp /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes(word_add conn (word k),3)) s = bm /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = d /\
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
          (\s. read PC s = ra /\ read SP s = stackpointer /\
               read X19 s = x19 /\ read X20 s = x20 /\ read X21 s = x21 /\
               read X29 s = x29 /\ read X30 s = ra /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b blocks ==> MEM b (live h'))) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     ko m' = ko mka /\
                     (read X0 s = word 0 /\
                      (?c'. R mka c' m' /\ s2n_erg_same_gcc13_O2 cc c' /\
                            read (memory :> bytes(conn,s2n_connection_size))
                                 s = s2n_elp_put_gcc13_O2 c' k 3
                                      (s2n_extension_send_mark_gcc13_O2 bm
                                        id)) \/
                      read X0 s = word 0xffffffff /\
                      (?e. read (memory :> bytes32
                                 (word_add tlsb (word tls_s2n_errno))) s =
                           word e /\ E mka e m'))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65584),
                                      65584);
                      memory :> bytes(conn,80);
                      memory :> bytes(word_add conn (word 83),2725);
                      memory :> bytes(word_add conn (word 3512),768);
                      memory :> bytes(word_add stuffer (word 24),13);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* the stack pointer minus the frame of 48 bytes of the function             *)

let S2N_ERGR_SP48 = prove
 (`!sp:int64. 65584 <= val sp ==> 65536 <= val(word_sub sp (word 48):int64)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(word 48:int64) = 48` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;


let S2N_ERGR_CALL_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`ext:int64`; `conn:int64`; `stuffer:int64`;
    `resp:byte`; `recvf:int64`; `cc:num`; `k:num`; `bm:num`;
    `d:byte list`; `R:num->num->num->bool`; `E:num->num->num->bool`;
    `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `id:num`; `h:H`; `blocks:(int64#num)list`; `cont:int64#num->num`;
    `mka:num`; `pc:num`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
    `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ra:int64`; `x19:int64`;
    `x20:int64`; `x21:int64`; `x29:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let isg t = can (find_term (fun x -> match x with
        Const("s2n_extension_recv_recv_gcontract_gcc13_O2",_) -> true
      | _ -> false)) (concl t) in
    let gs = filter isg ths and rest = filter (not o isg) ths in
    MAP_EVERY ASSUME_TAC rest THEN
    MAP_EVERY (fun t -> LABEL_TAC "recv"
      (REWRITE_RULE[s2n_extension_recv_recv_gcontract_gcc13_O2] t)) gs) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC);;

let S2N_ERGR_PRE_FACTS_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word 80),9)) s0 =
    s2n_elp_bytes_gcc13_O2 cc 80 9` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `80`; `9`;
                   `s0:armstate`] S2N_ERGA_READ_BYTES) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ARITH_TAC]; ALL_TAC]
      THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word 2808),704)) s0 =
    s2n_elp_bytes_gcc13_O2 cc 2808 704` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `2808`; `704`;
                   `s0:armstate`] S2N_ERGA_READ_BYTES) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ARITH_TAC]; ALL_TAC]
      THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC];;

(* After the callback succeeded (state s3, the connection bytes c'): the     *)
(* bitmaps and the table are those of cc, and the parts of c' around the     *)
(* bitmap at k                                                               *)

let S2N_ERGR_POST_FACTS_TAC k =
  let kt = mk_small_numeral k
  and k3 = mk_small_numeral (k + 3)
  and rest = mk_small_numeral (4280 - (k + 3)) in
  let piece a m =
    MP_TAC(ISPECL [`conn:int64`; `4280`; `c':num`; a; m; `s3:armstate`]
                  S2N_ERGA_READ_BYTES) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ARITH_TAC]; ALL_TAC] in
  let f1 = parse_term (Printf.sprintf
    "read (memory :> bytes(conn:int64,%d)) (s3:armstate) =
     s2n_elp_bytes_gcc13_O2 c' 0 %d" k k)
  and f3 = parse_term (Printf.sprintf
    "read (memory :> bytes(word_add (conn:int64) (word %d),%d))
          (s3:armstate) = s2n_elp_bytes_gcc13_O2 c' %d %d"
    (k + 3) (4280 - (k + 3)) (k + 3) (4280 - (k + 3))) in
  SUBGOAL_THEN `s2n_erg_same_gcc13_O2 cc c'` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_erg_same_gcc13_O2] THEN CONJ_TAC THENL
     [piece `80` `9` THEN
      FIRST_ASSUM(fun th ->
        if concl th = `read (memory :> bytes(word_add conn (word 80),9)) s3 =
                       s2n_elp_bytes_gcc13_O2 cc 80 9`
        then DISCH_THEN(fun th2 -> ACCEPT_TAC(TRANS (SYM th2) th))
        else NO_TAC);
      piece `2808` `704` THEN
      FIRST_ASSUM(fun th ->
        if concl th = `read (memory :> bytes(word_add conn (word 2808),704))
                        s3 = s2n_elp_bytes_gcc13_O2 cc 2808 704`
        then DISCH_THEN(fun th2 -> ACCEPT_TAC(TRANS (SYM th2) th))
        else NO_TAC)];
    ALL_TAC] THEN
  SUBGOAL_THEN `c' < 2 EXP (8 * 4280)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `4280`; `c':num`; `s3:armstate`]
                  S2N_ERGA_READ_BOUND) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN f1 ASSUME_TAC THENL
   [piece `0` kt THEN REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN f3 ASSUME_TAC THENL
   [piece k3 rest THEN DISCH_THEN ACCEPT_TAC; ALL_TAC];;

let S2N_ERGR_GHOST_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(hd(conjuncts w))) in
    let hths = filter (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s') -> s' = s | _ -> false) asl in
    (match hths with
       (_,hth)::_ ->
         let hv = rand(rator(concl hth)) in
         SUBGOAL_THEN (subst [s,`s:armstate`]
           `?h'. (heap_repr:H->armstate->bool) h' (s:armstate) /\
                 (!b. MEM b (blocks:(int64#num)list) ==>
                      MEM b ((live:H->(int64#num)list) h'))`)
         ASSUME_TAC THENL
          [EXISTS_TAC hv THEN ASM_REWRITE_TAC[] THEN
           TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN REWRITE_TAC[];
           ALL_TAC]
     | [] -> ALL_TAC)) THEN
  S2N_ERGA_GHOST_M_TAC THEN
  ASM_REWRITE_TAC[];;

let S2N_ERGR_AFINAL_TAC =
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
  S2N_ERGR_GHOST_POST_TAC THEN REWRITE_TAC[COND_ID];;

(* Normalize the facts about the registers after the computation of the      *)
(* bitmap index (only those with shifts, masks or extensions: a simplifier   *)
(* would evaluate the bound 2 EXP (8 * 4280) of the connection bytes)        *)

let S2N_ERGR_HAS_CONST names t =
  can (find_term (fun x -> match x with
        Const(n,_) -> mem n names | _ -> false)) t;;

let S2N_ERGR_NORM_TAC =
  RULE_ASSUM_TAC(fun th ->
    if S2N_ERGR_HAS_CONST ["word_zx"] (concl th) && is_eq(concl th) &&
       S2N_ERGR_HAS_CONST ["read"] (lhand(concl th))
    then (try CONV_RULE(RAND_CONV S2N_ERGR_ZX_CONV) th with Failure _ -> th)
    else th) THEN
  FIRST_ASSUM(fun th -> if concl th = `id < 21` then
     RULE_ASSUM_TAC(fun th' ->
       if S2N_ERGR_HAS_CONST ["word_ushr"; "word_jshl"; "word_subword";
                              "word_and"] (concl th')
       then REWRITE_RULE[MATCH_MP S2N_ERGR_INDEX th] th' else th')
   else NO_TAC);;

(* The end of the success path for the bitmap at base, with the byte j       *)
(* decomposed: the connection bytes are those of c' with the 3 bytes of the  *)
(* bitmap replaced (the splice of the bytes below, at and above the bitmap)  *)

let S2N_ERGR_BM_END_TAC base j =
  let bt = mk_small_numeral base in
  let rw = [ARITH_RULE(mk_eq(mk_binop `(+):num->num->num` bt `3`,
                             mk_small_numeral(base + 3)));
            ARITH_RULE(mk_eq(mk_binop `(-):num->num->num` `4280`
                               (mk_small_numeral(base + 3)),
                             mk_small_numeral(4280 - (base + 3))))] in
  W(fun (asl,w) ->
    let rd = find_term (fun t -> match t with
        Comb(Comb(Const("read",_),c),Var(_,_)) ->
          c = `memory :> bytes(conn:int64,4280)`
      | _ -> false) w in
    let s = rand rd in
    let put = find_term (fun t -> match t with
        Comb(Comb(Comb(Comb(Const("s2n_elp_put_gcc13_O2",_),_),_),_),_) ->
          true
      | _ -> false) w in
    let v = rand put in
    let mid = mk_eq(mk_comb(mk_comb(`read:(armstate,num)component->
                                       armstate->num`,
                  mk_comb(`(:>) memory:(int64->byte,num)component->
                                       (armstate,num)component`,
                    mk_comb(`bytes:int64#num->(int64->byte,num)component`,
                      mk_pair(mk_comb(`word_add (conn:int64)`,
                                      mk_comb(`word:num->int64`,bt)),`3`)))),
                  s),v) in
    let sp = REWRITE_RULE rw
      (ISPECL [`conn:int64`; `4280`; `c':num`; bt; `3`; v; s]
              S2N_ERGA_SPLICE) in
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    DISJ1_TAC THEN EXISTS_TAC `c':num` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN mid ASSUME_TAC THENL
     [S2N_ERGR_BM_FINAL_TAC base j; ALL_TAC] THEN
    MP_TAC sp THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        CONV_TAC NUM_REDUCE_CONV;
        MP_TAC(ISPECL [mk_comb(`word_add (conn:int64)`,
                               mk_comb(`word:num->int64`,bt));
                       `3`; v; s] S2N_ERGA_READ_BOUND) THEN
        FIRST_ASSUM(fun th -> if concl th = mid then
          DISCH_THEN(fun bth -> ACCEPT_TAC(MP bth th)) else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC]);;

let S2N_ERGR_CALLBACK_CALL =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_ERGR_SP48 o
    check (fun th -> concl th = `65584 <= val(stackpointer:int64)`)) THEN
  REMOVE_THEN "recv" (fun th ->
    S2N_ERGA_SUB_TAC (S2N_ERGR_EXEC, th)
     [`stuffer:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
      `hwm:int32`; `fl:byte`; `h:H`; `blocks:(int64#num)list`;
      `cont:int64#num->num`; `mka:num`; `read X30 s`; `read SP s`] 3);;

let S2N_ERGR_BM_CASE_TAC base j =
  S2N_ERGR_BM_PRE_TAC base j `s12:armstate` THEN
  S2N_RUN_TAC (S2N_ERGR_EXEC,[]) THEN
  S2N_ERGR_AFINAL_TAC THEN S2N_ERGR_BM_END_TAC base j;;

let S2N_ERGR_CALL_OK_TAC base =
  let ex = S2N_ERGR_EXEC in
  S2N_ERGR_POST_FACTS_TAC base THEN S2N_ERGR_W0_TAC THEN
  ARM_STEPS_TAC ex (4--10) THEN ARM_STEPS_TAC ex [11] THEN
  S2N_ERGR_PC_BIT_TAC THEN S2N_PC_TAC[] THEN ARM_STEPS_TAC ex [12] THEN
  S2N_ERGR_NORM_TAC THEN
  SUBGOAL_THEN `id DIV 8 = 0 \/ id DIV 8 = 1 \/ id DIV 8 = 2` MP_TAC THENL
   [UNDISCH_TAC `id < 21` THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [S2N_ERGR_BM_CASE_TAC base 0; S2N_ERGR_BM_CASE_TAC base 1;
    S2N_ERGR_BM_CASE_TAC base 2];;

let S2N_ERGR_CALL_FAIL_TAC =
  S2N_ERGR_W0_TAC THEN S2N_RUN_TAC (S2N_ERGR_EXEC,[]) THEN
  S2N_ERGR_AFINAL_TAC THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC WORD_RULE;
    DISJ2_TAC THEN
    FIRST_ASSUM(fun th ->
      let h,args = strip_comb(concl th) in
      if h = `E:num->num->num->bool` && length args = 3
      then EXISTS_TAC (el 1 args) else NO_TAC) THEN
    ASM_REWRITE_TAC[]];;

let S2N_ERGR_CALL = prove
 (S2N_ERGR_CALL_STMT,
  S2N_ERGR_CALL_SETUP_TAC THEN
  ASM_CASES_TAC `bit 0 (resp:byte)` THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = `k:num`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_ERGA_SNAP0_TAC THEN
  S2N_ERGR_PRE_FACTS_TAC THEN ARM_STEPS_TAC S2N_ERGR_EXEC (1--2) THEN
  S2N_ERGR_CALLBACK_CALL THENL
   [S2N_ERGR_CALL_OK_TAC 86; S2N_ERGR_CALL_FAIL_TAC;
    S2N_ERGR_CALL_OK_TAC 83; S2N_ERGR_CALL_FAIL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main proof: the end of the paths without the callback, the            *)
(* call of the lemma, and the tactics of the narrow proof.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGR_AMAIN_FINISH_TAC =
  S2N_ERGR_AFINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_ERGR_MAIN_FINISH_TAC = S2N_ERGR_AMAIN_FINISH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The test of the request sent for a response, at 454f8: the 3 bytes snt of *)
(* the bitmap as the parts below, at and above the byte id DIV 8 (a load     *)
(* only, so with a symbolic id), and the bit of the byte as the bit id of    *)
(* snt.                                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGR_SNT_PRE_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(SPECL [`word_add conn (word 80):int64`; `id DIV 8`; s]
                 S2N_ERGR_BYTES3) THEN
    ANTS_TAC THENL [UNDISCH_TAC `id < 21` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    ABBREV_TAC (mk_eq(`rlo:num`, subst[s,`s:armstate`]
      `read (memory :> bytes(word_add conn (word 80),id DIV 8)) s`)) THEN
    ABBREV_TAC (mk_eq(`rb:byte`, subst[s,`s:armstate`]
      `read (memory :> bytes8(word_add (word_add conn (word 80))
                                       (word(id DIV 8)))) s`)) THEN
    ABBREV_TAC (mk_eq(`rhi:num`, subst[s,`s:armstate`]
      `read (memory :> bytes(word_add (word_add conn (word 80))
                                      (word(id DIV 8 + 1)),2 - id DIV 8)) s`))
    THEN
    SUBGOAL_THEN (subst[s,`s:armstate`]
      `read (memory :> bytes8(word_add conn (word(id DIV 8 + 80)))) s = rb`)
    ASSUME_TAC THENL
     [EXPAND_TAC "rb" THEN
      REWRITE_TAC[WORD_RULE
       `word_add (word_add conn (word 80)) (word k):int64 =
        word_add conn (word(k + 80))`];
      ALL_TAC] THEN
    SUBGOAL_THEN `rlo < 2 EXP (8 * id DIV 8)` ASSUME_TAC THENL
     [EXPAND_TAC "rlo" THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]; ALL_TAC]);;

let S2N_ERGR_SNT_PC_TAC =
  SUBGOAL_THEN `id MOD 8 < 8` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `snt:num` &&
                           not(can (find_term ((=) `memory`)) (concl th)) then
    FIRST_ASSUM(fun bth -> if concl bth = `rlo < 2 EXP (8 * id DIV 8)` then
      let rth = MP (SPECL [`rlo:num`; `rb:byte`; `rhi:num`; `id:num`]
                          S2N_ERGR_RECEIVED) bth in
      let rth' = REWRITE_RULE[th] rth in
      S2N_ERGR_PC_CONV_TAC
       (REWRITE_CONV[MATCH_MP S2N_ERGR_RBIT
                       (ASSUME `id MOD 8 < 8`);
                     GSYM rth'])
    else NO_TAC) else NO_TAC);;

let S2N_ERGR_SENT_TAC =
  S2N_PC_TAC[] THEN S2N_ERGR_STEPS_TAC 3 THEN
  FIRST_ASSUM(fun th -> if concl th = `id < 21` then
     RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_ERGR_INDEX th])
     else NO_TAC) THEN
  S2N_ERGR_SNT_PRE_TAC THEN
  S2N_ERGR_STEPS_TAC 3 THEN S2N_ERGR_SNT_PC_TAC THEN
  ASM_CASES_TAC `ODD(snt DIV 2 EXP id)` THENL
   [S2N_PC_TAC[];
    S2N_PC_TAC[] THEN S2N_ERGR_RUN_TAC THEN
    S2N_ERGR_MAIN_FINISH_TAC];;

let S2N_ERGR_CALL1_TAC n =
  W(fun (asl,w) ->
    let resp = exists (fun (_,th) -> concl th = `bit 0 (resp:byte)`) asl in
    let k = if resp then `86` else `83`
    and bm = if resp then `rsp:num` else `rcv:num` in
    S2N_ERGA_SUB_TAC (S2N_ERGR_EXEC, S2N_ERGR_CALL)
     [`ext:int64`; `conn:int64`; `stuffer:int64`; `resp:byte`;
      `recvf:int64`; `cc:num`; k; bm; `d:byte list`;
      `R:num->num->num->bool`; `E:num->num->num->bool`; `bdata:int64`;
      `bsize:int32`; `rc:int32`; `wc:int32`;
      `hwm:int32`; `fl:byte`; `id:num`; `h:H`; `blocks:(int64#num)list`;
      `cont:int64#num->num`; `mka:num`; `pc:num`; `stackpointer:int64`;
      `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`;
      `ka:int64`; `kl:num`; `ko:num->K`; `regions:(int64#num)list`;
      `align:num`; `heap_repr:H->armstate->bool`;
      `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `returnaddress:int64`; `x19_init:int64`;
      `x20_init:int64`; `x21_init:int64`; `x29_init:int64`] n);;

let S2N_ERGR_CALL_END_TAC =
  S2N_ERGR_AFINAL_TAC THEN
  FIRST [DISJ1_TAC THEN EXISTS_TAC `c':num` THEN ASM_REWRITE_TAC[] THEN
         NO_TAC;
         DISJ2_TAC THEN
         FIRST_ASSUM(fun th ->
           let h,args = strip_comb(concl th) in
           if h = `E:num->num->num->bool` && length args = 3
           then EXISTS_TAC (el 1 args) else NO_TAC) THEN
         ASM_REWRITE_TAC[] THEN NO_TAC];;

let S2N_ERGR_CALL_TAC =
  S2N_ERGR_NEXT_TAC(fun n -> S2N_ERGR_CALL1_TAC n) THEN
  S2N_ERGR_CALL_END_TAC;;

let S2N_ERGR_VERSION_TAC =
  S2N_ERGR_RUN_TAC THEN
  S2N_ERGR_PC_CONV_TAC S2N_ERGR_VERSION_CONV THEN
  ASM_CASES_TAC `val(av:byte) < val(minv:int16)` THENL
   [S2N_PC_TAC[] THEN S2N_ERGR_RUN_TAC THEN
    S2N_ERGR_MAIN_FINISH_TAC;
    S2N_PC_TAC[] THEN S2N_ERGR_CALL_TAC];;

(* From the test of the response flag (with the id in x19) to the end        *)

let S2N_ERGR_TAIL_TAC =
  S2N_ERGR_PC_BIT_TAC THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_ERGR_ID_LT]; ALL_TAC] THEN
  ABBREV_TAC `id = s2n_extension_id_gcc13_O2 iana` THEN
  ASM_CASES_TAC `bit 0 (resp:byte)` THENL
   [S2N_ERGR_SENT_TAC; S2N_PC_TAC[]] THEN
  S2N_ERGR_VERSION_TAC;;

(* ------------------------------------------------------------------------- *)
(* The computation of the id: from the table in the writable data for an     *)
(* IANA value below 60 (with the error for the id 21 of an unsupported       *)
(* type), or by the search loop (with x19 rewritten to the id of the entry   *)
(* found, and the error when none is).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGR_TABLE_TAC =
  S2N_PC_TAC[] THEN S2N_ERGR_STEPS_TAC 2 THEN S2N_ADRP_TAC THEN
  S2N_ERGR_STEPS_TAC 1 THEN
  FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term ((=) `s2n_extension_id_gcc13_O2`)) (concl th)
      then FIRST_ASSUM(fun bth ->
             if concl bth = `val(iana:int16) < 60`
             then ASSUME_TAC(REWRITE_RULE[GSYM S2N_ERGR_TABLE_ADDR;
                                          WORD_VAL]
                   (MP (SPEC `val(iana:int16)` th) bth))
             else NO_TAC)
      else failwith "the table") THEN
  S2N_ERGR_STEPS_TAC 1 THEN
  MP_TAC(SPEC `iana:int16` S2N_ERGR_ID_LE) THEN DISCH_TAC THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 256 /\
                s2n_extension_id_gcc13_O2 iana < 22`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_extension_id_gcc13_O2 iana <= 21` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_extension_id_gcc13_O2 iana < 256` then
      RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_ERGR_BYTE_ZX th])
    else NO_TAC) THEN
  S2N_ERGR_STEPS_TAC 2 THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_extension_id_gcc13_O2 iana < 22` then
      S2N_ERGR_PC_CONV_TAC
       (REWRITE_CONV[MATCH_MP S2N_ERGR_ID21 th;
                     S2N_ERGR_ID_21])
    else NO_TAC) THEN
  ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THENL
   [S2N_PC_TAC[] THEN S2N_ERGR_STEPS_TAC 2 THEN
    S2N_ERGR_TAIL_TAC;
    S2N_PC_TAC[] THEN S2N_ERGR_RUN_TAC THEN
    S2N_ERGR_MAIN_FINISH_TAC];;

let S2N_ERGR_X19_TAC c =
  W(fun (asl,w) ->
    let s = rand w in
    let x19 = mk_comb(`read X19:armstate->int64`, s) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = x19) asl) in
    let ctm = mk_small_numeral c in
    SUBGOAL_THEN (mk_eq(x19, `word(s2n_extension_id_gcc13_O2 iana):int64`))
    ASSUME_TAC THENL
     [REWRITE_TAC[th] THEN
      SUBGOAL_THEN (mk_eq(`iana:int16`, mk_comb(`word:num->int16`, ctm)))
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[S2N_ERGR_WEQ; ARITH]; ALL_TAC] THEN
      REWRITE_TAC[S2N_ERGR_IDS_LARGE] THEN
      CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    UNDISCH_THEN (concl th) (K ALL_TAC));;

let S2N_ERGR_FOUND_TAC i =
  let c = el i s2n_ergr_entries in
  SUBGOAL_THEN `MEM (iana:int16) s2n_supported_extensions_gcc13_O2`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM] THEN
    SIMP_TAC[S2N_ERGR_WEQ; ARITH] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_ERGR_X19_TAC c THEN
  S2N_ERGR_TAIL_TAC;;

let S2N_ERGR_NOTFOUND_TAC =
  SUBGOAL_THEN `~MEM (iana:int16) s2n_supported_extensions_gcc13_O2`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM; DE_MORGAN_THM] THEN
    SIMP_TAC[S2N_ERGR_WEQ; ARITH] THEN
    S2N_ERGR_SMALL ASM_REWRITE_TAC;
    ALL_TAC] THEN
  S2N_ERGR_RUN_TAC THEN S2N_ERGR_MAIN_FINISH_TAC;;

let S2N_ERGR_SEARCH_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ERGR_ENTRIES) THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_PC_TAC[] THEN
  S2N_ERGR_NEXT_TAC(fun k0 ->
    S2N_ERGR_LOOP_TAC S2N_ERGR_EXEC k0
     S2N_ERGR_FOUND_TAC S2N_ERGR_NOTFOUND_TAC);;

let S2N_ERGR_APRESERVE_TAC =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21`;;

let S2N_ERGR_MAIN_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`ext:int64`; `conn:int64`; `stuffer:int64`;
    `iana:int16`; `resp:byte`; `minv:int16`; `recvf:int64`; `cc:num`;
    `av:byte`; `snt:num`; `rcv:num`; `rsp:num`; `d:byte list`;
    `R:num->num->num->bool`; `E:num->num->num->bool`; `bdata:int64`;
    `bsize:int32`; `rc:int32`;
    `wc:int32`; `hwm:int32`; `fl:byte`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `mka:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`; `xl:num`;
    `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  MAP_EVERY (fun p ->
    SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,p),`0`))) ASSUME_TAC
    THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC])
   [`ext:int64`; `recvf:int64`; `conn:int64`];;

let S2N_ERGR_MAIN_TAC =
  S2N_ERGR_APRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ERGA_SNAP0_TAC THEN S2N_ERGR_RUN_TAC THEN
  S2N_ERGR_PC_CONV_TAC (S2N_ERGR_ZX_CONV THENC
     REWRITE_CONV[S2N_ERGR_HI59; S2N_ERGR_VAL16;
                  ARITH_RULE `59 < n <=> ~(n < 60)`]) THEN
  ASM_CASES_TAC `val(iana:int16) < 60` THENL
   [S2N_ERGR_TABLE_TAC; S2N_ERGR_SEARCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_ERGR_MAIN_SETUP_TAC THEN S2N_ERGR_MAIN_TAC);;
