(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Instances of the rules of alloc_inblock.ml: theorems for structures       *)
(* inside live blocks of the allocator, derived without simulation from the  *)
(* theorems of s2n_free and s2n_psk_wipe (see s2n_free_spec.ml and           *)
(* s2n_psk_wipe_spec.ml), to compare with the variants proved by hand        *)
(* (S2N_PW_FREE in s2n_psk_parameters_wipe_secrets_proof.ml and              *)
(* S2N_PSK_WIPE_BLOCK in s2n_psk_wipe_spec.ml):                              *)
(*                                                                           *)
(*  - S2N_IB_FREE_BLOCK: s2n_free for a blob at the offset off of a live     *)
(*    block (ad,an) of the list bl. The statement is that of S2N_PW_FREE     *)
(*    (with s2n_pw_fr and s2n_pw_clr expanded), with free_contract_ib in     *)
(*    place of free_contract. It is derived through the model with (ad,an)   *)
(*    carved out of the owned regions.                                       *)
(*                                                                           *)
(*  - S2N_IB_PSK_WIPE_BLOCK: s2n_psk_wipe for a psk at the offset off of a   *)
(*    live block, with free_contract_ib and otherwise the hypotheses and the *)
(*    precondition of S2N_PSK_WIPE_BLOCK. Its postcondition is weaker in two *)
(*    ways, both inherited from the statement of s2n_psk_wipe: the 32 bytes  *)
(*    of the psk in its frame range (8 to 160) between the blobs (at 56 and  *)
(*    96) are not known to be kept, since the frame of s2n_psk_wipe covers   *)
(*    them; and the live blocks after the frees are known only apart from    *)
(*    the block at ad, whose position in the list is lost in the carved      *)
(*    model (here the block is given by alloc_ib_splice).                    *)
(*                                                                           *)
(*  - S2N_IB_FREE_PIN: S2N_IB_FREE_BLOCK with the contracts unchanged        *)
(*    (free_contract), for a blob strictly inside its block (1 <= off and    *)
(*    off + 25 <= an) and a stack of sk + 112 bytes instead of sk + 80: the  *)
(*    theorem of s2n_free with its window enlarged by 32 bytes, more than    *)
(*    the 24 of the blob, in the model with only the blob carved out.        *)
(*                                                                           *)
(* Each theorem has the theorem of its function (assumed in the spec file,   *)
(* proved in the proof file) as its only hypothesis.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/alloc_inblock.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_wipe_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_free"; "s2n_psk_wipe"; "got_free"; "got_memset"; "got_tls_get_addr";
   "data_s_s2n_stack_traces_enabled"; "data_s2n_mem_free_cb";
   "data_initialized"; "libs2n_data"; "libs2n_data_size"; "libs2n_size";
   "libs2n_tls_size"; "s2n_psk_size"; "s2n_psk__early_secret";
   "s2n_psk__identity"; "s2n_psk__secret"];;

let () = assert
 (map layout ["libs2n_data"; "libs2n_data_size"; "s2n_psk_size"] =
  [1016080; 205832; 168]);;

(* ------------------------------------------------------------------------- *)
(* Helpers: the fields of a blob from its 24 bytes, a blob's 24 bytes at an  *)
(* offset of a block, the blobs releasable among the live blocks other than  *)
(* the block at ad, clearing as a splice, disjointness from the GOT slots    *)
(* (inside the data segment), and the start of each derivation: the          *)
(* hypotheses and the precondition at the initial state s0 as assumptions.   *)
(* ------------------------------------------------------------------------- *)

let S2N_IB_BLOB_FIELDS = prove
 (`!(a:int64) v s.
     read (memory :> bytes(a,24)) s = v
     ==> read (memory :> bytes64 a) s = s2n_blobv_data v /\
         read (memory :> bytes32(word_add a (word 8))) s = s2n_blobv_size v /\
         read (memory :> bytes32(word_add a (word 12))) s =
         s2n_blobv_alloc v /\
         read (memory :> bytes8(word_add a (word 16))) s = s2n_blobv_flags v`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_blobv_data; s2n_blobv_size; s2n_blobv_alloc;
              s2n_blobv_flags] THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8) /\
                          2 EXP 96 = 2 EXP (8 * 12) /\
                          2 EXP 128 = 2 EXP (8 * 16) /\
                          2 EXP 32 = 2 EXP (8 * 4) /\
                          2 EXP 8 = 2 EXP (8 * 1)`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_IB_SPLICE_CLEAR = prove
 (`!c off n. alloc_ib_splice c off n 0 = s2n_bytes_clear c off n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[alloc_ib_splice; s2n_bytes_clear; MOD_0; ADD_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `8 * (off + n) = 8 * off + 8 * n`; EXP_ADD;
              GSYM DIV_DIV] THEN
  MP_TAC(SPECL [`c:num`; `2 EXP (8 * off)`] DIVISION) THEN
  MP_TAC(SPECL [`c DIV 2 EXP (8 * off)`; `2 EXP (8 * n)`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  ABBREV_TAC `a = 2 EXP (8 * off)` THEN ABBREV_TAC `b = 2 EXP (8 * n)` THEN
  ABBREV_TAC `d = c DIV a` THEN ABBREV_TAC `q = d DIV b` THEN
  ABBREV_TAC `m = d MOD b` THEN ABBREV_TAC `r = c MOD a` THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `c:num`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `d:num`)) THEN
  REWRITE_TAC[RIGHT_ADD_DISTRIB; LEFT_ADD_DISTRIB] THEN
  REWRITE_TAC[MULT_AC] THEN ARITH_TAC);;

let S2N_IB_FIELD_READ = prove
 (`!(ad:int64) an off k (s:armstate) c.
        read (memory :> bytes(ad,an)) s = c /\ off + k + 24 <= an
        ==> read (memory :> bytes(word_add (word_add ad (word off)) (word k),
                                  24)) s =
            c DIV 2 EXP (8 * (off + k)) MOD 2 EXP 192`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    ASSUME_TAC) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 192 = 2 EXP (8 * 24)`; READ_BYTES_MOD] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_IB_FREEABLE_LIVE = prove
 (`!(l:(int64#num)list) vs (ad:int64).
        ALL (s2n_blob_freeable l) vs /\ ~MEM ad (MAP s2n_blobv_data vs)
        ==> ALL (s2n_blob_freeable (FILTER (\(q,n). ~(q = ad)) l)) vs`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MAP; MEM] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `s2n_blob_freeable l h` THEN
  REWRITE_TAC[s2n_blob_freeable; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[]);;

let S2N_IB_APART_TAC =
  REWRITE_TAC[ALLPAIRS; ALL] THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(MATCH_MP_TAC ALLOC_IB_ALL_SUBRANGE THEN
      MAP_EVERY EXISTS_TAC [`word(pc + 1016080):int64`; `205832`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALLOC_IB_CONTAINED_PC THEN
      ARITH_TAC) THEN
  TRY NONOVERLAPPING_TAC;;

let S2N_IB_START_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALLPAIRS; ALL]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)));;

(* ------------------------------------------------------------------------- *)
(* S2N_IB_FREE_BLOCK. At s0 the blob is v and the block (ad,an) is live; the *)
(* theorem of s2n_free is used for the model with (ad,an) carved out, whose  *)
(* contracts come from free_contract_ib (ALLOC_IB_FREE_CARVE); its frame     *)
(* keeps the block outside the blob, which ALLOC_IB_BLOCK_SPLICE turns into  *)
(* the contents of the block at the end.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_IB_FREE_BLOCK_STMT =
 `!v ad an off bl h (cc:int64#num->num) pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract_ib ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     off + 24 <= an /\ an < 2 EXP 32 /\
     cc(ad,an) DIV 2 EXP (8 * off) MOD 2 EXP 192 = v /\
     s2n_blob_freeable (live h) v /\ MEM (ad,an) bl /\
     (!x. MEM x bl ==> MEM x (live h) /\ ~(FST x = s2n_blobv_data v)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = word_add ad (word off) /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cc blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               heap_repr (if s2n_blobv_data v = word 0 then h
                          else free h (s2n_blobv_data v)) s /\
               live (if s2n_blobv_data v = word 0 then h
                     else free h (s2n_blobv_data v)) =
               FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h) /\
               ALL (\blk. read (memory :> bytes blk) s =
                          if blk = (ad,an)
                          then s2n_bytes_clear (cc blk) off 24
                          else cc blk) bl)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_IB_FREE_FACTS_TAC =
  SUBGOAL_THEN `MEM (ad:int64,an:num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < an` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `ad:int64`; `an:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let S2N_IB_FREE_FIELDS_TAC =
  SUBGOAL_THEN `contained (word_add ad (word off):int64,24) (ad,an)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add a x) a:int64 = x`] THEN
    MP_TAC(REWRITE_RULE[LE_REFL] (ISPECL [`off:num`; `off:num`]
      (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add ad (word off):int64,24)) s0 = v`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `v:num`)) THEN
    UNDISCH_TAC `ALL (\blk. read (memory :> bytes blk) s0 = cc blk)
                     (bl:(int64#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(ad:int64,an:num)`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 192 = 2 EXP (8 * 24)`; READ_BYTES_MOD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_IB_BLOB_FIELDS) THEN
  SUBGOAL_THEN `~(s2n_blobv_data v = ad)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(ad:int64,an:num)` o check (fun th ->
      is_forall(concl th) && free_in `bl:(int64#num)list` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC];;

let S2N_IB_FREE_APART_TAC =
  SUBGOAL_THEN `ALL (nonoverlapping (ad:int64,an:num))
                  [word pc,libs2n_size;
                   word(pc + libs2n_data),libs2n_data_size; ea,el;
                   tlsb,libs2n_tls_size;
                   word_sub stackpointer (word(sk + 80)),sk + 80;
                   word 0,1]`
  MP_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_INSIDE_APART THEN
    MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`; `regions:(int64#num)list`] THEN
    ASM_REWRITE_TAC[CONTAINED_REFL; ALLPAIRS; ALL];
    REWRITE_TAC[ALL] THEN STRIP_TAC];;

let S2N_IB_FREE_INST_TAC =
  MP_TAC(SPECL
   [`word_add ad (word off):int64`; `s2n_blobv_data v`; `s2n_blobv_size v`;
    `s2n_blobv_alloc v`; `s2n_blobv_flags v`; `h:H`;
    `\blk. read (memory :> bytes blk) (s0:armstate)`;
    `if s2n_blobv_data v = word 0 then h:H
     else (free:H->int64->H) h (s2n_blobv_data v)`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `alloc_ib_carve ad an regions`; `align:num`;
    `alloc_ib_repr (heap_repr:H->armstate->bool) live ad an`;
    `alloc_ib_live (live:H->(int64#num)list) ad`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC;;

let S2N_IB_FREE_HYPS_TAC =
  REPEAT CONJ_TAC THENL
  [MATCH_MP_TAC ALLOC_IB_MODEL THEN ASM_REWRITE_TAC[];
   MATCH_MP_TAC ALLOC_IB_FREE_CARVE THEN
   MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
   ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
   ASM_REWRITE_TAC[];
   REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
   SUBGOAL_THEN `off MOD 2 EXP 64 = off` SUBST1_TAC THENL
    [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `(val(ad:int64) + off) MOD 2 EXP 64 = val ad + off`
   SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
   ASM_ARITH_TAC;
   UNDISCH_TAC `s2n_blob_freeable (live(h:H)) v` THEN
   REWRITE_TAC[s2n_blob_freeable] THEN MESON_TAC[];
   UNDISCH_TAC `s2n_blob_freeable (live(h:H)) v` THEN
   REWRITE_TAC[s2n_blob_freeable; alloc_ib_live; MEM_FILTER] THEN
   CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[];
   MATCH_MP_TAC ALLOC_IB_CARVE_ALLPAIRS THEN ASM_REWRITE_TAC[] THEN
   S2N_IB_APART_TAC;
   S2N_IB_APART_TAC;
   S2N_IB_APART_TAC;
   MATCH_MP_TAC ALLOC_IB_CARVE_INSIDE THEN ASM_REWRITE_TAC[];
   REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
   MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
   EXISTS_TAC `(ad:int64,an:num)` THEN ASM_REWRITE_TAC[] THEN
   ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
   TRY(FIRST_ASSUM ACCEPT_TAC) THEN NONOVERLAPPING_TAC];;

let S2N_IB_FREE_RUN_TAC =
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[alloc_ib_repr; GSYM ALL_MEM]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s1:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[alloc_ib_repr] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[];;

let S2N_IB_FREE_LIVE_TAC =
  SUBGOAL_THEN
   `(live:H->(int64#num)list)
     (if s2n_blobv_data v = word 0 then h
      else (free:H->int64->H) h (s2n_blobv_data v)) =
    FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h)`
  ASSUME_TAC THENL
   [COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC FILTER_ALL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
        (REWRITE_RULE[allocator_model] (ASSUME ALLOC_IB_MODEL_TM)))))) THEN
      EXISTS_TAC `s0:armstate` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `val(s2n_blobv_alloc v)` THEN
      UNDISCH_TAC `s2n_blob_freeable (live(h:H)) v` THEN
      REWRITE_TAC[s2n_blob_freeable] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[];;

let S2N_IB_FREE_BLOCKS_TAC =
  CONJ_TAC THENL
  [REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
   MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN DISCH_TAC THEN
   COND_CASES_TAC THENL
    [FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
     SUBGOAL_THEN `cc(ad:int64,an:num) = read (memory :> bytes(ad,an)) s0`
     SUBST1_TAC THENL
      [UNDISCH_TAC `ALL (\blk. read (memory :> bytes blk) s0 = cc blk)
                        (bl:(int64#num)list)` THEN
       REWRITE_TAC[GSYM ALL_MEM] THEN
       DISCH_THEN(MP_TAC o SPEC `(ad:int64,an:num)`) THEN
       ASM_REWRITE_TAC[] THEN MESON_TAC[];
       ALL_TAC] THEN
     REWRITE_TAC[GSYM S2N_IB_SPLICE_CLEAR] THEN
     FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
       concl th = `read (memory :> bytes(word_add ad (word off):int64,24)) s1 =
                   0`)) THEN
     MATCH_MP_TAC ALLOC_IB_BLOCK_SPLICE THEN
     CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
     MATCH_MP_TAC ALLOC_IB_FRAME_KEEPS THEN
     EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18]` THEN
     EXISTS_TAC
      `CONS (word_add ad (word off):int64,24)
        (CONS (tlsb:int64,36)
         (CONS (word_sub stackpointer (word(sk + 80)):int64,sk + 80)
           (alloc_ib_carve ad an regions)))` THEN
     REWRITE_TAC[ALLOC_IB_REGS_X18_PRESERVE_MEMORY;
                 GSYM ALLOC_IB_FRAME_LIST3] THEN
     ASM_REWRITE_TAC[EX; DE_MORGAN_THM] THEN REPEAT CONJ_TAC THENL
      [MATCH_MP_TAC ALLOC_IB_BYTE_APART THEN
       MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`] THEN ASM_REWRITE_TAC[];
       MATCH_MP_TAC ALLOC_IB_BYTE_APART THEN
       MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`] THEN ASM_REWRITE_TAC[];
       MATCH_MP_TAC ALLOC_IB_BLOCK_NOT_CARVED THEN ASM_REWRITE_TAC[]];
     ALL_TAC] THEN
   SUBGOAL_THEN `~(q:int64 = ad)` ASSUME_TAC THENL
    [DISCH_TAC THEN
     UNDISCH_TAC `ALL (\(q,m). q = ad ==> m = an)
                      ((live:H->(int64#num)list) h)` THEN
     REWRITE_TAC[GSYM ALL_MEM] THEN
     DISCH_THEN(MP_TAC o SPEC `(q:int64,m:num)`) THEN
     CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
     ASM_MESON_TAC[];
     ALL_TAC] THEN
   UNDISCH_TAC
    `ALL (\blk. read (memory :> bytes blk) s1 =
                read (memory :> bytes blk) s0)
         (alloc_ib_live live (ad:int64)
           (if s2n_blobv_data v = word 0 then (h:H)
            else free h (s2n_blobv_data v)))` THEN
   UNDISCH_TAC `ALL (\blk. read (memory :> bytes blk) s0 = cc blk)
                    (bl:(int64#num)list)` THEN
   REWRITE_TAC[GSYM ALL_MEM; alloc_ib_live; MEM_FILTER] THEN
   ASM_REWRITE_TAC[MEM_FILTER] THEN
   DISCH_THEN(MP_TAC o SPEC `(q:int64,m:num)`) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN
   DISCH_THEN(MP_TAC o SPEC `(q:int64,m:num)`) THEN
   CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
   ANTS_TAC THENL [ASM_MESON_TAC[FST]; SIMP_TAC[]];
   ALL_TAC];;

let S2N_IB_FREE_FRAME_TAC =
  REWRITE_TAC[ALLOC_IB_FRAME_LIST2] THEN
  MATCH_MP_TAC ALLOC_IB_FRAME_WEAKEN THEN
  EXISTS_TAC
   `CONS (word_add ad (word off):int64,24)
     (CONS (tlsb:int64,36)
      (CONS (word_sub stackpointer (word(sk + 80)):int64,sk + 80)
        (alloc_ib_carve ad an regions)))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:int64` THEN REWRITE_TAC[EX] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    FIRST
     [MATCH_MP_TAC ALLOC_IB_EX_CARVE_REGIONS THEN
      MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`] THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MATCH_MP_TAC ALLOC_IB_EX_CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC [`word_add ad (word off):int64`; `24`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[GSYM ALLOC_IB_FRAME_LIST3] THEN ASM_REWRITE_TAC[]];;

let S2N_IB_FREE_BLOCK = prove
 (S2N_IB_FREE_BLOCK_STMT,
  S2N_IB_START_TAC THEN S2N_IB_FREE_FACTS_TAC THEN S2N_IB_FREE_FIELDS_TAC THEN
  S2N_IB_FREE_APART_TAC THEN S2N_IB_FREE_INST_TAC THENL
   [S2N_IB_FREE_HYPS_TAC;
    S2N_IB_FREE_RUN_TAC THEN S2N_IB_FREE_LIVE_TAC THEN
    S2N_IB_FREE_BLOCKS_TAC THEN S2N_IB_FREE_FRAME_TAC]);;

(* ------------------------------------------------------------------------- *)
(* S2N_IB_PSK_WIPE_BLOCK, in the same way from the theorem of s2n_psk_wipe,  *)
(* with the blocks of bl other than (ad,an) as the list kept.                *)
(* ------------------------------------------------------------------------- *)

let S2N_IB_PSK_WIPE_BLOCK_STMT =
 `!ad an off bl h (cc:int64#num->num) pc returnaddress stackpointer regions
    align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea
    el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract_ib ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     off + s2n_psk_size <= an /\ an < 2 EXP 32 /\ MEM (ad,an) bl /\
     ALL (s2n_blob_freeable (live h)) (s2n_psk_wipe_blobs (cc(ad,an)) off) /\
     s2n_blobs_distinct (s2n_psk_wipe_blobs (cc(ad,an)) off) /\
     (!x. MEM x bl
          ==> MEM x (live h) /\
              ~MEM (FST x)
                   (MAP s2n_blobv_data
                        (s2n_psk_wipe_blobs (cc(ad,an)) off))) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_psk_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = word_add ad (word off) /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cc blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               ALL (\blk. read (memory :> bytes blk) s =
                          if blk = (ad,an)
                          then alloc_ib_splice (cc blk) (off + 8) 152
                                (read (memory :> bytes
                                        (word_add ad (word(off + 8)),152)) s)
                          else cc blk) bl /\
               read (memory :> bytes(word_add (word_add ad (word off))
                      (word s2n_psk__early_secret),24)) s = 0 /\
               read (memory :> bytes(word_add (word_add ad (word off))
                      (word s2n_psk__identity),24)) s = 0 /\
               read (memory :> bytes(word_add (word_add ad (word off))
                      (word s2n_psk__secret),24)) s = 0 /\
               read (memory :> bytes(word_add (word_add ad (word off))
                      (word 112),24)) s = 0 /\
               read (memory :> bytes(word_add (word_add ad (word off))
                      (word 136),24)) s = 0 /\
               heap_repr (s2n_blobs_free_heap free h
                           (s2n_psk_wipe_blobs (cc(ad,an)) off)) s /\
               MEM (ad,an) (live (s2n_blobs_free_heap free h
                                  (s2n_psk_wipe_blobs (cc(ad,an)) off))) /\
               FILTER (\(q,n). ~(q = ad))
                (live (s2n_blobs_free_heap free h
                        (s2n_psk_wipe_blobs (cc(ad,an)) off))) =
               FILTER (\(q,n). ~MEM q
                 (MAP s2n_blobv_data (s2n_psk_wipe_blobs (cc(ad,an)) off)))
                (FILTER (\(q,n). ~(q = ad)) (live h)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer
                                       (word(sk + 144)),sk + 144)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_IB_PSKW_FACTS_TAC =
  SUBGOAL_THEN `MEM (ad:int64,an:num) ((live:H->(int64#num)list) h)`
   ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < an` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `ad:int64`; `an:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `contained (word_add ad (word off):int64,168) (ad,an)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add a x) a:int64 = x`] THEN
    MP_TAC(REWRITE_RULE[LE_REFL] (ISPECL [`off:num`; `off:num`]
      (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add ad (word off):int64 = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `off MOD 2 EXP 64 = off` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(val(ad:int64) + off) MOD 2 EXP 64 = val ad + off`
    SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(ad:int64,an)) s0 = cc(ad,an)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\blk. read (memory :> bytes blk) s0 = cc blk)
                     (bl:(int64#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(ad:int64,an:num)`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~MEM (ad:int64) (MAP s2n_blobv_data
                  (s2n_psk_wipe_blobs (cc(ad:int64,an:num)) off))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(ad:int64,an:num)` o check (fun th ->
      is_forall(concl th) && free_in `bl:(int64#num)list` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (nonoverlapping (ad:int64,an:num))
                  [word pc,libs2n_size;
                   word(pc + libs2n_data),libs2n_data_size; ea,el;
                   tlsb,libs2n_tls_size;
                   word_sub stackpointer (word(sk + 144)),sk + 144;
                   word 0,1]`
  MP_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_INSIDE_APART THEN
    MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`; `regions:(int64#num)list`] THEN
    ASM_REWRITE_TAC[CONTAINED_REFL; ALLPAIRS; ALL];
    REWRITE_TAC[ALL] THEN STRIP_TAC];;

let S2N_IB_PSKW_INST_TAC =
  MP_TAC(SPECL
   [`word_add ad (word off):int64`;
    `cc(ad:int64,an:num) DIV 2 EXP (8 * (off + 72)) MOD 2 EXP 192`;
    `cc(ad:int64,an:num) DIV 2 EXP (8 * (off + 8)) MOD 2 EXP 192`;
    `cc(ad:int64,an:num) DIV 2 EXP (8 * (off + 32)) MOD 2 EXP 192`;
    `cc(ad:int64,an:num) DIV 2 EXP (8 * (off + 112)) MOD 2 EXP 192`;
    `cc(ad:int64,an:num) DIV 2 EXP (8 * (off + 136)) MOD 2 EXP 192`;
    `FILTER (\x. ~(FST x = ad)) (bl:(int64#num)list)`; `h:H`;
    `cc:int64#num->num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `alloc_ib_carve ad an regions`; `align:num`;
    `alloc_ib_repr (heap_repr:H->armstate->bool) live ad an`;
    `alloc_ib_live (live:H->(int64#num)list) ad`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_PSK_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC;;

let S2N_IB_PSKW_HYPS_TAC =
  REPEAT CONJ_TAC THENL
  [MATCH_MP_TAC ALLOC_IB_MODEL THEN ASM_REWRITE_TAC[];
   MATCH_MP_TAC ALLOC_IB_FREE_CARVE THEN
   MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
   ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
   ASM_REWRITE_TAC[];
   MATCH_MP_TAC ALLOC_IB_CARVE_ALLPAIRS THEN
   ASM_REWRITE_TAC[ALLPAIRS; ALL];
   ASM_REWRITE_TAC[ALL];
   ASM_REWRITE_TAC[ALL];
   REWRITE_TAC[alloc_ib_live; MEM_FILTER; FORALL_PAIR_THM] THEN
   CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST] THEN
   ASM_MESON_TAC[];
   MATCH_MP_TAC ALLOC_IB_CARVE_INSIDE THEN ASM_REWRITE_TAC[];
   REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
   MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
   EXISTS_TAC `(ad:int64,an:num)` THEN ASM_REWRITE_TAC[] THEN
   ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
   REWRITE_TAC[alloc_ib_live; GSYM s2n_psk_wipe_blobs] THEN
   MATCH_MP_TAC S2N_IB_FREEABLE_LIVE THEN ASM_REWRITE_TAC[];
   ASM_REWRITE_TAC[GSYM s2n_psk_wipe_blobs];
   REWRITE_TAC[GSYM s2n_psk_wipe_blobs; GSYM ALL_MEM; MEM_FILTER] THEN
   ASM_MESON_TAC[]];;

let S2N_IB_PSKW_RUN_TAC =
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[alloc_ib_repr; ALLOC_IB_ALL_FILTER_IMP] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_IB_FIELD_READ THEN
    EXISTS_TAC `an:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s1:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[alloc_ib_repr; alloc_ib_live] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[s2n_psk_wipe_blobs] THEN ASM_REWRITE_TAC[];;

let S2N_IB_PSKW_NORM_TAC =
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]
  o check (is_frame_between `s0:armstate` `s1:armstate`));;

let S2N_IB_PSKW_RANGE_TAC =
  SUBGOAL_THEN `contained (word_add ad (word(off + 8)):int64,152) (ad,an)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add a x) a:int64 = x`] THEN
    MP_TAC(REWRITE_RULE[LE_REFL] (ISPECL [`off + 8`; `off + 8`]
      (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    UNDISCH_TAC `off + s2n_psk_size <= an` THEN ARITH_TAC;
    ALL_TAC];;

let S2N_IB_PSKW_BLOCKS_TAC =
  CONJ_TAC THENL
  [REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
   MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN DISCH_TAC THEN
   COND_CASES_TAC THENL
    [FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
     FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
       concl th = `read (memory :> bytes(ad:int64,an)) s0 = cc(ad,an)`)) THEN
     MATCH_MP_TAC ALLOC_IB_BLOCK_SPLICE THEN
     CONJ_TAC THENL
      [UNDISCH_TAC `off + s2n_psk_size <= an` THEN ARITH_TAC; ALL_TAC] THEN
     CONJ_TAC THENL
      [UNDISCH_TAC `an < 2 EXP 32` THEN ARITH_TAC; ALL_TAC] THEN
     X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
     MATCH_MP_TAC ALLOC_IB_FRAME_KEEPS THEN
     EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18]` THEN
     EXISTS_TAC
      `CONS (word_add ad (word(off + 8)):int64,152)
        (CONS (tlsb:int64,36)
         (CONS (word_sub stackpointer (word(sk + 144)):int64,sk + 144)
           (alloc_ib_carve ad an regions)))` THEN
     REWRITE_TAC[ALLOC_IB_REGS_X18_PRESERVE_MEMORY;
                 GSYM ALLOC_IB_FRAME_LIST3] THEN
     ASM_REWRITE_TAC[EX; DE_MORGAN_THM] THEN REPEAT CONJ_TAC THENL
      [MATCH_MP_TAC ALLOC_IB_BYTE_APART THEN
       MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`] THEN ASM_REWRITE_TAC[];
       MATCH_MP_TAC ALLOC_IB_BYTE_APART THEN
       MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`] THEN ASM_REWRITE_TAC[];
       MATCH_MP_TAC ALLOC_IB_BLOCK_NOT_CARVED THEN ASM_REWRITE_TAC[]];
     ALL_TAC] THEN
   SUBGOAL_THEN `MEM (q:int64,m:num) ((live:H->(int64#num)list) h)`
   ASSUME_TAC THENL
    [FIRST_X_ASSUM(MP_TAC o SPEC `(q:int64,m:num)` o check (fun th ->
       is_forall(concl th) && free_in `bl:(int64#num)list` (concl th))) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC;
     ALL_TAC] THEN
   SUBGOAL_THEN `~(q:int64 = ad)` ASSUME_TAC THENL
    [DISCH_TAC THEN
     UNDISCH_TAC `ALL (\(q,m). q = ad ==> m = an)
                      ((live:H->(int64#num)list) h)` THEN
     REWRITE_TAC[GSYM ALL_MEM] THEN
     DISCH_THEN(MP_TAC o SPEC `(q:int64,m:num)`) THEN
     CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
     DISCH_TAC THEN UNDISCH_TAC `~((q:int64,m:num) = (ad,an))` THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   UNDISCH_TAC
    `ALL (\blk. read (memory :> bytes blk) s1 = cc blk)
         (FILTER (\x. ~(FST x = ad)) (bl:(int64#num)list))` THEN
   REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
   DISCH_THEN(MP_TAC o SPEC `(q:int64,m:num)`) THEN ASM_REWRITE_TAC[FST];
   ALL_TAC];;

let S2N_IB_PSKW_FRAME_TAC =
  REWRITE_TAC[ALLOC_IB_FRAME_LIST2] THEN
  MATCH_MP_TAC ALLOC_IB_FRAME_WEAKEN THEN
  EXISTS_TAC
   `CONS (word_add ad (word(off + 8)):int64,152)
     (CONS (tlsb:int64,36)
      (CONS (word_sub stackpointer (word(sk + 144)):int64,sk + 144)
        (alloc_ib_carve ad an regions)))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:int64` THEN REWRITE_TAC[EX] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    FIRST
     [MATCH_MP_TAC ALLOC_IB_EX_CARVE_REGIONS THEN
      MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`] THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MATCH_MP_TAC ALLOC_IB_EX_CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC [`word_add ad (word(off + 8)):int64`; `152`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[GSYM ALLOC_IB_FRAME_LIST3] THEN ASM_REWRITE_TAC[]];;

let S2N_IB_PSK_WIPE_BLOCK = prove
 (S2N_IB_PSK_WIPE_BLOCK_STMT,
  S2N_IB_START_TAC THEN S2N_IB_PSKW_FACTS_TAC THEN S2N_IB_PSKW_INST_TAC THENL
   [S2N_IB_PSKW_HYPS_TAC;
    S2N_IB_PSKW_RUN_TAC THEN S2N_IB_PSKW_NORM_TAC THEN
    S2N_IB_PSKW_RANGE_TAC THEN S2N_IB_PSKW_BLOCKS_TAC THEN
    S2N_IB_PSKW_FRAME_TAC]);;

(* ------------------------------------------------------------------------- *)
(* S2N_IB_FREE_PIN. The model has only the blob carved out and the rest of   *)
(* the block frozen with its contents at s0 (alloc_ib_pin_repr), whose free  *)
(* contract for a window of sk + 32 bytes comes from free_contract           *)
(* (ALLOC_IB_PIN_FREE); the frozen bytes give the block at the end.          *)
(* ------------------------------------------------------------------------- *)

let S2N_IB_FREE_PIN_STMT =
 `!v ad an off bl h (cc:int64#num->num) pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     1 <= off /\ off + 25 <= an /\ an < 2 EXP 32 /\
     cc(ad,an) DIV 2 EXP (8 * off) MOD 2 EXP 192 = v /\
     s2n_blob_freeable (live h) v /\ MEM (ad,an) bl /\
     (!x. MEM x bl ==> MEM x (live h) /\ ~(FST x = s2n_blobv_data v)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = word_add ad (word off) /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cc blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               heap_repr (if s2n_blobv_data v = word 0 then h
                          else free h (s2n_blobv_data v)) s /\
               live (if s2n_blobv_data v = word 0 then h
                     else free h (s2n_blobv_data v)) =
               FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h) /\
               ALL (\blk. read (memory :> bytes blk) s =
                          if blk = (ad,an)
                          then s2n_bytes_clear (cc blk) off 24
                          else cc blk) bl)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_IB_PIN_FACTS_TAC =
  SUBGOAL_THEN `MEM (ad:int64,an:num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < an` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `ad:int64`; `an:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let S2N_IB_PIN_FIELDS_TAC =
  SUBGOAL_THEN `contained (word_add ad (word off):int64,24) (ad,an)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add a x) a:int64 = x`] THEN
    MP_TAC(REWRITE_RULE[LE_REFL] (ISPECL [`off:num`; `off:num`]
      (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add ad (word off):int64,24)) s0 = v`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `v:num`)) THEN
    UNDISCH_TAC `ALL (\blk. read (memory :> bytes blk) s0 = cc blk)
                     (bl:(int64#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(ad:int64,an:num)`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 192 = 2 EXP (8 * 24)`; READ_BYTES_MOD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_IB_BLOB_FIELDS) THEN
  SUBGOAL_THEN `~(s2n_blobv_data v = ad)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(ad:int64,an:num)` o check (fun th ->
      is_forall(concl th) && free_in `bl:(int64#num)list` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC];;

let S2N_IB_PIN_APART_TAC =
  SUBGOAL_THEN `ALL (nonoverlapping (ad:int64,an:num))
                  [word pc,libs2n_size;
                   word(pc + libs2n_data),libs2n_data_size; ea,el;
                   tlsb,libs2n_tls_size;
                   word_sub stackpointer (word(sk + 112)),sk + 112;
                   word 0,1]`
  MP_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_INSIDE_APART THEN
    MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`; `regions:(int64#num)list`] THEN
    ASM_REWRITE_TAC[CONTAINED_REFL; ALLPAIRS; ALL];
    REWRITE_TAC[ALL] THEN STRIP_TAC];;

let S2N_IB_PIN_GUARD_TAC =
  SUBGOAL_THEN
   `contained (word_sub (word_add ad (word off)) (word 1):int64,24 + 2)
              (ad,an)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN
     `word_sub (word_sub (word_add ad (word off)) (word 1)) ad:int64 =
      word(off - 1)` SUBST1_TAC THENL
     [REWRITE_TAC[WORD_RULE `word_sub (word_sub (word_add a x) y) a:int64 =
                             word_sub x y`] THEN
      ASM_SIMP_TAC[WORD_SUB];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[LE_REFL] (ISPECL [`off - 1`; `off - 1`]
      (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    MAP_EVERY UNDISCH_TAC [`1 <= off`; `off + 25 <= an`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add ad (word off):int64) + 24 <= 2 EXP 64`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add ad (word off):int64`; `24`;
                  `regions:(int64#num)list`] ALLOC_IB_BLOCK_NOWRAP) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[ARITH] THEN MATCH_MP_TAC ALLOC_IB_EX_CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (ea:int64,el) (word_add ad (word off),24)`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(ad:int64,an:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_IB_PIN_INST_TAC =
  MP_TAC(SPECL
   [`word_add ad (word off):int64`; `s2n_blobv_data v`; `s2n_blobv_size v`;
    `s2n_blobv_alloc v`; `s2n_blobv_flags v`; `h:H`;
    `\blk. read (memory :> bytes blk) (s0:armstate)`;
    `if s2n_blobv_data v = word 0 then h:H
     else (free:H->int64->H) h (s2n_blobv_data v)`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `alloc_ib_carve (word_add ad (word off)) 24 regions`; `align:num`;
    `alloc_ib_pin_repr (heap_repr:H->armstate->bool) live ad an
       (word_add ad (word off)) 24 (read memory (s0:armstate))`;
    `alloc_ib_live (live:H->(int64#num)list) ad`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk + 32`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  REWRITE_TAC[ARITH_RULE `(sk + 32) + 80 = sk + 112`] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC;;

let S2N_IB_PIN_HYPS_TAC =
  REPEAT CONJ_TAC THENL
  [MATCH_MP_TAC ALLOC_IB_PIN_MODEL THEN ASM_REWRITE_TAC[ARITH];
   MATCH_MP_TAC ALLOC_IB_PIN_FREE THEN
   MAP_EVERY EXISTS_TAC [`sk:num`; `align:num`; `alloc:H->num->int64#H`] THEN
   ASM_REWRITE_TAC[] THEN ARITH_TAC;
   REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
   SUBGOAL_THEN `off MOD 2 EXP 64 = off` SUBST1_TAC THENL
    [MATCH_MP_TAC MOD_LT THEN
     MAP_EVERY UNDISCH_TAC [`off + 25 <= an`; `an < 2 EXP 32`] THEN
     ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `(val(ad:int64) + off) MOD 2 EXP 64 = val ad + off`
   SUBST1_TAC THENL
    [MATCH_MP_TAC MOD_LT THEN
     MAP_EVERY UNDISCH_TAC
      [`off + 25 <= an`; `val(ad:int64) + an <= 2 EXP 64`] THEN
     ARITH_TAC; ALL_TAC] THEN
   UNDISCH_TAC `0 < val(ad:int64)` THEN ARITH_TAC;
   UNDISCH_TAC `s2n_blob_freeable (live(h:H)) v` THEN
   REWRITE_TAC[s2n_blob_freeable] THEN MESON_TAC[];
   UNDISCH_TAC `s2n_blob_freeable (live(h:H)) v` THEN
   REWRITE_TAC[s2n_blob_freeable; alloc_ib_live; MEM_FILTER] THEN
   CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[];
   MATCH_MP_TAC ALLOC_IB_CARVE_ALLPAIRS THEN ASM_REWRITE_TAC[ARITH] THEN
   S2N_IB_APART_TAC;
   S2N_IB_APART_TAC;
   S2N_IB_APART_TAC;
   MATCH_MP_TAC ALLOC_IB_CARVE_INSIDE THEN
   ASM_REWRITE_TAC[CONTAINED_REFL; ARITH];
   REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
   MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
   EXISTS_TAC `(ad:int64,an:num)` THEN ASM_REWRITE_TAC[] THEN
   ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
   TRY(FIRST_ASSUM ACCEPT_TAC) THEN NONOVERLAPPING_TAC];;

let S2N_IB_PIN_RUN_TAC =
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[alloc_ib_pin_repr; GSYM ALL_MEM]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s1:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[alloc_ib_pin_repr] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[];;

let S2N_IB_PIN_LIVE_TAC =
  SUBGOAL_THEN
   `(live:H->(int64#num)list)
     (if s2n_blobv_data v = word 0 then h
      else (free:H->int64->H) h (s2n_blobv_data v)) =
    FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h)`
  ASSUME_TAC THENL
   [COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC FILTER_ALL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
        (REWRITE_RULE[allocator_model] (ASSUME ALLOC_IB_MODEL_TM)))))) THEN
      EXISTS_TAC `s0:armstate` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `val(s2n_blobv_alloc v)` THEN
      UNDISCH_TAC `s2n_blob_freeable (live(h:H)) v` THEN
      REWRITE_TAC[s2n_blob_freeable] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[];;

let S2N_IB_PIN_BLOCKS_TAC =
  CONJ_TAC THENL
  [REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
   MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN DISCH_TAC THEN
   COND_CASES_TAC THENL
    [FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
     SUBGOAL_THEN `cc(ad:int64,an:num) = read (memory :> bytes(ad,an)) s0`
     SUBST1_TAC THENL
      [UNDISCH_TAC `ALL (\blk. read (memory :> bytes blk) s0 = cc blk)
                        (bl:(int64#num)list)` THEN
       REWRITE_TAC[GSYM ALL_MEM] THEN
       DISCH_THEN(MP_TAC o SPEC `(ad:int64,an:num)`) THEN
       ASM_REWRITE_TAC[] THEN MESON_TAC[];
       ALL_TAC] THEN
     REWRITE_TAC[GSYM S2N_IB_SPLICE_CLEAR] THEN
     FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
       concl th = `read (memory :> bytes(word_add ad (word off):int64,24)) s1 =
                   0`)) THEN
     MATCH_MP_TAC ALLOC_IB_BLOCK_SPLICE THEN
     CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     FIRST_X_ASSUM(ACCEPT_TAC o check (fun th ->
       is_forall(concl th) && free_in `s1:armstate` (concl th) &&
       free_in `s0:armstate` (concl th)));
     ALL_TAC] THEN
   SUBGOAL_THEN `~(q:int64 = ad)` ASSUME_TAC THENL
    [DISCH_TAC THEN
     UNDISCH_TAC `ALL (\(q,m). q = ad ==> m = an)
                      ((live:H->(int64#num)list) h)` THEN
     REWRITE_TAC[GSYM ALL_MEM] THEN
     DISCH_THEN(MP_TAC o SPEC `(q:int64,m:num)`) THEN
     CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
     ASM_MESON_TAC[];
     ALL_TAC] THEN
   UNDISCH_TAC
    `ALL (\blk. read (memory :> bytes blk) s1 =
                read (memory :> bytes blk) s0)
         (alloc_ib_live live (ad:int64)
           (if s2n_blobv_data v = word 0 then (h:H)
            else free h (s2n_blobv_data v)))` THEN
   UNDISCH_TAC `ALL (\blk. read (memory :> bytes blk) s0 = cc blk)
                    (bl:(int64#num)list)` THEN
   REWRITE_TAC[GSYM ALL_MEM; alloc_ib_live; MEM_FILTER] THEN
   ASM_REWRITE_TAC[MEM_FILTER] THEN
   DISCH_THEN(MP_TAC o SPEC `(q:int64,m:num)`) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN
   DISCH_THEN(MP_TAC o SPEC `(q:int64,m:num)`) THEN
   CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
   ANTS_TAC THENL [ASM_MESON_TAC[FST]; SIMP_TAC[]];
   ALL_TAC];;

let S2N_IB_PIN_FRAME_TAC =
  REWRITE_TAC[ALLOC_IB_FRAME_LIST2] THEN
  MATCH_MP_TAC ALLOC_IB_FRAME_WEAKEN THEN
  EXISTS_TAC
   `CONS (word_add ad (word off):int64,24)
     (CONS (tlsb:int64,36)
      (CONS (word_sub stackpointer (word(sk + 112)):int64,sk + 112)
        (alloc_ib_carve (word_add ad (word off)) 24 regions)))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:int64` THEN REWRITE_TAC[EX] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    FIRST
     [MATCH_MP_TAC ALLOC_IB_EX_CARVE_REGIONS THEN
      MAP_EVERY EXISTS_TAC [`word_add ad (word off):int64`; `24`] THEN
      ASM_REWRITE_TAC[ARITH] THEN NO_TAC;
      MATCH_MP_TAC ALLOC_IB_EX_CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC [`ad:int64`; `an:num`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC [`word_add ad (word off):int64`; `24`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[GSYM ALLOC_IB_FRAME_LIST3] THEN ASM_REWRITE_TAC[]];;

let S2N_IB_FREE_PIN = prove
 (S2N_IB_FREE_PIN_STMT,
  S2N_IB_START_TAC THEN S2N_IB_PIN_FACTS_TAC THEN S2N_IB_PIN_FIELDS_TAC THEN
  S2N_IB_PIN_APART_TAC THEN S2N_IB_PIN_GUARD_TAC THEN S2N_IB_PIN_INST_TAC THENL
   [S2N_IB_PIN_HYPS_TAC;
    S2N_IB_PIN_RUN_TAC THEN S2N_IB_PIN_LIVE_TAC THEN
    S2N_IB_PIN_BLOCKS_TAC THEN S2N_IB_PIN_FRAME_TAC]);;
