(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE RESIZE OF handshake.io IN THE TAIL OF s2n_negotiate_impl: the lift    *)
(* S2N_IMR_RESIZE of s2n_negotiate_impl_tail_spec.ml (the call of            *)
(* s2n_stuffer_resize on the stuffer handshake.io of the connection with the *)
(* size 0, after the handshake: the blob is empty already).                  *)
(*                                                                           *)
(* The callee finds a stuffer that is growable (bit 1 of its flags byte),    *)
(* not tainted, and whose new size is its size (0): it returns 0 and changes *)
(* nothing but the stack window and the thread-local block, though its frame *)
(* permits it to change the regions of the allocator. The stuffer is inside  *)
(* the block of the connection, a live block of the allocator, while the     *)
(* theorem of the callee (with the allocator) needs it apart from the        *)
(* regions: S2N_IMT_RZ is its form for a stuffer in a live block, from the   *)
(* theorem for the model of the allocator with the block of the connection   *)
(* carved out (utils/alloc_inblock.ml; the case n = size, with the contents  *)
(* of all the live blocks kept). The lift takes the invariant of the end of  *)
(* the call to the same invariant at the state after the call: the zone of   *)
(* the call is the whole block of the connection, the transfer lemmas of     *)
(* the parts of the invariant (the generator of s2n_ikh_gen.ml, the variant  *)
(* for the states that agree outside the window except on the free bytes of  *)
(* the allocator) and that of the application keys give S2N_IMT_RZ_BLIND.    *)
(*                                                                           *)
(* The hypothesis left is the callee statement.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_tail_lib2.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_resize_spec.ml";;
needs "arm/proofs/utils/alloc_inblock.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_resize"; "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__blob__allocated";
   "s2n_connection__handshake__io__blob__growable";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__handshake__io__alloced"; "s2n_connection_size";
   "s2n_crypto_parameters__server_key__evp_aead_ctx";
   "s2n_crypto_parameters__client_key__evp_aead_ctx";
   "s2n_crypto_parameters__server_implicit_iv";
   "s2n_crypto_parameters__client_implicit_iv";
   "s2n_crypto_parameters__server_sequence_number";
   "s2n_crypto_parameters__client_sequence_number"];;

(* ------------------------------------------------------------------------- *)
(* S2N_IMT_RZ: s2n_stuffer_resize(&conn->handshake.io, 0) for an empty blob  *)
(* (data, size, allocated and the mark are 0, growable and not tainted): the *)
(* callee theorem for the model with the block of the connection carved out, *)
(* lifted back (the contents of the block are those before: the frame of the *)
(* carved model is apart from it).                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_IMT_RZ_STMT =
 `!conn g rc wc fl (h:H) (cont:int64#num->num) pc returnaddress
   stackpointer sk regions align (heap_repr:H->armstate->bool) live alloc
   free fm ff tga msf mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract_ib fm ea el ev sk regions heap_repr live alloc /\
     free_contract_ib ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     MEM (conn,s2n_connection_size) (live h) /\
     bit 1 fl /\ ~bit 2 fl /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 208)),sk + 208]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 208)),sk + 208))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_resize) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s =
               word_add conn (word s2n_connection__handshake__io) /\
               read X1 s = word 0 /\
               read (memory :> bytes64 (word_add conn
                 (word s2n_connection__handshake__io__blob__data))) s =
               word 0 /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__io__blob__size))) s =
               word 0 /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__io__blob__allocated))) s =
               word 0 /\
               read (memory :> bytes8 (word_add conn
                 (word s2n_connection__handshake__io__blob__growable))) s =
               g /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__io__read_cursor))) s =
               rc /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__io__write_cursor))) s =
               wc /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__io__high_water_mark))) s =
               word 0 /\
               read (memory :> bytes8 (word_add conn
                 (word s2n_connection__handshake__io__alloced))) s = fl /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\ read X0 s = word 0 /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 208)),
                                      sk + 208)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;
let () = if frees S2N_IMT_RZ_STMT <> []
         then failwith "S2N_IMT_RZ_STMT: frees";;

(* regions apart from a range inside the data segment or the first page *)
let imt_rz_slot_nov =
  MATCH_MP_TAC S2N_IMT_SUB_NOV THEN
  EXISTS_TAC `(word(pc + 1016080):int64,205832)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_CONTAINED_PC THEN ARITH_TAC;
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN FIRST_ASSUM ACCEPT_TAC)]];;
let imt_rz_zero_nov =
  MATCH_MP_TAC S2N_IMT_SUB_NOV THEN
  EXISTS_TAC `(word 0:int64,4096)` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN FIRST_ASSUM ACCEPT_TAC)]];;
let imt_rz_nov_atom =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN FIRST_ASSUM ACCEPT_TAC);
         imt_rz_slot_nov;
         (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN imt_rz_slot_nov);
         imt_rz_zero_nov;
         (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN imt_rz_zero_nov)];;
let imt_rz_regions_atom =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (MATCH_MP_TAC ALLOC_IB_ALL_SUBRANGE THEN
          MAP_EVERY EXISTS_TAC [`word(pc + 1016080):int64`; `205832`] THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC ALLOC_IB_CONTAINED_PC THEN ARITH_TAC;
            FIRST_ASSUM ACCEPT_TAC])];;
let imt_rz_list_tac =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN imt_rz_nov_atom;;
let imt_rz_pairs_tac =
  MATCH_MP_TAC ALLOC_IB_CARVE_ALLPAIRS THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ALLPAIRS; ALL] THEN REPEAT CONJ_TAC THEN imt_rz_regions_atom;;

(* the start: the hypotheses and the precondition at s0, the facts of the *)
(* block of the connection (a live block) and its apartness               *)
let imt_rz_start_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALLPAIRS; ALL]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)));;

let imt_rz_facts_tac =
  SUBGOAL_THEN `contained (word 0:int64,1) (word 0:int64,4096)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (nonoverlapping (word 0:int64,1)) regions` ASSUME_TAC
  THENL
   [MATCH_MP_TAC ALLOC_IB_ALL_SUBRANGE THEN
    MAP_EVERY EXISTS_TAC [`word 0:int64`; `4096`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < 4280` ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `conn:int64`; `4280`]
    ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (nonoverlapping (conn:int64,4280))
     [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832; ea,el;
      tlsb,36; word_sub stackpointer (word(sk + 208)),sk + 208]` MP_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_INSIDE_APART THEN
    MAP_EVERY EXISTS_TAC [`conn:int64`; `4280`; `regions:(int64#num)list`] THEN
    ASM_REWRITE_TAC[CONTAINED_REFL; ALLPAIRS; ALL];
    REWRITE_TAC[ALL] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 1872),40) (conn,4280)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

(* the instance of the theorem of s2n_stuffer_resize for the model with the *)
(* block of the connection carved out                                       *)
let imt_rz_inst_tac =
  MP_TAC(SPECL
   [`word_add conn (word 1872):int64`; `word 0:int32`; `word 0:int64`;
    `word 0:int32`; `word 0:int32`; `g:byte`; `rc:int32`; `wc:int32`;
    `word 0:int32`; `fl:byte`; `0`; `h:H`; `cont:int64#num->num`;
    `FST((alloc:H->num->int64#H) h (val(word 0:int32)))`;
    `SND((alloc:H->num->int64#H) h (val(word 0:int32)))`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `alloc_ib_carve conn 4280 regions`; `align:num`;
    `alloc_ib_repr (heap_repr:H->armstate->bool) live conn 4280`;
    `alloc_ib_live (live:H->(int64#num)list) conn`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_STUFFER_RESIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC;;

(* the antecedent of the instance: the model, its contracts and the apart-  *)
(* ness facts                                                               *)
let imt_rz_hyps_tac =
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_MODEL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_MALLOC_CARVE THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `free:H->int64->H`] THEN
    ASM_REWRITE_TAC[] THEN imt_rz_nov_atom;
    MATCH_MP_TAC ALLOC_IB_FREE_CARVE THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
    ASM_REWRITE_TAC[] THEN imt_rz_nov_atom;
    REWRITE_TAC[LE_REFL];
    imt_rz_pairs_tac;
    imt_rz_list_tac;
    imt_rz_list_tac;
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALLOC_IB_CARVE_INSIDE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALLOC_IB_ALL_SUBRANGE THEN
      MAP_EVERY EXISTS_TAC [`conn:int64`; `4280`] THEN
      ASM_REWRITE_TAC[] THEN imt_rz_list_tac]];;

(* the precondition of the instance at s0 *)
let imt_rz_pre_tac =
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `read W1 s0 = word 0:int32` ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; WORD_ZX_0] THEN
      TRY(CONV_TAC WORD_REDUCE_CONV);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes(word 0:int64,val (word 0:int32))) s0 = 0`
      ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_0; READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ALL (\blk. read (memory :> bytes blk) s0 = cont blk)
       (FILTER (\(q:int64,m:num). ~(q = word 0))
          (alloc_ib_live (live:H->(int64#num)list) conn h))` ASSUME_TAC THENL
     [REWRITE_TAC[alloc_ib_live] THEN MATCH_MP_TAC S2N_IMT_ALL_FILTER THEN
      MATCH_MP_TAC S2N_IMT_ALL_FILTER THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[S2N_WORD_ADD_NEST] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    REWRITE_TAC[alloc_ib_repr] THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* the postcondition: the contents of all the live blocks at s1 (the block *)
(* of the connection is kept by the frame), then the frame                  *)
let imt_rz_conn_tac =
  SUBGOAL_THEN `read (memory :> bytes(conn:int64,4280)) s1 =
                read (memory :> bytes(conn,4280)) s0` ASSUME_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_READ_BYTES_SAME THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `contained (word_add (conn:int64) (word i),1) (conn,4280)`
      ASSUME_TAC THENL
     [MP_TAC(SPECL [`conn:int64`; `4280`;
                    `(word_add (conn:int64) (word i),1)`]
                   ALLOC_IB_BYTES_CONTAINED) THEN
      REWRITE_TAC[ALLOC_IB_MEM_BYTES] THEN DISCH_THEN MATCH_MP_TAC THEN
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC ALLOC_IB_FRAME_KEEPS THEN
    EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [X18]` THEN
    EXISTS_TAC
     `CONS (tlsb:int64,36)
        (CONS (word_sub stackpointer (word(sk + 208)):int64,sk + 208)
          (alloc_ib_carve conn 4280 regions))` THEN
    REWRITE_TAC[ALLOC_IB_REGS_X18_PRESERVE_MEMORY;
                GSYM ALLOC_IB_FRAME_LIST2] THEN
    ASM_REWRITE_TAC[EX; DE_MORGAN_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ALLOC_IB_BYTE_APART THEN
      MAP_EVERY EXISTS_TAC [`conn:int64`; `4280`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALLOC_IB_BYTE_APART THEN
      MAP_EVERY EXISTS_TAC [`conn:int64`; `4280`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALLOC_IB_BLOCK_NOT_CARVED THEN ASM_REWRITE_TAC[]];
    ALL_TAC];;

let imt_rz_blocks_tac =
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `q:int64 = conn` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `m = 4280` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `ALL (\(q,m). q = conn ==> m = 4280)
                        ((live:H->(int64#num)list) h)` THEN
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`conn:int64`; `m:num`]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ALL (\blk. read (memory :> bytes blk) s0 = cont blk)
                     ((live:H->(int64#num)list) h)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(conn:int64,4280)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ALL (\blk. read (memory :> bytes blk) s1 = cont blk)
       (FILTER (\(q:int64,m:num). ~(q = word 0))
          (alloc_ib_live (live:H->(int64#num)list) conn h))` THEN
  REWRITE_TAC[GSYM ALL_MEM; alloc_ib_live; MEM_FILTER] THEN
  DISCH_THEN(MP_TAC o SPEC `(q:int64,m:num)`) THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `ALL (\(p:int64,n:num). ~(p = word 0))
                   ((live:H->(int64#num)list) h)` THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`q:int64`; `m:num`]) THEN
  ASM_REWRITE_TAC[];;

let imt_rz_frame_tac =
  REWRITE_TAC[ALLOC_IB_FRAME_LIST2] THEN
  MATCH_MP_TAC ALLOC_IB_FRAME_WEAKEN THEN
  EXISTS_TAC
   `CONS (tlsb:int64,36)
      (CONS (word_sub stackpointer (word(sk + 208)):int64,sk + 208)
        (alloc_ib_carve conn 4280 regions))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:int64` THEN REWRITE_TAC[EX] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC ALLOC_IB_EX_CARVE_REGIONS THEN
    MAP_EVERY EXISTS_TAC [`conn:int64`; `4280`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ALLOC_IB_FRAME_LIST2] THEN ASM_REWRITE_TAC[]];;

let imt_rz_post_tac =
  SUBGOAL_THEN `~(word_add conn (word 1872):int64 = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `(val(conn:int64) + 1872) MOD 18446744073709551616 =
                  val conn + 1872` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s1:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[alloc_ib_repr] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_cond(concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE
       [ASSUME `~(word_add conn (word 1872):int64 = word 0)`] th))
    else NO_TAC) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN imt_rz_conn_tac THEN imt_rz_blocks_tac;
    imt_rz_frame_tac];;

let S2N_IMT_RZ = prove(S2N_IMT_RZ_STMT,
  imt_rz_start_tac THEN imt_rz_facts_tac THEN imt_rz_inst_tac THENL
   [imt_rz_hyps_tac; imt_rz_pre_tac THEN imt_rz_post_tac]);;


(* ----------------------------------------------------------------------- *)
(* The empty blob of handshake.io: the facts of the invariant.             *)
(* ----------------------------------------------------------------------- *)

let S2N_IMT_HIO_EMPTY = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_hio conn live h ms s /\
     s2n_int_stuffer (word_add conn (word s2n_connection__handshake__io))
                     live h s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s = word 0
     ==> read (memory :> bytes64 (word_add conn
           (word s2n_connection__handshake__io__blob__data))) s = word 0 /\
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__handshake__io__blob__allocated))) s =
         word 0 /\
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__handshake__io__high_water_mark))) s =
         word 0 /\
         bit 1 (read (memory :> bytes8 (word_add conn
           (word s2n_connection__handshake__io__alloced))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hio; s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[S2N_WORD_ADD_NEST] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
    `read (memory :> bytes32 (word_add conn (word 1880))) s = word 0`;
    VAL_WORD_0]) THENL
   [MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC;
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC]]);;


(* ------------------------------------------------------------------------- *)
(* The zone of the call: the callee writes none of the connection, so the    *)
(* zone is the whole block. Its table of transfer lemmas (for states that    *)
(* agree outside the window except on the free bytes of the allocator) and   *)
(* that of the application keys.                                             *)
(* ------------------------------------------------------------------------- *)

let imt_rz_cp = `[(0,4280)]:(num#num)list`;;
let imt_rz_k =
  `[word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
    ka:int64,kl:num; io:int64,iol:num]`;;
let imt_rz_sel = `[1632;1672;1712;1752;1816]:num list`;;
let (imt_rz_tbl, imt_rz_extra, imt_rz_tie, imt_rz_unc) =
  imt_build_table true imt_rz_cp imt_rz_k imt_rz_sel;;

let imt_rz_keys_zc =
  ikh_prove_one imt_rz_cp imt_rz_k imt_rz_sel imt_keys_template;;
let imt_rz_keys_xf = s2n_ikh_xf_build_rio S2N_IMT_KEYS_KEEP imt_rz_keys_zc;;

let imt_done_txt = `s2n_imt_done pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
    cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g`;;

let S2N_IMT_RZ_BLIND_STMT =
  let (vs,hs) = imt_vs_hyps in
  let hs3 = [el 0 hs; el 1 hs; el 2 hs] in
  let dn = s2n_imr_fit vs (mk_comb(imt_done_txt,`s:armstate`)) in
  let dn' = s2n_imr_fit vs (mk_comb(imt_done_txt,`s':armstate`)) in
  let rio = s2n_imr_fit vs
   `!a:int64. ALL (nonoverlapping (a,1))
          [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
           tlsb:int64,libs2n_tls_size] /\
        (ALL (nonoverlapping (a,1)) regions \/
         EX (contained (a,1)) ((live:H->(int64#num)list) (h:H)))
        ==> read (memory :> bytes8 a) (s':armstate) =
            read (memory :> bytes8 a) (s:armstate)` in
  list_mk_forall(vs,
    mk_imp(list_mk_conj (hs3 @ [dn]), mk_forall(`s':armstate`,
      mk_imp(rio,dn'))));;
let () = if frees S2N_IMT_RZ_BLIND_STMT <> []
         then failwith "S2N_IMT_RZ_BLIND_STMT: frees";;


let imt_rz_z = vsubst [imt_rz_cp,`CP:(num#num)list`;
                       imt_rz_k,`K:(int64#num)list`];;
let imt_rz_cpb =
  imt_rz_z `ALL (\p. FST p + SND p <= s2n_connection_size) CP`;;

let imt_rzb_unfold_tac : tactic =
  negw_fl_unfold "s2n_imt_done" [S2N_IMT_DONE_SPLIT] THEN
  negw_fl_unfold "s2n_imt_kc" [s2n_imt_kc] THEN
  negw_fl_unfold "s2n_drv_mem" [s2n_drv_mem];;

let imt_rzb_env_tac : tactic =
  blind_mem_tac THEN
  MP_TAC(SPEC_ALL S2N_NEGW_ZONE_APART2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  MP_TAC(SPEC_ALL S2N_IKH_ENV_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC];;

(* the window (the stack and the thread-local block) is apart from the zone *)
let imt_rzb_zf_tac : tactic =
  SUBGOAL_THEN imt_rz_cpb ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   (imt_rz_z `s2n_ikh_zf (conn:int64) CP K (FILTER (\b. ~(MEM b
       ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H)))
       [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
        tlsb:int64,(libs2n_tls_size:num)]`) ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
       `conn:int64`; imt_rz_cp; imt_rz_k; `live:H->(int64#num)list`;
       `h:H`; `[]:(int64#num)list`;
       `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
         tlsb:int64,(libs2n_tls_size:num)]`] S2N_IKH_ZF_OLD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if negw_has_head "s2n_zf" th
          then MP_TAC(REWRITE_RULE[s2n_zf; ALL] th) THEN
               REWRITE_TAC[s2n_zf; ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC);
        FIRST_ASSUM(fun th ->
          if is_comb(concl th) && ikh_head_is "ALL" (concl th) &&
             can (find_term (fun t -> t = `blocked:int64`)) (concl th) &&
             ikh_has_const "nonoverlapping" (concl th)
          then MP_TAC(REWRITE_RULE[ALL] th) THEN
               REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ALL; MEM; s2n_negw_known] THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the zone is made of regions apart from the regions of the allocator or *)
(* in live blocks                                                          *)
let imt_rzb_zrio_tac : tactic =
  SUBGOAL_THEN
   (imt_rz_z `ALL (\z:int64#num. ALL (nonoverlapping z) regions \/
        EX (contained z) ((live:H->(int64#num)list) (h:H)))
      (s2n_ikh_zone (conn:int64) CP K (FILTER (\b. ~(MEM b
         ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H))))`)
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; imt_rz_cp; imt_rz_k;
       `FILTER (\b. ~(MEM b ([]:(int64#num)list)))
          ((live:H->(int64#num)list) (h:H))`;
       `regions:(int64#num)list`; `(live:H->(int64#num)list) (h:H)`]
       S2N_IKH_ZONE_RIO) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if aconv (concl th) imt_rz_cpb
                              then ACCEPT_TAC th else NO_TAC);
        FIRST_ASSUM(fun th -> if aconv (concl th)
           `MEM (conn:int64,s2n_connection_size)
              ((live:H->(int64#num)list) (h:H))` then ACCEPT_TAC th
           else NO_TAC);
        FIRST_ASSUM(fun th ->
          if negw_has_head "s2n_srv_env_hyp" th
          then MP_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
                 s2n_srv_apart_fixed; ALLPAIRS; ALL_APPEND; ALL] th) THEN
               REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC);
        REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the package of the facts about the blocks, and the stuffers *)
let imt_rzb_pkg_tac : tactic =
  SUBGOAL_THEN
   (imt_rz_z `s2n_ikh_pkg (conn:int64) CP K (FILTER (\b. ~(MEM b
      ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H)))
      [1632;1672;1712;1752;1816] (pc:num) (ka:int64) (kl:num) (cfg:tls_cfg)
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (s:armstate)`)
     ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `cfg:tls_cfg`;
        `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `conn:int64`;
        imt_rz_cp; imt_rz_k; `live:H->(int64#num)list`; `h:H`;
        `[]:(int64#num)list`; imt_rz_sel; `s:armstate`] S2N_IKH_PKG_OF) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun hp -> if negw_has_head "s2n_int_heap" hp
                    then ACCEPT_TAC hp else NO_TAC);
        REWRITE_TAC[MEM]; REWRITE_TAC[MEM]; REWRITE_TAC[MEM];
        REWRITE_TAC[ALL];
        REWRITE_TAC[s2n_ikh_apart; ALL]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_hio" th
    then MP_TAC(MATCH_MP S2N_IKH_HIO_FACTS th) THEN STRIP_TAC
    else NO_TAC) THEN
  SUBGOAL_THEN `s2n_iwf_bufs (conn:int64) (live:H->(int64#num)list) (h:H)
                  (s:armstate)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_int_bufs" th
      then MP_TAC(REWRITE_RULE[S2N_IWF_BUFS_SPLIT] th) THEN STRIP_TAC
           THEN FIRST_ASSUM ACCEPT_TAC
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_hsl_int_bufs_nohio (conn:int64)
                  (live:H->(int64#num)list) (h:H) (s:armstate)`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_int_bufs" th
      then MP_TAC(REWRITE_RULE[S2N_HSL_INT_BUFS_SPLIT] th) THEN STRIP_TAC
           THEN FIRST_ASSUM ACCEPT_TAC
      else NO_TAC);
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_iwf_bufs" th
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE [s2n_iwf_bufs; ALL; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  SUBGOAL_THEN `ALL (\hb:int64#num. ~(FST hb = word 0)) ([]:(int64#num)list)`
    ASSUME_TAC THENL [REWRITE_TAC[ALL]; ALL_TAC] THEN
  ASSUME_TAC(SPEC `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`
               S2N_IMT_MS_CH_SID_LEN);;

let imt_rz_tie_th = match imt_rz_tie with Some th -> th
                    | None -> failwith "imt_rz_tie";;
let imt_rzb_final : tactic = fun (asl,w) ->
  (if ikh_head_is "s2n_rel_keys" w then S2N_XFER_TAC imt_rz_keys_xf
   else if ikh_head_is "tls_inv_abs" w || ikh_head_is "tls_head_ok" w
   then FIRST_ASSUM ACCEPT_TAC
   else imt_final_tac imt_rz_tbl imt_rz_extra imt_rz_tie_th) (asl,w);;


let S2N_IMT_RZ_BLIND = prove(S2N_IMT_RZ_BLIND_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  imt_rzb_unfold_tac THEN imt_rzb_env_tac THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  imt_rzb_zf_tac THEN imt_rzb_zrio_tac THEN imt_rzb_pkg_tac THEN
  REWRITE_TAC[S2N_IMT_DONE_SPLIT; s2n_imt_kc; s2n_drv_mem] THEN
  REPEAT CONJ_TAC THEN imt_rzb_final);;


let s2n_imt_rz_thm =
  SPECL [`conn:int64`; `bg:byte`; `rc:int32`; `wc:int32`; `fl:byte`;
         `h:H`; `cont:int64#num->num`; `pc:num`; `returnaddress:int64`;
         `stackpointer:int64`; `sk:num`; `regions:(int64#num)list`;
         `align:num`; `heap_repr:H->armstate->bool`;
         `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
         `free:H->int64->H`; `imp "malloc":int64`; `imp "free":int64`;
         `imp "__tls_get_addr":int64`; `imp "memset":int64`;
         `imp "memmove":int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
        S2N_IMT_RZ;;

let S2N_IMT_RESIZE_INTRO_TAC =
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
  THEN S2N_IMW_ENV_TAC THEN
  GHOST_INTRO_TAC `bg:byte`
    `read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable)))` THEN
  GHOST_INTRO_TAC `rc:int32`
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__read_cursor)))` THEN
  GHOST_INTRO_TAC `wc:int32`
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__write_cursor)))` THEN
  GHOST_INTRO_TAC `fl:byte`
    `read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__alloced)))` THEN
  MATCH_MP_TAC (ISPEC `\s:armstate. \blk:int64#num.
                         read (memory :> bytes blk) s`
                       S2N_IMT_ENSURES_GHOST) THEN
  X_GEN_TAC `cont:int64#num->num` THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BETA_CONV));;

let imt_rz_stk_sub =
  MATCH_MP_TAC S2N_IMT_SUB_NOV THEN
  EXISTS_TAC `(word_sub (stackpointer:int64) (word(sk + n)),sk + n)` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN FIRST_ASSUM ACCEPT_TAC)]];;
let imt_rs_atom =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN FIRST_ASSUM ACCEPT_TAC);
         imt_rz_stk_sub;
         (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN imt_rz_stk_sub)];;

(* the facts of the entry state: the invariant, the empty blob of          *)
(* handshake.io, the GOT slots, the sub-window of the callee               *)
let imt_rs_facts_tac =
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_imt_done" th
    then STRIP_ASSUME_TAC(REWRITE_RULE[S2N_IMT_DONE_SPLIT] th)
    else NO_TAC) THEN
  S2N_IMT_GOT_TAC THEN
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_imt_kc" th && rand(concl th) = `s:armstate`
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[s2n_imt_kc; s2n_drv_mem] th))
    else NO_TAC) THEN
  SUBGOAL_THEN `MEM (conn:int64,s2n_connection_size)
                  ((live:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if hsl_is_app "s2n_srv_heap" th
      then ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_srv_heap] th))
      else NO_TAC);
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_int_bufs" th
    then ASSUME_TAC(CONJUNCT2(REWRITE_RULE[S2N_HSL_INT_BUFS_SPLIT] th))
    else NO_TAC) THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `tls_ev_msgs (tls_g_tr g)`; `s:armstate`]
               S2N_IMT_HIO_EMPTY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `bit 1 (fl:byte)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `fl:byte`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_sub (stackpointer:int64) (word(sk + 208)),
                           sk + 208)
                  (word_sub stackpointer (word(sk + n)),sk + n)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [UNDISCH_TAC `240 <= n` THEN ARITH_TAC;
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `sk + n <= val(stackpointer:int64)` THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
    ALL_TAC];;


let imt_rs_sub_regions =
  MATCH_MP_TAC ALLOC_IB_ALL_SUBRANGE THEN
  MAP_EVERY EXISTS_TAC [`word_sub (stackpointer:int64) (word(sk + n))`;
                        `sk + n`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];;
let imt_rs_cont_tac =
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `blk:int64#num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `cont:int64#num->num`)) THEN
  BETA_TAC THEN REFL_TAC;;
let imt_rs_close : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (REWRITE_TAC[ALLPAIRS; ALL] THEN REPEAT CONJ_TAC THEN
          FIRST [FIRST_ASSUM ACCEPT_TAC; imt_rs_sub_regions] THEN NO_TAC);
         (REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN imt_rs_atom THEN NO_TAC);
         imt_rs_cont_tac];;

let imt_rz_ant_tac =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN imt_rs_facts_tac THEN REPEAT CONJ_TAC THEN imt_rs_close;;

(* the states agree outside the window, except on free bytes of regions *)
let imt_rz_agree_tac =
  SUBGOAL_THEN
   `!a:int64. ALL (nonoverlapping (a,1))
        [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
         tlsb:int64,36] /\
      (ALL (nonoverlapping (a,1)) regions \/
       EX (contained (a,1)) ((live:H->(int64#num)list) (h:H)))
      ==> read (memory :> bytes8 a) (s':armstate) =
          read (memory :> bytes8 a) (s:armstate)` ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN STRIP_TAC THENL
     [SUBGOAL_THEN `nonoverlapping (a:int64,1)
         (word_sub (stackpointer:int64) (word(sk + 208)),sk + 208)`
        ASSUME_TAC THENL
       [MATCH_MP_TAC S2N_IMT_NOV_SYM THEN MATCH_MP_TAC S2N_IMT_SUB_NOV THEN
        EXISTS_TAC `(word_sub (stackpointer:int64) (word(sk + n)),sk + n)` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC S2N_IMT_NOV_SYM THEN
          UNDISCH_TAC `ALL (nonoverlapping (a:int64,1))
            [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
             tlsb:int64,36]` THEN REWRITE_TAC[ALL] THEN
          DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT1 th))];
        ALL_TAC] THEN
      MP_TAC(SPECL [`CONS (tlsb:int64,36)
                       (CONS (word_sub (stackpointer:int64)
                                (word(sk + 208)),sk + 208) regions)`;
                    `a:int64`; `s:armstate`; `s':armstate`]
                   (CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP))) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
           [UNDISCH_TAC `ALL (nonoverlapping (a:int64,1))
              [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
               tlsb:int64,36]` THEN REWRITE_TAC[ALL] THEN
            DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT2 th));
            FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
          FIRST_ASSUM(fun th -> if hsl_is_w'_frame th
            then MP_TAC(REWRITE_RULE[ALLOC_IB_FRAME_LIST2; GSYM SEQ_ASSOC] th)
            else NO_TAC) THEN
          DISCH_THEN ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        match concl th with Comb(Comb(Const("EX",_),_),_) -> true
                          | _ -> false)) THEN
      REWRITE_TAC[GSYM EX_MEM] THEN
      DISCH_THEN(X_CHOOSE_THEN `blk:int64#num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC S2N_IMT_BYTE_IN_BLOCK THEN EXISTS_TAC `blk:int64#num` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        match concl th with
          Comb(Comb(Const("ALL",_),_),_) ->
            can (find_term (fun t -> t = `s':armstate`)) (concl th) &&
            can (find_term (fun t -> t = `cont:int64#num->num`)) (concl th)
        | _ -> false)) THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `blk:int64#num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
          rand(concl th) = `cont:int64#num->num`
        then SUBST1_TAC(SYM th) else NO_TAC) THEN
      BETA_TAC THEN REFL_TAC];
    ALL_TAC];;


let imt_rz_blind_tac =
  MP_TAC(s2n_imw_spec S2N_IMT_RZ_BLIND ["P",imwP; "s",`s:armstate`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  hsl_with_asm hsl_is_agree (fun ag ->
    DISCH_THEN(fun bth -> ASSUME_TAC(MP (SPEC `s':armstate` bth) ag)));;

let imt_rz_ea_tac =
  MP_TAC(SPECL [`CONS (tlsb:int64,36)
                   (CONS (word_sub (stackpointer:int64)
                            (word(sk + 208)),sk + 208) regions)`;
                `ea:int64`; `el:num`; `s:armstate`; `s':armstate`]
               S2N_HSL_FRAME_BYTES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN imt_rs_atom;
      FIRST_ASSUM(fun th -> if hsl_is_w'_frame th
        then MP_TAC(REWRITE_RULE[ALLOC_IB_FRAME_LIST2; GSYM SEQ_ASSOC] th)
        else NO_TAC) THEN
      DISCH_THEN ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let imt_rz_frame_fin_tac =
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> hsl_is_w'_frame th) asl) in
    let c' = rator(rator(concl cth)) in
    let cwin = subst [`(word_sub (stackpointer:int64) (word (sk + n)),sk + n)`,
                      `(word_sub (stackpointer:int64) (word (sk + 208)),
                        sk + 208)`] c' in
    let sub = mk_comb(mk_comb(hsl_subsumed_tm, c'), cwin) in
    let stack_elem_tac =
      MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
      MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
      REWRITE_TAC[GSYM contained] THEN FIRST_ASSUM ACCEPT_TAC in
    SUBGOAL_THEN sub ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
         [MATCH_ACCEPT_TAC SUBSUMED_REFL; stack_elem_tac];
        MATCH_ACCEPT_TAC SUBSUMED_REFL];
      ALL_TAC]) THEN
  W(fun (asl,w) ->
    let fc = rator(rator w) in
    let cth = snd(find (fun (_,th) -> hsl_is_w'_frame th) asl) in
    let sub1 = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(concl th)))) = "subsumed"
      with Failure _ -> false) asl) in
    let cwin = rand(concl sub1) in
    let sub2 = mk_comb(mk_comb(hsl_subsumed_tm, cwin), fc) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    SUBGOAL_THEN sub2 (fun sth ->
      ACCEPT_TAC (MATCH_MP S2N_HSL_SUBSUME_APPLY
        (CONJ (MATCH_MP S2N_HSL_SUBSUME_APPLY (CONJ cth sub1)) sth))) THEN
    ALLOC_SUBSUMED_TAC idem);;


(* ------------------------------------------------------------------------- *)
(* The lift.                                                                 *)
(* ------------------------------------------------------------------------- *)

let imt_rz_after_tac =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  imt_rs_facts_tac THEN imt_rz_agree_tac THEN imt_rz_blind_tac THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; imt_rz_ea_tac];
    imt_rz_frame_fin_tac];;

let S2N_IMT_RESIZE_TAC =
  S2N_IMT_RESIZE_INTRO_TAC THEN HSL_LIFT_TAC s2n_imt_rz_thm THEN
  CONJ_TAC THENL [imt_rz_ant_tac; imt_rz_after_tac];;

let S2N_IMR_RESIZE = prove(S2N_IMR_RESIZE_STMT, S2N_IMT_RESIZE_TAC);;
