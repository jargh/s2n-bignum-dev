(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the statements of s2n_hsl_ch_carve_spec.ml: the carving of the  *)
(* connection and the configuration out of the model of the allocator for    *)
(* the chain of the ClientHello, the heap at the exit, and the frame. The    *)
(* lemmas S2N_HCH_TWO_BLOCKS, _EX_BOUND, _UNIQ, _MODEL_LIVE, _CARVES_OK,     *)
(* _WRITE_READ, _REGS_MC, _MAP_KEEPS and _ABI_KEEPS are the helpers.         *)
(* S2N_HCH_MAP_KEEPS and S2N_HCH_ABI_KEEPS give the hypotheses of            *)
(* S2N_HCH_FRAME_REGS for the frame of a list of memory regions and for      *)
(* MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI.                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_carve_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Two live blocks of different sizes: different and apart.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_TWO_BLOCKS = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s
    (b:int64) bn (c:int64) cn.
    allocator_model regions align heap_repr live alloc free /\
    ALL (nonoverlapping (word 0,1)) regions /\ 0 < bn /\
    heap_repr h s /\ MEM (b,bn) (live h) /\ MEM (c,cn) (live h) /\
    ~(cn = bn)
    ==> ~(c = b) /\ nonoverlapping (c,cn) (b,bn)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `b:int64`; `bn:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:int64`; `cn:num`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:int64`; `cn:num`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `c:int64 = b` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* A region inside a region of the model, whose bounds do not wrap           *)
(* around, does not wrap around.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_EX_BOUND = prove
 (`!(regions:(int64#num)list) (p:int64) n.
     ALL (nonoverlapping (word 0,1)) regions /\
     ALL (\(a:int64,l:num). val a + l < 2 EXP 64) regions /\
     EX (contained (p,n)) regions
     ==> val p + n < 2 EXP 64`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `n:num`] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `l:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THENL
   [ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      MP_TAC(ISPEC `p:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64];
      MP_TAC(SPECL [`p:int64`; `n:num`; `a:int64`; `l:num`]
                   ALLOC_IB_CONTAINED_SIMPLE) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `nonoverlapping (word 0:int64,1) (a,l)` THEN
          REWRITE_TAC[ALLOC_IB_NOWRAP];
          ASM_ARITH_TAC];
        ASM_ARITH_TAC]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The entry: the model with the connection and the configuration            *)
(* carved out.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_CARVE = prove(S2N_HCH_CARVE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `conn:int64`; `s2n_connection_size:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `config:int64`; `s2n_config_size:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `conn:int64`; `s2n_connection_size:num`;
                `config:int64`; `s2n_config_size:num`] S2N_HCH_TWO_BLOCKS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(conn:int64 = config)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `~(config:int64 = conn)`))
    THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_hsee_carves_ok [conn:int64,s2n_connection_size;
                        config:int64,s2n_config_size]` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_hsee_carves_ok; FST; SND] THEN
    REPEAT CONJ_TAC THEN FIRST [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (ea:int64,el:num))
        [conn:int64,s2n_connection_size; config:int64,s2n_config_size]`
   ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN CONJ_TAC THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`[conn:int64,s2n_connection_size;
                  config:int64,s2n_config_size]`;
                `f:int64`; `g:int64`; `ea:int64`; `el:num`; `ev:num`;
                `sk:num`; `regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`]
    S2N_HSEE_CARVES_MODEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_MALLOC_OLD THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `free:H->int64->H`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_FREE_OLD THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`[conn:int64,s2n_connection_size;
                    config:int64,s2n_config_size]`;
                  `heap_repr:H->armstate->bool`;
                  `live:H->(int64#num)list`; `h:H`; `s:armstate`]
            S2N_HSEE_CARVES_REPR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MAP; FST; PAIRWISE; ALL] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ALL]];
    MP_TAC(SPECL [`[conn:int64,s2n_connection_size;
                    config:int64,s2n_config_size]`;
                  `regions:(int64#num)list`]
            S2N_HSEE_CARVES_ALL_EX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_ALL THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `l:num`] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `a:int64`; `l:num`]
            S2N_HCH_EX_BOUND) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`[conn:int64,s2n_connection_size;
                    config:int64,s2n_config_size]`;
                  `regions:(int64#num)list`; `word 0:int64`; `1`]
            S2N_HSEE_CARVES_APART) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`[conn:int64,s2n_connection_size;
                    config:int64,s2n_config_size]`;
                  `regions:(int64#num)list`; `ea:int64`; `el:num`]
            S2N_HSEE_CARVES_APART) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`[conn:int64,s2n_connection_size;
                    config:int64,s2n_config_size]`;
                  `regions:(int64#num)list`; `conn:int64`;
                  `s2n_connection_size:num`] S2N_HSEE_CARVES_BLOCK) THEN
    ASM_REWRITE_TAC[MEM; PAIR_EQ];
    MP_TAC(SPECL [`[conn:int64,s2n_connection_size;
                    config:int64,s2n_config_size]`;
                  `regions:(int64#num)list`; `config:int64`;
                  `s2n_config_size:num`] S2N_HSEE_CARVES_BLOCK) THEN
    ASM_REWRITE_TAC[MEM; PAIR_EQ];
    ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The live blocks of a represented state: no two have the same              *)
(* pointer, and the blocks of the carved model are the live blocks           *)
(* but the carved ones.                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_UNIQ = prove
 (`!(l:(int64#num)list) (a:int64) m k.
     PAIRWISE (\(p:int64,m:num) (q:int64,n:num). ~(p = q)) l /\
     MEM (a,m) l /\ MEM (a,k) l ==> m = k`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m:num = k` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\(p:int64,m:num) (q:int64,n:num). ~(p = q)`;
                 `l:(int64#num)list`; `(a:int64,m:num)`; `(a:int64,k:num)`]
          ALLOC_IB_PAIRWISE_MEM) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[]);;

let S2N_HCH_MODEL_LIVE = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> ALL (\(p:int64,n:num). ~(p = word 0) /\ aligned align p /\
                                EX (contained (p,n)) regions) (live h) /\
         PAIRWISE nonoverlapping (live h) /\
         PAIRWISE (\(p:int64,m:num) (q:int64,n:num). ~(p = q)) (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:H`; `s:armstate`] o
    check (fun th -> is_forall(concl th) &&
                     can (find_term (fun t -> is_const t &&
                            fst(dest_const t) = "PAIRWISE")) (concl th))) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCH_BLOCKS = prove(S2N_HCH_BLOCKS_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_HCH_BLOCKS_OF; MEM_FILTER; S2N_HSEE_CARVES_LIVE; MAP; FST;
              MEM] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC TAUT);;


(* ------------------------------------------------------------------------- *)
(* The exit: the heap of the post of the chain in the original model.        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_EXIT = prove(S2N_HCH_EXIT_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the model facts at the entry *)
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] S2N_HCH_MODEL_LIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* conn and config are different *)
  SUBGOAL_THEN `~(conn:int64 = config)` ASSUME_TAC THENL
   [DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(SPECL [`(live:H->(int64#num)list) h`; `conn:int64`;
                  `s2n_connection_size:num`; `s2n_config_size:num`]
            S2N_HCH_UNIQ) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* the state at the exit in the carved model *)
  SUBGOAL_THEN
   `s2n_hsee_carves_repr heap_repr live [conn:int64,s2n_connection_size;
                                         config:int64,s2n_config_size]
      (h1:H) (s1:armstate) /\
    MEM (p:int64,n:num)
        (s2n_hsee_carves_live live [conn:int64,s2n_connection_size;
                                    config:int64,s2n_config_size] h1)`
   STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "alloc_ib_repr")) (concl th)
      then ACCEPT_TAC(REWRITE_RULE[alloc_ib_repr] th) else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `heap_repr (h1:H) (s1:armstate) /\
    ALL (\x. MEM x ((live:H->(int64#num)list) h1))
        [conn:int64,s2n_connection_size; config:int64,s2n_config_size]`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`[conn:int64,s2n_connection_size;
                    config:int64,s2n_config_size]`;
                  `heap_repr:H->armstate->bool`;
                  `live:H->(int64#num)list`; `h1:H`; `s1:armstate`]
            S2N_HSEE_CARVES_REPR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MAP; FST; PAIRWISE; ALL] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> FIRST_ASSUM(fun a -> ACCEPT_TAC(EQ_MP th a)))];
    ALL_TAC] THEN
  (* the model facts at the exit *)
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h1:H`; `s1:armstate`] S2N_HCH_MODEL_LIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `ALL (\x. MEM x ((live:H->(int64#num)list) h1))
        [conn:int64,s2n_connection_size; config:int64,s2n_config_size]` THEN
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ALL (\x. MEM x ((live:H->(int64#num)list) h1))
        [conn:int64,s2n_connection_size; config:int64,s2n_config_size]` THEN
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `MEM (p:int64,n:num)
        (s2n_hsee_carves_live live [conn:int64,s2n_connection_size;
                                    config:int64,s2n_config_size] (h1:H))` THEN
    REWRITE_TAC[S2N_HSEE_CARVES_LIVE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC] THEN
  (* the blocks of the entry that are still live *)
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`b1:int64`; `b2:num`] THEN
  REWRITE_TAC[FST] THEN STRIP_TAC THEN
  ASM_CASES_TAC `b1:int64 = conn` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`(live:H->(int64#num)list) h`; `conn:int64`; `b2:num`;
                  `s2n_connection_size:num`] S2N_HCH_UNIQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ALL (\x. MEM x ((live:H->(int64#num)list) h1))
        [conn:int64,s2n_connection_size; config:int64,s2n_config_size]` THEN
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `b1:int64 = config` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`(live:H->(int64#num)list) h`; `config:int64`; `b2:num`;
                  `s2n_config_size:num`] S2N_HCH_UNIQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ALL (\x. MEM x ((live:H->(int64#num)list) h1))
        [conn:int64,s2n_connection_size; config:int64,s2n_config_size]` THEN
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* b is one of the blocks that the chain keeps *)
  FIRST_X_ASSUM(MP_TAC o SPEC `(b1:int64,b2:num)` o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "S2N_HCH_BLOCKS_OF")) (concl th))) THEN
  REWRITE_TAC[S2N_HCH_BLOCKS; FST] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[alloc_ib_live; MEM_FILTER; S2N_HSEE_CARVES_LIVE] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[] THEN STRIP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The frame: the callee-saved registers and the stack pointer that the      *)
(* statement of s2n_establish_session lets change, and keeps.                *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_WRITE_READ = prove
 (`!(c:(S,A)component) (d:(S,B)component) y t.
     extensionally_valid_component c /\ orthogonal_components c d
     ==> write c (read c t) (write d y t) = write d y t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `read (c:(S,A)component) (t:S) =
                read c (write (d:(S,B)component) y t)` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th ->
      ACCEPT_TAC(SPEC `write (d:(S,B)component) y (t:S)`
        (CONJUNCT1(CONJUNCT2(REWRITE_RULE[extensionally_valid_component]
           (check (fun th -> concl th = `extensionally_valid_component
                                         (c:(S,A)component)`) th)))))) ]);;

let S2N_HCH_REGS_MC_W =
  map (fun c ->
    let th = SPEC_ALL(ISPECL [c; `X18:(armstate,int64)component`]
                         S2N_HCH_WRITE_READ) in
    let ant = lhand(concl th) in
    MP th (CONJ (EXTENSIONALLY_VALID_COMPONENT_CONV (lhand ant))
                (ORTHOGONAL_COMPONENTS_CONV (rand ant))))
   [`X19`; `X20`; `X29`; `X30`; `SP`];;

let S2N_HCH_REGS_MC = prove
 (`!t t'. MAYCHANGE [X18; X19; X20; X29; X30; SP] t t' /\
          read X19 t' = read X19 t /\ read X20 t' = read X20 t /\
          read X29 t' = read X29 t /\ read X30 t' = read X30 t /\
          read SP t' = read SP t
          ==> MAYCHANGE [X18] t t'`,
  REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "write"
     with _ -> false))) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV)) THEN
  EXISTS_TAC `y:int64` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC S2N_HCH_REGS_MC_W);;


let S2N_HCH_FRAME_REGS = prove(S2N_HCH_FRAME_REGS_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let r1p,rest = CONJ_PAIR th in
    let mmp,rest = CONJ_PAIR rest in
    let sq,rest = CONJ_PAIR rest in
    let es = CONJUNCTS rest in
    MP_TAC sq THEN REWRITE_TAC[seq] THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:armstate` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `s2:armstate`
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
    let r1 = CONJUNCTS(MP (SPECL [`s:armstate`; `s1:armstate`] r1p)
               (ASSUME `(R1:armstate->armstate->bool) s s1`))
    and mm = CONJUNCTS(MP (SPECL [`s2:armstate`; `s':armstate`] mmp)
               (ASSUME `(MM:armstate->armstate->bool) s2 s'`)) in
    let eqs = map2 (fun (r,m) e -> TRANS (TRANS (SYM m) e) (SYM r))
                (zip r1 mm) es in
    ASSUME_TAC(end_itlist CONJ eqs)) THEN
  REWRITE_TAC[seq] THEN EXISTS_TAC `s1:armstate` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `s2:armstate` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`s1:armstate`; `s2:armstate`] S2N_HCH_REGS_MC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC]);;


(* ------------------------------------------------------------------------- *)
(* The carved regions are inside the regions of the model.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_CARVES_OK = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free
    (conn:int64) (config:int64) (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\
     ALL (nonoverlapping (word 0,1)) regions /\
     heap_repr h s /\
     MEM (conn,s2n_connection_size) (live h) /\
     MEM (config,s2n_config_size) (live h)
     ==> s2n_hsee_carves_ok [conn,s2n_connection_size;
                             config,s2n_config_size]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `conn:int64`; `s2n_connection_size:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `config:int64`; `s2n_config_size:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  REWRITE_TAC[s2n_hsee_carves_ok; FST; SND] THEN
  REPEAT CONJ_TAC THEN FIRST [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);;


let S2N_HCH_REGIONS_EX = prove(S2N_HCH_REGIONS_EX_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HSEE_CARVES_ALL_EX THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HCH_CARVES_OK THEN
  MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `h:H`; `s:armstate`] THEN ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The frames of the regions and of the registers permitted by the           *)
(* ABI keep the registers X19, X20, X29, X30 and SP.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_MAP_KEEPS = prove
 (`!(l:(int64#num)list) a b.
     MAYCHANGE (MAP (\r. memory :> bytes r) l) a b
     ==> read X19 b = read X19 a /\ read X20 b = read X20 a /\
         read X29 b = read X29 a /\ read X30 b = read X30 a /\
         read SP b = read SP a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN
  W(fun (asl,w) ->
      let c = rand(rator(lhs w)) in
      MP_TAC(ISPECL [c; `MAP (\r. memory :> bytes r) (l:(int64#num)list)`;
                     `a:armstate`; `b:armstate`]
                    MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[ALL_MAP; o_DEF] THEN
        REWRITE_TAC[GSYM ALL_MEM] THEN
        REPEAT STRIP_TAC THEN CONV_TAC ORTHOGONAL_COMPONENTS_CONV;
        DISCH_THEN ACCEPT_TAC]));;


let hch_seq_tac =
  MATCH_MP_TAC(prove
   (`!(c:(armstate,A)component) R1 R2.
       (!s s'. R1 s s' ==> read c s' = read c s) /\
       (!s s'. R2 s s' ==> read c s' = read c s)
       ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
    REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC;;

let hch_keep_tac (asl,w) =
  let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
  let mth = find (fun th -> match concl th with
      Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
    | _ -> false) (map snd asl) in
  let cs = rand(rator(rator(concl mth))) in
  let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
  let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
  ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w);;

let S2N_HCH_ABI_KEEPS = prove
 (`!a b. MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI a b
         ==> read X19 b = read X19 a /\ read X20 b = read X20 a /\
             read X29 b = read X29 a /\ read X30 b = read X30 a /\
             read SP b = read SP a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN
  UNDISCH_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI a b` THEN
  SPEC_TAC(`b:armstate`,`b:armstate`) THEN
  SPEC_TAC(`a:armstate`,`a:armstate`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT hch_seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN hch_keep_tac);;
