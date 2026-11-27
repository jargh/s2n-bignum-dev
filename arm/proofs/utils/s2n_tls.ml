(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tactics for the proofs about the code of s2n-tls's libs2n.so (see         *)
(* s2n_tls/README.md), loaded at an address pc that is a multiple of 4096.   *)
(* Most of them are those of arm/proofs/utils/wireguard.ml and               *)
(* arm/proofs/wireguard/contracts.ml on the wireguard branch (themselves     *)
(* after LIBC_PLT_TAC and LIBC_CALL_TAC of the mlkem-arm branch), renamed.   *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/utils/s2n_tls_image.ml";;

(* ------------------------------------------------------------------------- *)
(* Addresses in the image when it is at a multiple of 4096: S2N_ADRP_TAC     *)
(* puts the pages computed by ADRP in the assumptions, word_and (word (pc +  *)
(* k)) (word 0xFFFFFFFFFFFFF000), into the form word_add (word pc) (word p)  *)
(* with the page p of k, using the assumption aligned 4096 (word pc), and    *)
(* S2N_ADDR_CONV puts a sum of offsets from pc into the form word (pc + n).  *)
(* ------------------------------------------------------------------------- *)

let S2N_ADRP_TAC =
  let mask = `word 0xFFFFFFFFFFFFF000:int64` in
  let is_page t =
    match t with
      Comb(Comb(Const("word_and",_),
                Comb(Const("word",_),
                     Comb(Comb(Const("+",_),Var("pc",_)),k))),m)
        -> m = mask && is_numeral k
    | _ -> false in
  W(fun (asl,w) ->
    let ath = snd(find (fun (_,th) ->
                concl th = `aligned 4096 (word pc:int64)`) asl) in
    let pth = GEN_ALL(CONJUNCT1(SPEC_ALL(MATCH_MP PAGE_ADD_ALIGNED
                (REWRITE_RULE[ALIGNED_4096_WORD_AND] ath)))) in
    let conv t =
      if is_page t then
        (LAND_CONV(REWR_CONV WORD_ADD) THENC REWR_CONV pth THENC
         RAND_CONV WORD_REDUCE_CONV) t
      else failwith "S2N_ADRP_TAC" in
    let rule th =
      if can (find_term is_page) (concl th) then
        CONV_RULE(ONCE_DEPTH_CONV conv THENC
                  ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) th
      else th in
    RULE_ASSUM_TAC rule);;

let S2N_ADDR_CONV =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; WORD_ADD_0] THENC
  REWRITE_CONV[GSYM WORD_ADD] THENC NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The GOT entry for a function g in the state s, with the address in the    *)
(* form word(pc + got_g) of the preconditions, from the fact with the form   *)
(* word_add (word pc) (word got_g) that the simulation of the PLT stubs      *)
(* uses (GOT_ENTRY_TAC of the wireguard branch).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_GOT_ENTRY_TAC got s =
  let eqth = SPECL [`pc:num`; got] (INST_TYPE [`:64`,`:N`] WORD_ADD) in
  let l = list_mk_comb(`read:(armstate,int64)component->armstate->int64`,
            [mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                                   (int64->byte,int64)component->
                                   (armstate,int64)component`,`memory`),
                     mk_comb(`bytes64:int64->(int64->byte,int64)component`,
                             rhs(concl eqth))); s]) in
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = l
    then ASSUME_TAC(REWRITE_RULE[GSYM eqth] th)
    else failwith "S2N_GOT_ENTRY_TAC");;

(* ------------------------------------------------------------------------- *)
(* Simulating a call of a function outside the image. S2N_PLT_TAC execth k  *)
(* does the four steps of the PLT stub after the "bl" at step k, after       *)
(* which the PC is the address read from the GOT, which must be in the form  *)
(* read (memory :> bytes64 (word_add (word pc) (word n))) s = f in the       *)
(* assumptions. Then S2N_CALL_TAC name execth ilist (k + 5) uses the         *)
(* contract, which must be an assumption with that label, unfolded to       *)
(* |- !args. P ==> ensures ..., with the arguments ilist, to reach the state *)
(* at step k + 5, where the call has returned.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PLT_TAC execth k =
  ARM_STEPS_TAC execth [k + 1] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC execth ((k + 2)--(k + 4));;

let S2N_VAL_WORD_NUMERAL_CONV tm =
  match tm with
    Comb(Const("val",_),Comb(Const("word",_),n)) when is_numeral n ->
      WORD_REDUCE_CONV tm
  | _ -> failwith "S2N_VAL_WORD_NUMERAL_CONV";;

let S2N_CONTRACT_SIM_TAC execth contract_th =
  fun ilist0 n ->
    let sname' = "s"^string_of_int n in
    let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    MP_TAC(SPECL ilist contract_th) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    TRY(ASM_REWRITE_TAC[C_ARGUMENTS] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC);;

let S2N_CALL_TAC name execth ilist n =
  REMOVE_THEN name (fun th ->
    S2N_CONTRACT_SIM_TAC execth th ilist n THEN LABEL_TAC name th);;

(* ------------------------------------------------------------------------- *)
(* The simulation computes the addresses of loads relative to pc as          *)
(* word_add (word pc) (word n), while preconditions state facts about memory *)
(* at word (pc + n). S2N_PCREL_MEMORY_TAC adds, for each assumption          *)
(* read (memory :> c (word (pc + n))) s = v with a numeral n, the same fact *)
(* with the address word_add (word pc) (word n), so that loads from there    *)
(* find their values.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_PCREL_MEMORY_TAC =
  let wth = INST_TYPE [`:64`,`:N`] WORD_ADD in
  let conv t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),k))
        when is_numeral k -> REWR_CONV wth t
    | _ -> failwith "S2N_PCREL_MEMORY_TAC" in
  let is_memfact tm =
    is_eq tm &&
    (match lhand tm with
       Comb(Comb(Const("read",_),
                 Comb(Comb(Const(":>",_),Const("memory",_)),_)),_) -> true
     | _ -> false) &&
    can (find_term (fun t -> can conv t)) (lhand tm) in
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      if is_memfact (concl th)
      then ASSUME_TAC(CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV conv)) th)
      else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* Simulating a call of a function in the image: ARM_SUBROUTINE_SIM_TAC of   *)
(* arm/proofs/arm.ml for a callee in the same image at the same pc, so that  *)
(* the callee's precondition that the image is loaded is the caller's own    *)
(* (no sub-program rule, which would need the image as one byte list), and   *)
(* with the theorem lenth for the length of the image (from                 *)
(* s2n_image_length) instead of LENGTH_CONV. S2N_SUBROUTINE_SIM_TAC         *)
(* (lenth,execth,subth) ilist n takes the step n after the "bl" at step     *)
(* n - 1. After the big step, the goal of the callee's precondition (if it  *)
(* is not already true) and the continuation are told apart by their form. *)
(* ------------------------------------------------------------------------- *)

let S2N_SUBROUTINE_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_SUBROUTINE_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      (NONOVERLAPPING_TAC ORELSE
       DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
       DISJ2_TAC THEN NONOVERLAPPING_TAC);
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "S2N_SUBROUTINE_SIM_TAC: could not discharge the precondition"));;
