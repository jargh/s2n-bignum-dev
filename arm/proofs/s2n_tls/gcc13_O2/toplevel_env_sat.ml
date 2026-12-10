(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The environment of the top-level theorem is satisfiable (item 2.5 (c) of  *)
(* the second review; the results of agent a133, ported to the definitions   *)
(* of the fourth revision: fair_r and fair_w, the status variable of the     *)
(* call). S2N_ENV_SAT: a witness for ALL the conjuncts of s2n_srv_env_hyp,   *)
(* the contracts included, that is degenerate: the code region (ea,el) has   *)
(* the 8 bytes at 0x20000000 and its contents ev are 2^64, which no state    *)
(* has, so that every contract holds vacuously, no object exists (the        *)
(* decoders are empty) and the allocator never allocates; what it shows is   *)
(* that the pure part (the apartness of the regions, the stack, the          *)
(* allocator model, the ties, the length laws) is consistent in every        *)
(* instance of the type variables. S2N_ENV_SAT2: a library WITH code: every  *)
(* AWS-LC function that the bundle has a contract for, malloc and free, is   *)
(* the code mov x0,#0 ; ret at one address, and the contracts of those       *)
(* groups, of clock_gettime, setsockopt and nanosleep are proved by running  *)
(* that code; memset, memmove, memcpy, strlen, memcmp, strcmp, the table of  *)
(* __ctype_tolower_loc, __tls_get_addr and __errno_location need real code   *)
(* and are not in it (TOPLEVEL_DESIGN.md 7.3 (2)). Both witnesses have       *)
(* sk = s2n_skmax and the small class s2n_lib_small, a conjunct of the       *)
(* bundle at the window s2n_skw (H-SK in toplevel_env.ml); the contract of   *)
(* s2n_public_random (s2n_lib_rng, an image function) is vacuous in the     *)
(* first witness and not in the second (its code is the image's).            *)
(*                                                                           *)
(* D1b-xiv (a238): s2n_lib_vcs (toplevel_env.ml, H-NOFAIL: the library does  *)
(* not fail in the decoder of a key share) is a conjunct of the bundle but   *)
(* not of s2n_lib_small, so that the first witness satisfies it (vacuously)  *)
(* and the second does not contain it: the code mov x0,#0 ; ret cannot meet  *)
(* it.                                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_env.ml";;

(* ---- helpers (a133: gen_lib1.ml, env_lemmas_a.ml) ---- *)

let env_sat_flat s =
  let b = Buffer.create (String.length s) in
  let last = ref ' ' in
  String.iter (fun c ->
    let c = if c = '\n' || c = '\t' || c = '\r' then ' ' else c in
    if c = ' ' && !last = ' ' then () else (Buffer.add_char b c; last := c)) s;
  Buffer.contents b;;
let env_sat_str tm =
  Format.set_margin 100000;
  let s = string_of_term tm in
  Format.set_margin 80;
  env_sat_flat s;;

let env_sat_unfold_defs =
  [s2n_srv_env_lib; s2n_srv_env_stack; s2n_lib_prims; s2n_lib_digest;
   s2n_lib_aead; s2n_lib_kex; s2n_lib_sign; s2n_lib_misc; s2n_lib_libc;
   s2n_lib_small; s2n_lib_ks; s2n_lib_vcs; s2n_lib_vc; s2n_lib_rng;
   s2n_lib_ties; s2n_srv_apart_fixed; s2n_srv_apart_stack;
   s2n_hash_sizes_law; s2n_hfr_hlaw; s2n_hfr_empty_digests];;

let env_sat_bundle_th =
  REWRITE_RULE (env_sat_unfold_defs @ [ALLPAIRS; ALL; ALL_APPEND])
               (SPEC_ALL s2n_srv_env_hyp);;
let env_sat_bargs = snd(strip_comb(lhand(concl env_sat_bundle_th)));;
let env_sat_batoms = conjuncts(rand(concl env_sat_bundle_th));;
let env_sat_bvar n = find (fun v -> fst(dest_var v) = n) env_sat_bargs;;

(* the head constant of an atom *)
let env_sat_head tm =
  try fst(dest_const(repeat rator tm)) with Failure _ -> "";;

(* contract atoms of the bundle, by head constant *)
let env_sat_bcon =
  filter (fun a -> let h = env_sat_head a in
                   h <> "" && (let n = String.length h in
                     n >= 8 && String.sub h (n-8) 8 = "contract" ||
                     n >= 11 && String.sub h (n-11) 11 = "contract_ib" ||
                     h = "s2n_public_random_contract_ek_gcc13_O2" ||
                     h = "allocator_model" || h = "s2n_aead_len_law"))
         env_sat_batoms;;

let rec env_sat_el_conv tm =
  let n = dest_small_numeral(rand(rator tm)) in
  if n = 0 then (REWR_CONV(CONJUNCT1 EL) THENC REWRITE_CONV[HD;TL]) tm
  else (RATOR_CONV(RAND_CONV num_CONV) THENC REWR_CONV(CONJUNCT2 EL) THENC
        env_sat_el_conv) tm;;

(* ======== part 1: the pure part of the bundle ======== *)

let S2N_ENV_ENS_VAC = prove
 (`(!s. ~P s) ==> ensures step P Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let S2N_ENV_EV_FALSE = prove
 (`!a n k s. k = 8 * n ==> ~(read (memory :> bytes(a:int64,n)) s = 2 EXP k)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`a:int64`;`n:num`;`read memory (s:armstate)`]
                READ_BYTES_BOUND) THEN ARITH_TAC);;

(* concrete nonoverlapping facts *)
let env_sat_nov_tac =
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[GSYM NONOVERLAPPING_MODULO] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;;

(* a contract is vacuous when its code region has impossible contents       *)
let env_sat_vac_tac =
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ENV_ENS_VAC THEN
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && (try fst(dest_const(rator(rator(lhand c)))) = "read"
                   with _ -> false) &&
       (try aconv (rand c) `2 EXP 64` with _ -> false)
    then MP_TAC th else failwith "no") THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`word 536870912:int64`;`8`;`64`;`s:armstate`]
                S2N_ENV_EV_FALSE) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[];;

(* the witnesses *)

let S2N_ENV_SAT_TERM =
 subst [mk_small_numeral s2n_skmax, `skmax:num`]
 `s2n_srv_env_hyp 268435456 (\n:string. word 536870912:int64) skmax 131072 256
    (word 2147483648:int64) (word 805306368:int64) (word 536870912:int64) 8
    (2 EXP 64) (word 1073741824:int64) 16 (word 2415919104:int64)
    (word 1342177280:int64) (word 1610612736:int64) 16
    (word 1879048192:int64) F F (word 0:int64) (word 0:int64) (word 0:int64)
    (word 0:int64) (\n:num. []:byte list) (\n:num. []:byte list)
    (\n:num. 0) ([]:(int64#num)list) 16 (\(h:H) (s:armstate). T)
    (\(h:H). []:(int64#num)list) (\(h:H) (n:num). (word 0:int64,h))
    (\(h:H) (p:int64). h)
    (\(m:num) (p:int64) (a:num) (bs:byte list). F) (\(m:num). @x:K. T)
    (\(a:num). word 0:int64)
    (\(a:num) (m:byte list).
       if a = 4 /\ m = [] then s2n_empty_digest_sha256
       else if a = 5 /\ m = [] then s2n_empty_digest_sha384
       else REPLICATE (EL a s2n_hash_digest_sizes_gcc13_O2) (word 0:byte))
    (\(a:num). EL a s2n_hash_digest_sizes_gcc13_O2)
    (\(m:num) (p:int64). NONE:(num#byte list)option)
    (\(m:num) (p:int64). NONE:num option)
    (\(m:num) (p:int64). NONE:C option) (\(m:num). @x:L. T)
    (\(a:num). word 0:int64)
    (\(a:num) (k:byte list) (n:byte list) (d:byte list) (p:byte list).
       APPEND p (REPLICATE 16 (word 0:byte)))
    (\(a:num) (k:byte list) (n:byte list) (d:byte list) (c:byte list).
       NONE:(byte list)option)
    (\(m:num) (p:int64). NONE:kex_obj option) (\(m:num). @x:M. T)
    (\(a:num) (b:num). []:byte list) (\(a:num) (b:byte list). []:byte list)
    (\(a:num) (b:num) (c:byte list). []:byte list)
    (\(a:num) (b:byte list). F)
    (\(a:num) (b:byte list) (c:num). []:byte list)
    (\(a:num) (b:byte list) (c:num). []:byte list)
    (\(m:num) (p:int64). NONE:num option)
    (\(m:num) (p:int64). NONE:evp_sign_ctx option)
    (\(m:num) (p:int64). word 0:int64) (\(k:num). word 0:int32)
    (\(m:num). @x:N. T)
    (\(v:evp_sign_ctx) (d:byte list) (r:num). []:byte list)
    (\(k:num). (word 0:int32,word 0:int32))
    (\(m:num) (p:int64). NONE:x509_obj option) (\(m:num). @x:X. T)
    (\(m:num) (p:int64). F) (\(m:num). @x:D. T) (\(m:num). @x:R. T)
    (\(m:num). @x:Q. T) (word 0:int64) (word 0:int64)`;;
let () = if frees S2N_ENV_SAT_TERM <> [] then failwith
  "S2N_ENV_SAT_TERM has frees";;

(* ------------------------------------------------------------------------- *)
(* The proof: the definitions of the bundle and of its contracts unfolded,   *)
(* each conjunct proved by one of the tactics below.                         *)
(* ------------------------------------------------------------------------- *)

let env_sat_ev_contra_tac =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && (try fst(dest_const(rator(rator(lhand c)))) = "read"
                   with _ -> false) &&
       (try aconv (rand c) `2 EXP 64` with _ -> false)
    then MP_TAC th else failwith "no") THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`word 536870912:int64`;`8`;`64`;`s:armstate`]
                S2N_ENV_EV_FALSE) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[];;

let env_sat_vac2_tac = GEN_TAC THEN DISCH_TAC THEN env_sat_ev_contra_tac;;

let env_sat_aligned_tac =
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;;

let env_sat_model_tac =
  REWRITE_TAC[allocator_model; ALL; PAIRWISE; FILTER; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_neg(concl th) then
    MP_TAC th THEN ASM_REWRITE_TAC[] else failwith "no");;

let env_sat_len_law_tac =
  REWRITE_TAC[s2n_aead_len_law; LENGTH_APPEND; LENGTH_REPLICATE];;

(* D1b-xv: the witness of H gives the digests of the empty string at the     *)
(* algorithms 4 and 5 and zero bytes elsewhere: the length law (the digests  *)
(* have 32 and 48 bytes, the sizes of the table) and the two digests         *)
let env_sat_len256 = prove
 (`LENGTH s2n_empty_digest_sha256 = 32`,
  REWRITE_TAC[s2n_empty_digest_sha256; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let env_sat_len384 = prove
 (`LENGTH s2n_empty_digest_sha384 = 48`,
  REWRITE_TAC[s2n_empty_digest_sha384; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let env_sat_hash_tac =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[env_sat_len256] THEN
    CONV_TAC(RAND_CONV(REWRITE_CONV[s2n_hash_digest_sizes_gcc13_O2] THENC
                       env_sat_el_conv)) THEN REFL_TAC;
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[env_sat_len384] THEN
      CONV_TAC(RAND_CONV(REWRITE_CONV[s2n_hash_digest_sizes_gcc13_O2] THENC
                         env_sat_el_conv)) THEN REFL_TAC;
      REWRITE_TAC[LENGTH_REPLICATE]]];;

let env_sat_dig_tac = CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[];;

let env_sat_el_tac =
  CONV_TAC(LAND_CONV(REWRITE_CONV[s2n_hash_digest_sizes_gcc13_O2] THENC
                     env_sat_el_conv)) THEN REFL_TAC;;

let env_sat_all_contract_defs =
  let heads = setify(map env_sat_head env_sat_bcon) in
  let heads' = filter (fun h -> h <> "allocator_model" &&
                                h <> "s2n_aead_len_law") heads in
  mapfilter (fun h ->
      find (fun th -> try fst(dest_const(lhand(concl th))) = h
                      with _ -> false) (definitions())) heads';;

let env_sat_sat_unfold =
  env_sat_unfold_defs @ [s2n_srv_env_hyp; ALLPAIRS; ALL; ALL_APPEND] @
  env_sat_all_contract_defs;;

let env_sat_solve_atom =
  FIRST (map (fun tac -> tac THEN NO_TAC) [
    env_sat_hash_tac;
    env_sat_dig_tac;
    env_sat_vac_tac;
    env_sat_vac2_tac;
    env_sat_aligned_tac;
    env_sat_len_law_tac;
    env_sat_el_tac;
    env_sat_model_tac;
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN env_sat_nov_tac;
    env_sat_nov_tac;
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[];
    CONV_TAC(DEPTH_CONV WORD_RED_CONV);
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV);
    (* the sizes of the signatures: the witness of ksz gives 0 *)
    REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_0; LE_0]]);;

let rec env_sat_conj_prove tm =
  if is_conj tm then
    let l,r = dest_conj tm in CONJ (env_sat_conj_prove l) (env_sat_conj_prove
      r)
  else
    try prove(tm,env_sat_solve_atom)
    with Failure m ->
      Printf.printf "SAT FAILS: %s\n%!" (env_sat_str tm); failwith m;;

let S2N_ENV_SAT =
  let th = REWRITE_CONV env_sat_sat_unfold S2N_ENV_SAT_TERM in
  EQ_MP (SYM th) (env_sat_conj_prove (rand(concl th)));;

(* ======== part 2: a library with code ======== *)

let env_sat_s0_mc = define
 `env_sat_s0_mc = [word 0x00:byte; word 0x00; word 0x80; word 0xd2;
                word 0xc0; word 0x03; word 0x5f; word 0xd6]`;;

let S2N_ENV_S0_EXEC = ARM_MK_EXEC_RULE env_sat_s0_mc;;

(* mov x0,#0 ; ret *)
let S2N_ENV_S0 = prove
 (`!pc ra. ensures arm
    (\s. aligned_bytes_loaded s (word pc) env_sat_s0_mc /\ read PC s = word pc
      /\
         read X30 s = ra)
    (\s. read PC s = ra /\ read X0 s = word 0)
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC S2N_ENV_S0_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_ENV_STUB_LOADED = prove
 (`!ea s. 4 divides ea /\ ea < 2 EXP 64 /\
          read (memory :> bytes(word ea,8)) s = num_of_bytelist env_sat_s0_mc
          ==> aligned_bytes_loaded s (word ea) env_sat_s0_mc`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[aligned_bytes_loaded; bytes_loaded; READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[env_sat_s0_mc; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[env_sat_s0_mc]);;

(* the witnesses of the decoders (as in env_sat.ml), the address of the code *)

let env_sat_frames =
  [evp_md_ctx_frame; aead_frame; evp_kex_frame; evp_sign_frame; x509_frame;
   dh_frame; IN_INSERT; NOT_IN_EMPTY];;

let env_sat_stub_post_tac =
  REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
              UNWIND_THM2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC env_sat_frames THEN
  FIRST [REWRITE_TAC[] THEN NO_TAC; MESON_TAC[]];;

let env_sat_run_tac =
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word ea) env_sat_s0_mc` ASSUME_TAC
    THENL
   [MATCH_MP_TAC S2N_ENV_STUB_LOADED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ARM_STEPS_TAC S2N_ENV_S0_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32;
                  C_RETURN]
  THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN env_sat_stub_post_tac;;

let env_sat_vac_decoders_tac =
  FIRST_X_ASSUM(fun th ->
    MP_TAC th THEN REWRITE_TAC[distinctness "option"] THEN NO_TAC);;

let S2N_ENV_MC_NIL = prove
 (`!R:A->A->bool. R ,, MAYCHANGE [] = R`,
  REWRITE_TAC[MAYCHANGE; SEQ_ID]);;

let env_sat_stub_contract_tac =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MAP; S2N_ENV_MC_NIL]
    THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  FIRST [env_sat_vac_decoders_tac; env_sat_run_tac];;

(* The theorem: for every aligned address ea of the code (the witnesses of   *)
(* env_sat.ml for the rest).                                                 *)

let S2N_ENV_SAT2_TERM =
 subst [mk_small_numeral s2n_skmax, `skmax:num`]
 `4 divides ea /\ ea < 2 EXP 64
  ==> s2n_lib_digest (\n:string. word ea:int64) (word ea:int64) 8
        (num_of_bytelist env_sat_s0_mc) skmax (word 1073741824:int64) 16
        (\(m:num) (p:int64) (a:num) (bs:byte list). F) (\(m:num). @x:K. T)
        (\(a:num). word 0:int64) (\(a:num) (m:byte list). []:byte list)
        (\(a:num). EL a s2n_hash_digest_sizes_gcc13_O2) /\
      s2n_lib_aead (\n:string. word ea:int64) (word ea:int64) 8
        (num_of_bytelist env_sat_s0_mc) skmax (word 1073741824:int64) 16
        (\(m:num) (p:int64). NONE:(num#byte list)option)
        (\(m:num) (p:int64). NONE:num option)
        (\(m:num) (p:int64). NONE:C option) (\(m:num). @x:L. T)
        (\(a:num). word 0:int64)
        (\(a:num) (k:byte list) (n:byte list) (d:byte list) (p:byte list).
           APPEND p (REPLICATE 16 (word 0:byte)))
        (\(a:num) (k:byte list) (n:byte list) (d:byte list) (c:byte list).
           NONE:(byte list)option) /\
      s2n_lib_kex (\n:string. word ea:int64) (word ea:int64) 8
        (num_of_bytelist env_sat_s0_mc) skmax (word 1073741824:int64) 16
        (\(m:num) (p:int64). NONE:kex_obj option) (\(m:num). @x:M. T)
        (\(a:num) (b:num). []:byte list) (\(a:num) (b:byte list). []:byte list)
        (\(a:num) (b:num) (c:byte list). []:byte list)
        (\(a:num) (b:byte list). F)
        (\(a:num) (b:byte list) (c:num). []:byte list)
        (\(a:num) (b:byte list) (c:num). []:byte list) /\
      s2n_lib_sign (\n:string. word ea:int64) (word ea:int64) 8
        (num_of_bytelist env_sat_s0_mc) skmax (word 1073741824:int64) 16
        (\(m:num) (p:int64) (a:num) (bs:byte list). F)
        (\(a:num). word 0:int64) (\(a:num) (m:byte list). []:byte list)
        (\(m:num) (p:int64). NONE:num option)
        (\(m:num) (p:int64). NONE:evp_sign_ctx option)
        (\(m:num) (p:int64). word 0:int64) (\(m:num). @x:N. T)
        (\(k:num). word 0:int32)
        (\(v:evp_sign_ctx) (d:byte list) (r:num). []:byte list)
        (\(k:num). (word 0:int32,word 0:int32)) /\
      s2n_lib_misc 268435456 (\n:string. word ea:int64) (word ea:int64) 8
        (num_of_bytelist env_sat_s0_mc) skmax (word 1073741824:int64) 16
        (\(m:num) (p:int64). NONE:x509_obj option) (\(m:num). @x:X. T)
        (\(m:num) (p:int64). F) (\(m:num). @x:D. T) (\(m:num). @x:R. T) /\
      malloc_contract_ib (word ea:int64) (word ea:int64) 8
        (num_of_bytelist env_sat_s0_mc) skmax ([]:(int64#num)list)
        (\(h:H) (s:armstate). T) (\(h:H). []:(int64#num)list)
        (\(h:H) (n:num). (word 0:int64,h)) /\
      free_contract_ib (word ea:int64) (word ea:int64) 8
        (num_of_bytelist env_sat_s0_mc) skmax ([]:(int64#num)list)
        (\(h:H) (s:armstate). T) (\(h:H). []:(int64#num)list)
        (\(h:H) (p:int64). h) /\
      s2n_lib_small (\n:string. word ea:int64) (word ea:int64) 8
        (num_of_bytelist env_sat_s0_mc) (word 1073741824:int64) 16
        (\(m:num) (p:int64) (a:num) (bs:byte list). F) (\(m:num). @x:K. T)
        (\(a:num). word 0:int64) (\(a:num) (m:byte list). []:byte list)
        (\(a:num). EL a s2n_hash_digest_sizes_gcc13_O2)
        (\(m:num) (p:int64). NONE:(num#byte list)option)
        (\(m:num) (p:int64). NONE:num option)
        (\(m:num) (p:int64). NONE:C option) (\(m:num). @x:L. T)
        (\(a:num). word 0:int64)
        (\(a:num) (k:byte list) (n:byte list) (d:byte list) (p:byte list).
           APPEND p (REPLICATE 16 (word 0:byte)))
        (\(a:num) (k:byte list) (n:byte list) (d:byte list) (c:byte list).
           NONE:(byte list)option)
        (\(m:num) (p:int64). NONE:kex_obj option) (\(m:num). @x:M. T)
        (\(a:num) (b:byte list). []:byte list) (\(m:num). @x:R. T)
        ([]:(int64#num)list)
        (\(h:H) (s:armstate). T) (\(h:H). []:(int64#num)list)
        (\(h:H) (n:num). (word 0:int64,h)) (\(h:H) (p:int64). h) /\
      s2n_default_monotonic_clock_clock_gettime_contract (word ea:int64)
        (word 1879048192:int64) (word ea:int64) 8
        (num_of_bytelist env_sat_s0_mc) /\
      s2n_socket_write_cork_setsockopt_contract (word ea:int64)
        (word 1879048192:int64) (word ea:int64) 8
        (num_of_bytelist env_sat_s0_mc) /\
      nanosleep_contract (word ea:int64) (word ea:int64) 8
        (num_of_bytelist env_sat_s0_mc) skmax`;;

let env_sat_extra_defs =
  mapfilter (fun h ->
      find (fun th -> try fst(dest_const(lhand(concl th))) = h
                      with _ -> false) (definitions()))
   ["s2n_default_monotonic_clock_clock_gettime_contract";
    "s2n_socket_write_cork_setsockopt_contract"; "nanosleep_contract"];;

let env_sat_sat2_groups =
  [s2n_lib_digest; s2n_lib_aead; s2n_lib_kex; s2n_lib_sign; s2n_lib_misc;
   s2n_lib_small; s2n_lib_ks];;

let env_sat_sat2_hyps = `4 divides ea /\ ea < 2 EXP 64`;;

let rec env_sat_sat2_prove tm =
  if is_conj tm then
    let l,r = dest_conj tm in CONJ (env_sat_sat2_prove l) (env_sat_sat2_prove
      r)
  else
    let th = try prove(mk_imp(env_sat_sat2_hyps,tm),
                       STRIP_TAC THEN
                       REWRITE_TAC(env_sat_all_contract_defs @
                         env_sat_extra_defs)
                       THEN env_sat_stub_contract_tac)
             with Failure m ->
               Printf.printf "SAT2 FAILS: %s\n%!"
                 (let s = env_sat_str tm in
                  String.sub s 0 (min 160 (String.length s)));
               failwith m in
    MP th (ASSUME env_sat_sat2_hyps);;


let S2N_ENV_SAT2 =
  let tm = snd(dest_imp S2N_ENV_SAT2_TERM) in
  let th = REWRITE_CONV env_sat_sat2_groups tm in
  let body = env_sat_sat2_prove (rand(concl th)) in
  GEN `ea:num` (DISCH env_sat_sat2_hyps (EQ_MP (SYM th) body));;

(* the statement, closed *)
let S2N_ENV_SAT2_STMT = mk_forall(`ea:num`,S2N_ENV_SAT2_TERM);;
let () = if not(aconv (concl S2N_ENV_SAT2) S2N_ENV_SAT2_STMT) then
  failwith "S2N_ENV_SAT2 is not S2N_ENV_SAT2_STMT";;
