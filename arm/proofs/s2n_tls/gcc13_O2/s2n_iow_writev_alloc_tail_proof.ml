(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The tail lemmas of s2n_record_writev at the label 7c2f4 (offset 404 of    *)
(* the function) for the null cipher: the proof of the theorem of            *)
(* s2n_iow_writev_alloc_spec.ml uses them for the rest of the function once  *)
(* the output stuffer out of the connection has its buffer.                  *)
(*                                                                           *)
(* The function tests the data pointer of out at 7c2f0. A NULL pointer leads *)
(* to the block at 7c74c, which asks s2n_record_max_write_size for the size  *)
(* of the largest record, calls s2n_stuffer_growable_alloc for out and jumps *)
(* back to 7c2f4, the instruction after the test: from there the code is     *)
(* the same for a buffer that was there and for the one just allocated. Each *)
(* lemma starts at 7c2f4 in the state that the committed proof of the        *)
(* function (s2n_record_writev_proof.ml) reaches after the checks of the     *)
(* pending bytes of out, of the configuration, of the fragment length and of *)
(* the send buffer size override: the facts of its state at the label 7c224  *)
(* advanced by the code of the checks, with the largest payload mx of a      *)
(* record and the number kk = MIN len mx of the bytes that are written       *)
(* written out as the terms that they abbreviate in the proofs. It proves    *)
(* the postcondition of the committed theorem for them: the record of the    *)
(* content type ct is written in the free part of out and its cursors are    *)
(* advanced, or the sequence number is at its limit (S2N_ERR_RECORD_LIMIT).  *)
(* The hypotheses are those of the committed theorem for the null cipher,    *)
(* and the outcomes of the checks (no bytes pending in out unless the        *)
(* function is allowed to find them, a configuration that is not NULL, a     *)
(* fragment length that is not 0, a send buffer size override that does not  *)
(* make the largest payload empty). There are four lemmas: the side that     *)
(* writes is the client (the 32-bit mode is 1) or the server, and the        *)
(* content type is change_cipher_spec (ct = 20: the crypto parameters are    *)
(* the initial ones, ip) or not (and then not application_data either). As  *)
(* in the committed proof, the stack pointer of the statements is the one of *)
(* the entry of the function minus 4096, the base of its window of 4096      *)
(* bytes. The lemmas do not involve the allocator.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_writev_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The statements of the tail lemmas at the label 7c2f4                      *)
(* ------------------------------------------------------------------------- *)

let s2n_iowa_all_vars,s2n_iowa_stmt_body =
  strip_forall S2N_RECORD_WRITEV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let s2n_iowa_first_vars =
  let rec take l = match l with
      v::t -> v::(if fst(dest_var v) = "returnaddress" then [] else take t)
    | [] -> failwith "s2n_iowa_first_vars" in
  take s2n_iowa_all_vars;;

(* The committed statement with the stack pointer moved down by the 4096     *)
(* bytes of the window, as the committed proof does at its start             *)

let s2n_iowa_shifted =
  match (MAP_EVERY X_GEN_TAC s2n_iowa_first_vars THEN
         WORD_FORALL_OFFSET_TAC 4096)
        ([],S2N_RECORD_WRITEV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT) with
    _,[(_,w)],_ -> w
  | _ -> failwith "s2n_iowa_shifted";;

let s2n_iowa_rest_vars,s2n_iowa_hyp_ens = strip_forall s2n_iowa_shifted;;
let s2n_iowa_hyp,s2n_iowa_ens = dest_imp s2n_iowa_hyp_ens;;

(* a conjunct added at the end of the right-nested conjunction *)

let rec s2n_iowa_add_conj tm c =
  if is_conj tm then mk_conj(lhand tm,s2n_iowa_add_conj (rand tm) c)
  else mk_conj(tm,c);;

let s2n_iowa_hyp' =
  s2n_iowa_add_conj s2n_iowa_hyp `c:int64 = word(pc + data_s2n_null_cipher)`;;

let s2n_iowa_tail_stmt pre_strs ante sqterm =
  let st = s2n_rwv_tail_stmt s2n_iowa_ens pre_strs ante
             s2n_rwv_tail_ghosts sqterm in
  list_mk_forall(s2n_iowa_first_vars @ s2n_iowa_rest_vars,
                 mk_imp(s2n_iowa_hyp',st));;

(* ------------------------------------------------------------------------- *)
(* The facts of the state at the label 7c2f4 (after the test of the data     *)
(* pointer of out): the facts of the state at 7c224 (the lists s2n_rwv_t2 of *)
(* the committed proof) advanced by the code of the checks, with the largest *)
(* payload mx and the number kk of bytes written out as the terms that they  *)
(* abbreviate in the proofs.                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_iowa_mx =
  "(s2n_record_max_write_payload_gcc13_O2 (mfl:int16) (ovr:int32) " ^
  "(s2n_record_max_write_extra_gcc13_O2 (htype:int32) (word 34:byte)))";;

let s2n_iowa_kk = "(MIN (len:num) " ^ s2n_iowa_mx ^ ")";;

let s2n_iowa_t3_regs x27 =
  ["aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc";
   "read PC s = word(pc + 508660)";
   "read SP s = word_add stackpointer (word 3568)";
   "read X29 s = word_add stackpointer (word 3568)";
   "read X19 s = conn"; "read X20 s = word 0";
   "read X21 s = word_zx (word_zx (word " ^ s2n_iowa_mx ^
     ":int16):int32):int64";
   "read X22 s = word " ^ s2n_iowa_kk ^ ":int64";
   "read X23 s = word 0"; "read X24 s = cs";
   "read X25 s = word_zx (word_and (word_zx (word_zx (flg:int32):int64):\
int32) (word 4:int32)):int64";
   "read X26 s = x26_init"; "read X27 s = " ^ x27;
   "read X28 s = x28_init"; "read X1 s = odata"];;

let s2n_iowa_t3_stack_extra =
  let m a v = s2n_rwv_t2_mem "64"
    ("word_add stackpointer (word " ^ string_of_int a ^ ")") v in
  let mw w a v = s2n_rwv_t2_mem w
    ("word_add stackpointer (word " ^ string_of_int a ^ ")") v in
  [m 3600 "x21_init"; m 3608 "x22_init";
   m 3744 "word_add stackpointer (word 3856)";
   m 3800 "word 0"; mw "8" 3812 "word 0";
   mw "16" 3796 ("word " ^ s2n_iowa_mx ^ ":int16");
   mw "16" 3798 "word_zx (word 0:byte):int16";
   mw "32" 3700 "word 0";
   mw "32" 3720 ("word_zx (word_zx (word_and (word_zx (word " ^
     s2n_iowa_kk ^ ":int64):int32) (word 65535:int32)):int64):int32");
   m 3856 "word_add stackpointer (word 3800)";
   mw "32" 3864 "word 13"; mw "32" 3868 "word 0";
   mw "32" 3808 "word 0"];;

let s2n_iowa_no_cfg l =
  filter (fun s ->
    let n = String.length s in
    let rec has i = i + 3 <= n && (String.sub s i 3 = "cfg" || has (i+1)) in
    not (has 0)) l;;

(* The environment facts of the committed state (the GOT slots and the data  *)
(* that the code reads, AWS-LC's region and the code of the allocator), but  *)
(* the slot of EVP_AEAD_CTX_seal, which only the AEAD ciphers use.           *)

let s2n_iowa_env =
  filter (fun s ->
    let n = String.length s in
    let rec has i =
      i + 7 <= n && (String.sub s i 7 = "1046728" || has (i+1)) in
    not (has 0)) s2n_rwv_t2_env;;

(* the pointers client and server of the connection are ncl and nsv, the     *)
(* parameters of the writing side at p                                       *)

let s2n_iowa_t3 x27 sq iv key flag scl ssv mode ncl nsv =
  s2n_iowa_t3_regs x27 @
  s2n_rwv_t2_stack sq iv key flag scl ssv @
  s2n_iowa_t3_stack_extra @
  s2n_iowa_no_cfg (s2n_rwv_t2_conn mode ncl nsv) @
  s2n_iowa_env @ s2n_rwv_t2_cipher_n sq;;

let s2n_iowa_t3_n_srv_nc =
  s2n_iowa_t3 s2n_rwv_t2_x27 944 920 24 "word 0" "cp" "p" "mode" "cp" "p";;
let s2n_iowa_t3_n_cli_nc =
  s2n_iowa_t3 s2n_rwv_t2_x27 936 904 8 "word 0" "p" "spp" "mode" "p" "spp";;
let s2n_iowa_t3_n_srv_ccs =
  s2n_iowa_t3 "word 20" 944 920 24 "word 1" "cp" "spp" "mode" "p" "p";;
let s2n_iowa_t3_n_cli_ccs =
  s2n_iowa_t3 "word 20" 936 904 8 "word 1" "cp" "spp" "mode" "p" "p";;

(* the facts that the cases of the checks and of the variants give *)

let s2n_iowa_ante_common =
  [`~(~bit 14 (cfl:int32) /\ ~(orc:int32 = owc))`;
   `~(cfg:int64 = word 0)`; `~(mfl:int16 = word 0)`;
   `~(~(ovr:int32 = word 0) /\
      val ovr <= s2n_record_max_write_extra_gcc13_O2 htype (word 34))`];;

let s2n_iowa_ante_n_srv_nc =
  [`~(mode:int32 = word 1)`; `~(ct:byte = word 20)`; `~(ct:byte = word 23)`;
   `spp:int64 = p`] @ s2n_iowa_ante_common;;
let s2n_iowa_ante_n_cli_nc =
  [`mode:int32 = word 1`; `~(ct:byte = word 20)`; `~(ct:byte = word 23)`;
   `cp:int64 = p`] @ s2n_iowa_ante_common;;
let s2n_iowa_ante_n_srv_ccs =
  [`~(mode:int32 = word 1)`; `ct:byte = word 20`; `ip:int64 = p`] @
  s2n_iowa_ante_common;;
let s2n_iowa_ante_n_cli_ccs =
  [`mode:int32 = word 1`; `ct:byte = word 20`; `ip:int64 = p`] @
  s2n_iowa_ante_common;;

let S2N_IOWA_STMT_N_SRV_NC =
  s2n_iowa_tail_stmt s2n_iowa_t3_n_srv_nc s2n_iowa_ante_n_srv_nc
    `word_add p (word 944):int64`;;
let S2N_IOWA_STMT_N_CLI_NC =
  s2n_iowa_tail_stmt s2n_iowa_t3_n_cli_nc s2n_iowa_ante_n_cli_nc
    `word_add p (word 936):int64`;;
let S2N_IOWA_STMT_N_SRV_CCS =
  s2n_iowa_tail_stmt s2n_iowa_t3_n_srv_ccs s2n_iowa_ante_n_srv_ccs
    `word_add p (word 944):int64`;;
let S2N_IOWA_STMT_N_CLI_CCS =
  s2n_iowa_tail_stmt s2n_iowa_t3_n_cli_ccs s2n_iowa_ante_n_cli_ccs
    `word_add p (word 936):int64`;;

let () =
  List.iter (fun t -> if frees t <> [] then failwith "tail statement: frees")
    [S2N_IOWA_STMT_N_SRV_NC; S2N_IOWA_STMT_N_CLI_NC; S2N_IOWA_STMT_N_SRV_CCS;
     S2N_IOWA_STMT_N_CLI_CCS];;

(* ------------------------------------------------------------------------- *)
(* The proofs: the introduction of the committed proof (without the shift of *)
(* the stack pointer, which the statements have made), the null cipher case, *)
(* and the committed tail tactic for the null cipher, from the label 7c2f4.  *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWA_INTRO_TAC =
  MAP_EVERY X_GEN_TAC (s2n_iowa_first_vars @ s2n_iowa_rest_vars) THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let aead,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN LABEL_TAC "aead" aead THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4096):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC];;

(* the null cipher branch of S2N_RWV_CASES_TAC, c = null being an assumption *)

let S2N_IOWA_NULL_TAC =
  REMOVE_THEN "aead" (K ALL_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = S2N_RWV_NULLC
    then ASSUME_TAC(MP th (ASSUME S2N_RWV_NULLC)) else NO_TAC) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `ct:byte = word 20`));;

(* the abbreviations mx and kk of the committed run *)

let S2N_IOWA_ABBREV_TAC =
  ABBREV_TAC `mx = s2n_record_max_write_payload_gcc13_O2 mfl ovr
                    (s2n_record_max_write_extra_gcc13_O2 htype (word 34))` THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `mx:num`
    then ASSUME_TAC(REWRITE_RULE[th]
           (SPECL [`mfl:int16`; `ovr:int32`;
                   `s2n_record_max_write_extra_gcc13_O2 htype (word 34)`]
             S2N_RWV_PAYLOAD_BOUND))
    else NO_TAC) THEN
  SUBGOAL_THEN `0 < mx` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `mx:num`
      then MP_TAC(REWRITE_RULE[th]
             (SPECL [`mfl:int16`; `ovr:int32`;
                     `s2n_record_max_write_extra_gcc13_O2 htype (word 34)`]
               S2N_RWV_PAYLOAD_POS))
      else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `mx < 2 EXP 16 /\ len < 2 EXP 64` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`mx <= 16384`; `offs + len <= LENGTH(x:byte list)`;
                           `LENGTH(x:byte list) < 2 EXP 32`] THEN
    ARITH_TAC;
    DISCH_THEN(K ALL_TAC)] THEN
  ABBREV_TAC `kk = MIN len mx` THEN
  SUBGOAL_THEN `kk <= mx /\ kk <= len /\ kk <= 16384` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN UNDISCH_TAC `mx <= 16384` THEN ARITH_TAC; ALL_TAC];;

(* The tail tactic for the null cipher, as S2N_RWV_TAIL_N_TAC from the label *)
(* 7c2f4: the record is built, the sequence number incremented, the cursors  *)
(* of out advanced.                                                          *)

let S2N_IOWA_TAIL_N_TAC sq eq ccs fin =
  let cterm = if ccs then `word 20:byte` else `ct:byte` in
  let drn n = s2n_rwv_drn [n] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = eq)) THEN
  (if ccs then FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
                 concl th = `ct:byte = word 20`))
   else ALL_TAC) THEN
  REWRITE_TAC[s2n_record_writev_payload_gcc13_O2] THEN
  S2N_IOWA_ABBREV_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  drn (S2N_RWV_OFF 0x1c8) THEN
  S2N_RWV_RECORD_TAC THEN drn (S2N_RWV_OFF 0x20c) THEN
  (* the version of the record *)
  S2N_RWV_VERS_CALL cterm ccs THEN
  ABBREV_TAC
   `ver = s2n_record_writev_version_gcc13_O2 (spv:byte) (ct:byte)` THEN
  drn (S2N_RWV_OFF 0x2cc) THEN S2N_RWV_LOW32_TAC 3688 THEN
  drn (S2N_RWV_OFF 0x2e0) THEN drn (S2N_RWV_OFF 0x2e0 + 4) THEN
  drn (S2N_RWV_OFF 0x3a4) THEN
  (* the sequence number overflows *)
  (ASM_CASES_TAC `tls_num seq + 1 < 2 EXP 64` THENL
    [ALL_TAC; s2n_rwv_drn [] THEN S2N_RWV_ERR_END]) THEN
  drn (S2N_RWV_OFF 0x3a4 + 4) THEN drn (S2N_RWV_OFF 0x3cc) THEN
  drn (S2N_RWV_OFF 0x440) THEN S2N_RWV_OUT_NZ5B_TAC THEN
  drn (S2N_RWV_OFF 0x87c) THEN
  s2n_rwv_drn [] THEN fin;;


(* ------------------------------------------------------------------------- *)
(* The four lemmas.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWA_TAIL_FIN =
  S2N_RWV_END_TAC S2N_RWV_RESULT_NULL_OK_TAC;;

let S2N_IOWA_TAIL_NS = prove
 (S2N_IOWA_STMT_N_SRV_NC,
  S2N_IOWA_INTRO_TAC THEN S2N_IOWA_NULL_TAC THEN S2N_RWV_PURE_TAC THEN
  S2N_IOWA_TAIL_N_TAC 944 `spp:int64 = p` false S2N_IOWA_TAIL_FIN);;

let S2N_IOWA_TAIL_NC = prove
 (S2N_IOWA_STMT_N_CLI_NC,
  S2N_IOWA_INTRO_TAC THEN S2N_IOWA_NULL_TAC THEN S2N_RWV_PURE_TAC THEN
  S2N_IOWA_TAIL_N_TAC 936 `cp:int64 = p` false S2N_IOWA_TAIL_FIN);;

let S2N_IOWA_TAIL_NSC = prove
 (S2N_IOWA_STMT_N_SRV_CCS,
  S2N_IOWA_INTRO_TAC THEN S2N_IOWA_NULL_TAC THEN S2N_RWV_PURE_TAC THEN
  S2N_IOWA_TAIL_N_TAC 944 `ip:int64 = p` true S2N_IOWA_TAIL_FIN);;

let S2N_IOWA_TAIL_NCC = prove
 (S2N_IOWA_STMT_N_CLI_CCS,
  S2N_IOWA_INTRO_TAC THEN S2N_IOWA_NULL_TAC THEN S2N_RWV_PURE_TAC THEN
  S2N_IOWA_TAIL_N_TAC 936 `ip:int64 = p` true S2N_IOWA_TAIL_FIN);;
