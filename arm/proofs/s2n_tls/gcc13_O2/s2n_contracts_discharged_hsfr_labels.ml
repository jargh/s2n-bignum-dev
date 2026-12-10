(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The label strings of the image (D1b-xv, a205): the statement              *)
(* S2N_HFR_LABELS_STMT of s2n_hsl_finish_read_static_spec.ml, that the lift  *)
(* of s2n_finish_read assumes, follows from the environment of the           *)
(* top-level statement. For each of the ten labels of the key schedule of    *)
(* TLS 1.3 (the blob, its GOT slot, its data pointer, its size and the       *)
(* string):                                                                  *)
(*  - the GOT slot of the blob and the data pointer of the blob are          *)
(*    relocated slots of the loader (s2n_srv_env_relocated);                 *)
(*  - the size field of the blob is one of the static facts of the library   *)
(*    (s2n_lib_static, D1b-xiv);                                             *)
(*  - the bytes of the string are the ten last conjuncts of s2n_lib_static   *)
(*    (D1b-xv).                                                              *)
(* The theorem is S2N_HFR_LABELS_OF_ENV (the lemma S2N_HFR_LABELS_FROM_BYTES *)
(* of s2n_contracts_discharged_hsfr.ml takes the ten byte facts as an        *)
(* antecedent; this one takes them from the environment).                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_mem.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_static_spec.ml";;

(* the offsets pc + k of the goal, to select the relocated slots *)
let s2n_hfl_pc_offsets (tm:term) =
  setify(mapfilter (fun t ->
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),pcv),k))
        when pcv = `pc:num` && is_numeral k -> dest_small_numeral k
    | _ -> failwith "no") (find_terms (fun t -> true) tm));;

(* word_add (word pc) (word k) is word(pc + k) *)
let s2n_hfl_slot_norm th =
  if can (find_term (fun t -> match t with
        Comb(Comb(Const("word_add",_),Comb(Const("word",_),pcv)),
             Comb(Const("word",_),k)) -> pcv = `pc:num` && is_numeral k
      | _ -> false)) (concl th)
  then REWRITE_RULE[GSYM WORD_ADD] th else th;;

let S2N_HFR_LABELS_OF_ENV = prove
 (S2N_HFR_LABELS_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_tls13_label_gcc13_O2] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_env"
        with Failure _ -> false)
    then MAP_EVERY ASSUME_TAC
          (CONJUNCTS(REWRITE_RULE[s2n_srv_env; s2n_lib_static; LET_DEF;
                                  LET_END_DEF] th))
    else NO_TAC) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  W(fun (asl,w) ->
    ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
      ~select:(elf_slots_at (s2n_hfl_pc_offsets w))) THEN
  RULE_ASSUM_TAC s2n_hfl_slot_norm THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* D1b-xv-b (a249, a258): the label "derived" and the zero bytes that the    *)
(* secrets update of the tails L972 reads. The GOT slot and the data pointer *)
(* of the blob of the label are relocated slots of the environment, the size *)
(* field of the blob, the bytes of the string and the 48 zero bytes at       *)
(* data_zero_value_bytes are the last three conjuncts of s2n_lib_static      *)
(* (toplevel_mem.ml): the statics of the derivation of a secret without a    *)
(* context follow from the environment, as the ten labels above.             *)
(* ------------------------------------------------------------------------- *)

let S2N_L972_DERIVED_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
    aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
    s2n_srv_env pc imp hs12 sm12 s
    ==> s2n_tls13_label_gcc13_O2 pc got_s2n_tls13_label_derived_secret
          data_s2n_tls13_label_derived_secret
          data_s2n_tls13_label_derived_secret_data "derived" s /\
        read (memory :> bytes(word(pc + data_zero_value_bytes),48)) s = 0`;;

let () = if frees S2N_L972_DERIVED_STMT <> [] then
  failwith "S2N_L972_DERIVED_STMT: free variables";;

let S2N_L972_DERIVED_OF_ENV = prove
 (S2N_L972_DERIVED_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_tls13_label_gcc13_O2] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_env"
        with Failure _ -> false)
    then MAP_EVERY ASSUME_TAC
          (CONJUNCTS(REWRITE_RULE[s2n_srv_env; s2n_lib_static; LET_DEF;
                                  LET_END_DEF] th))
    else NO_TAC) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  W(fun (asl,w) ->
    ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
      ~select:(elf_slots_at (s2n_hfl_pc_offsets w))) THEN
  RULE_ASSUM_TAC s2n_hfl_slot_norm THEN
  ASM_REWRITE_TAC[]);;
