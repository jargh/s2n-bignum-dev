(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The statements that the lift of s2n_finish_read assumes and that are      *)
(* proved elsewhere: the key sizes of the ciphers of TLS 1.3 and the         *)
(* contract of the server key schedule with the record state of the modes    *)
(* that it does not switch.                                                  *)
(*                                                                           *)
(* S2N_HFR_KMS_STMT (s2n_hsl_finish_read_static_spec.ml): the byte           *)
(* key_material_size of the three ciphers of TLS 1.3 is 16 for AES-128-GCM   *)
(* and 32 for AES-256-GCM and ChaCha20-Poly1305. It is one of the static     *)
(* facts of the library that the environment of the top-level statement has  *)
(* (s2n_lib_static), so it is proved from the environment: the proof unfolds *)
(* s2n_srv_env and s2n_lib_static and reads the three bytes from their       *)
(* conjuncts.                                                                *)
(*                                                                           *)
(* S2N_HFR_KSWS_CONTRACT_STMT (s2n_hsl_finish_read_entry.ml): the contract   *)
(* s2n_key_schedule_contract_gcc13_O2 of s2n_server_key_schedule that the    *)
(* lift uses for the key schedule of the client's Finished is the contract   *)
(* that s2n_server_key_schedule_ws_proof.ml proves from the theorem of       *)
(* s2n_server_key_schedule_ws_spec.ml (the same statement: the lift builds   *)
(* it from the statement of the theorem in the same way). The lemma proves   *)
(* the lift's statement from that theorem, so that the link discharges the   *)
(* assumption of the lift with it; it fails when the two statements differ.  *)
(*                                                                           *)
(* S2N_HFR_SECRETS_GET_STMT (s2n_hsl_finish_read_entry.ml): the contract of  *)
(* s2n_tls13_secrets_get for the slot of any secret type and direction,      *)
(* which the contract of the key schedule of the client's Finished uses for  *)
(* its secret, is the theorem S2N_TLS13_SECRETS_GET_GCC13_O2_CONTRACT of     *)
(* s2n_tls13_secrets_get_proof.ml (the same statement).                      *)
(*                                                                           *)
(* The statement S2N_HFR_LABELS_STMT of s2n_hsl_finish_read_static_spec.ml   *)
(* is not discharged here yet: it needs the bytes of the ten label strings   *)
(* as facts of the environment, which the invariant does not have yet. The   *)
(* lemma S2N_HFR_LABELS_FROM_BYTES is the statement with those bytes as a    *)
(* further antecedent (the slots, the data pointers and the sizes follow     *)
(* from the environment).                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_mem.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_static_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_entry.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_schedule_ws_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_get_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The key sizes of the ciphers of TLS 1.3.                                  *)
(* ------------------------------------------------------------------------- *)

let rec hfr_kms_conjs (th:thm) : thm list =
  if is_conj (concl th)
  then hfr_kms_conjs (CONJUNCT1 th) @ hfr_kms_conjs (CONJUNCT2 th)
  else [th];;

let S2N_HFR_KMS_PROVED = prove
 (S2N_HFR_KMS_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_lib_static]) THEN
  POP_ASSUM_LIST(fun ths ->
    MAP_EVERY ASSUME_TAC (List.concat (map hfr_kms_conjs ths))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The contract of the server key schedule of the lift.                      *)
(* ------------------------------------------------------------------------- *)

let () =
  if not (aconv S2N_HFR_KSWS_CONTRACT_STMT
                S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_CONTRACT_STMT)
  then failwith "s2n_contracts_discharged_hsfr: the contract of the key \
                 schedule of the lift is not that of the proof of the ws \
                 theorem";;

let S2N_HFR_KSWS_CONTRACT_PROVED = prove
 (S2N_HFR_KSWS_CONTRACT_STMT,
  ACCEPT_TAC S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_CONTRACT);;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_tls13_secrets_get for any slot.                       *)
(* ------------------------------------------------------------------------- *)

let () =
  if not (aconv S2N_HFR_SECRETS_GET_STMT
                (concl S2N_TLS13_SECRETS_GET_GCC13_O2_CONTRACT))
  then failwith "s2n_contracts_discharged_hsfr: the contract of the secrets \
                 of the lift is not that of the proof of \
                   s2n_tls13_secrets_get";;

let S2N_HFR_SECRETS_GET_PROVED = prove
 (S2N_HFR_SECRETS_GET_STMT,
  ACCEPT_TAC S2N_TLS13_SECRETS_GET_GCC13_O2_CONTRACT);;

(* ------------------------------------------------------------------------- *)
(* The labels of the secrets (S2N_HFR_LABELS_STMT of the static spec). The   *)
(* GOT slot of each label blob and the data pointer in the blob are          *)
(* relocated slots of the environment, the size field of the blob is one of  *)
(* the static facts, and the bytes of the string are the one fact that the   *)
(* environment does not have yet: the lemma takes them as an antecedent, so  *)
(* that the statement follows when the environment has them.                 *)
(* ------------------------------------------------------------------------- *)

let hfr_label_defs =
 ["client_early_traffic_secret", "c e traffic";
  "client_handshake_traffic_secret", "c hs traffic";
  "server_handshake_traffic_secret", "s hs traffic";
  "client_application_traffic_secret", "c ap traffic";
  "server_application_traffic_secret", "s ap traffic";
  "finished", "finished";
  "exporter_master_secret", "exp master";
  "resumption_master_secret", "res master";
  "traffic_secret_key", "key";
  "traffic_secret_iv", "iv"];;

(* the bytes of the ten strings, as the statement reads them *)
let hfr_label_bytes_tm =
  list_mk_conj (map (fun (n,str) ->
    parse_term ("read (memory :> bytelist(word(pc + data_s2n_tls13_label_" ^
                n ^ "_data),LENGTH \"" ^ str ^ "\")) s = tls_ascii \"" ^
                str ^ "\"")) hfr_label_defs);;

let S2N_HFR_LABELS_FROM_BYTES_STMT =
  let vs,body = strip_forall S2N_HFR_LABELS_STMT in
  let ant,con = dest_imp body in
  list_mk_forall(vs,mk_imp(mk_conj(ant,hfr_label_bytes_tm),con));;

let hfr_label_slot_offsets =
  List.concat (map (fun (n,_) ->
    [layout ("got_s2n_tls13_label_" ^ n);
     layout ("data_s2n_tls13_label_" ^ n)]) hfr_label_defs);;

let S2N_HFR_LABELS_FROM_BYTES = prove
 (S2N_HFR_LABELS_FROM_BYTES_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_tls13_label_gcc13_O2] THEN
  FIRST_X_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb (concl th)))) = "s2n_srv_env"
        with Failure _ -> false) then MP_TAC th else NO_TAC) THEN
  REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_lib_static]) THEN
  POP_ASSUM_LIST(fun ths ->
    MAP_EVERY ASSUME_TAC (List.concat (map hfr_kms_conjs ths))) THEN
  ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
    ~select:(elf_slots_at hfr_label_slot_offsets) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t ->
         try let (a,b) = dest_binary "word_add" t in
             a = `word pc:int64` && is_comb b && is_numeral (rand b)
         with Failure _ -> false)) (concl th)
    then REWRITE_RULE[GSYM WORD_ADD] th else th) THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
