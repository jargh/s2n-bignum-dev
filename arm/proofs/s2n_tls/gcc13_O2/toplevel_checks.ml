(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Regression checks of the statements of the top-level theorem on the image *)
(* side (toplevel_env.ml, toplevel_internal.ml, toplevel_stmt.ml): the       *)
(* statement-level checks of the second and third reviews that look at the   *)
(* shape of the environment, the handler contracts and the runs of calls,    *)
(* and the checks of the internal part (T140: the six decoders reach every   *)
(* use of the invariant, the hash relation of the memory part is the one     *)
(* with the events in flight, no definition has a hypothesis or a free       *)
(* variable). The memory definitions (toplevel_mem.ml) and the internal      *)
(* part (toplevel_internal.ml) are tested on the dumps of the image by the   *)
(* memory regression and the internal-part regression (TOPLEVEL_DESIGN.md,   *)
(* 1.6).                                                                     *)
(* ========================================================================= *)

needs "common/tls13_server_checks.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_stmt.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_handlers.ml";;

t128_check "2.1"
  "s2n_runs and s2n_neg_post carry the callbacks and their contexts"
  (string_of_bool(forall (fun n -> has_var_named (concl s2n_runs_RULES) n)
                    ["recvf"; "sendf"; "rctx"; "sctx"; "eloc"])) "true";;

t128_check "2.2"
  "the send handler contract fixes ss' = ss unless it is the ServerHello"
  (string_of_bool(has_sub (def_rhs s2n_hs_send_contract)
                          `(~sh ==> ss' = tls_g_ss g)`)) "true";;

t128_check "2.2b" "the receive handler contract keeps the secret (no ss')"
  (string_of_bool(not(has_var_named (def_rhs s2n_hs_recv_contract) "ss'")))
  "true";;

t128_check "2.4"
  "S2N_RUNS_CLOSED: the step statement implies the closure, no hypotheses"
  (string_of_bool(hyp S2N_RUNS_CLOSED = [] &&
                  frees(concl S2N_RUNS_CLOSED) = [])) "true";;

t128_check "3.3"
  "the callbacks' stack window cbw is a parameter of the environment"
  (string_of_bool(has_var_named (def_rhs s2n_srv_env_lib) "cbw")) "true";;

(* ---- 2.4 / R.2: the status variable is a parameter of a call ----------- *)
let r_rules = CONJUNCTS s2n_runs_RULES;;

t137_check "2.4a"
  "the status variable *blocked is not a parameter of the states of s2n_runs"
  (string_of_bool(not(has_var_named (concl (el 0 r_rules)) "blocked")))
    "true";;

t137_check "2.4b"
  "the status variable is a parameter of the environment of one call"
  (string_of_bool(has_var_named (def_rhs s2n_srv_env_stack) "blocked" &&
                  not(has_var_named (def_rhs s2n_srv_env_lib) "blocked")))
  "true";;

(* ---- the internal part (toplevel_internal.ml) -------------------------- *)

let t140_check id desc got expect =
  Printf.printf "T140 %-6s %s %s (got %s, expected %s)\n%!" id
    (if got = expect then "PASS" else "FAIL") desc got expect;;

(* the applications of a constant in a term: its argument lists *)
let t140_apps name tm =
  map (fun t -> snd(strip_comb t))
      (find_terms (fun t -> let (c,args) = strip_comb t in
                            is_const c && fst(dest_const c) = name &&
                            type_of t = bool_ty) tm);;

let t140_dec = ["mds"; "mdr"; "blkv"; "aeadv"; "cipv"; "kv"];;

(* the six decoders are the arguments 8 to 13 of the invariant (after pc,    *)
(* imp, hs12, sm12, pkv, ka and kl), as variables of those names             *)
let t140_has_dec name tm =
  let apps = t140_apps name tm in
  apps <> [] &&
  forall (fun args ->
    length args >= 13 &&
    map (fun a -> if is_var a then name_of a else "?")
        (fst(chop_list 6 (snd(chop_list 7 args)))) = t140_dec) apps;;

t140_check "5.1"
  "every use of the invariant, the post and the runs has the six decoders"
  (string_of_bool
    (let tm = list_mk_conj
        [S2N_NEGOTIATE_STEP_STMT; S2N_RUNS_LEMMA_STMT; S2N_INV_CONFORMS_STMT;
         S2N_RUNS_CLOSED_STMT; concl s2n_runs_RULES;
         concl s2n_hs_send_contract; concl s2n_hs_recv_contract] in
     forall (fun n -> t140_has_dec n tm)
       ["s2n_srv_inv"; "s2n_neg_post"; "s2n_runs"; "s2n_srv_init";
        "s2n_srv_inv_pend"])) "true";;

t140_check "5.2"
  "the decoders of the invariant are those of the environment s2n_srv_env_hyp"
  (string_of_bool
    (let tm = S2N_NEGOTIATE_STEP_STMT in
     forall (fun d ->
       exists (fun args -> exists (fun a -> is_var a && name_of a = d) args)
              (t140_apps "s2n_srv_env_hyp" tm)) t140_dec)) "true";;

t140_check "5.3"
  "the pending-message invariant is the core of the internal part"
  (string_of_bool(
     can (find_term (fun t -> is_const t &&
                              fst(dest_const t) = "s2n_srv_int_core"))
         (concl s2n_srv_inv_pend) &&
     not(can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "s2n_rel_rec"))
         (concl s2n_srv_inv_pend)))) "true";;

t140_check "5.4"
  "the postcondition and the invariant have s2n_srv_int2, not the first form"
  (string_of_bool(
     forall (fun th -> can (find_term (fun t -> is_const t &&
                              fst(dest_const t) = "s2n_srv_int2")) (concl th))
       [s2n_srv_inv; s2n_neg_post] &&
     not(can get_const_type "s2n_srv_int"))) "true";;

t140_check "5.5"
  "the memory part states the hash relation with the events in flight"
  (string_of_bool(
     can (find_term (fun t -> is_const t &&
                              fst(dest_const t) = "s2n_rel_hash_fl"))
         (concl s2n_int_hashes))) "true";;

t140_check "5.6"
  "the internal definitions have no hypothesis and no free variable"
  (string_of_bool(forall (fun th -> hyp th = [] && frees(concl th) = [])
     [s2n_srv_io_ccs; s2n_int_stuffer; s2n_int_bufs; s2n_conn_suite;
      s2n_int_sid; s2n_int_ch; s2n_int_misc; s2n_int_hashes; s2n_int_secrets;
      s2n_int_choice; s2n_int_aead; s2n_int_kex; s2n_srv_int_core;
      s2n_srv_int2; s2n_absorbed; s2n_rel_hash_fl])) "true";;

t140_check "5.7"
  "the hash relation of the memory part with no event in flight: s2n_rel_hash"
  (string_of_bool(hyp S2N_REL_HASH_FL_NIL = [] &&
                  hyp S2N_ABSORBED_HRR = [] &&
                  frees(concl S2N_ABSORBED_HRR) = [])) "true";;

t140_check "5.8"
  "the state of early data counts a received message in flight (s2n_int_misc)"
  (string_of_bool(has_sub (def_rhs s2n_int_misc)
     `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`)) "true";;


(* ---- the states inside a call (toplevel_handlers.ml, T146) -------------- *)

let t146_check id desc got expect =
  Printf.printf "T146 %-6s %s %s (got %s, expected %s)\n%!" id
    (if got = expect then "PASS" else "FAIL") desc got expect;;

t146_check "1.1"
  "the contracts inside a call have the six decoders at every use"
  (string_of_bool
    (let tm = list_mk_conj
        [concl s2n_hs_send_contract_in; concl s2n_hs_recv_contract_in;
         concl s2n_hs_ccs_send_contract_in; concl s2n_hs_ccs_recv_contract_in]
     in forall (fun n -> t140_has_dec n tm)
          ["s2n_srv_inv_send_in"; "s2n_srv_inv_pend_in"])) "true";;

t146_check "1.2"
  "the send contract inside a call fixes ss' = ss unless it is the ServerHello"
  (string_of_bool(has_sub (def_rhs s2n_hs_send_contract_in)
                          `(~sh ==> ss' = tls_g_ss g)`)) "true";;

t146_check "1.3"
  "the invariants inside a call have the core of the internal part and the \
   memory part of a state inside a call, not s2n_srv_int2 or s2n_srv_mem"
  (string_of_bool(
     forall (fun th ->
       can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = "s2n_srv_int_core")) (concl th) &&
       can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = "s2n_srv_mem_in")) (concl th) &&
       not(can (find_term (fun t -> is_const t &&
                        (fst(dest_const t) = "s2n_srv_int2" ||
                         fst(dest_const t) = "s2n_srv_mem"))) (concl th)))
       [s2n_srv_inv_send_in; s2n_srv_inv_pend_in])) "true";;

t146_check "1.4"
  "the fields inside a call say negotiate_in_use 1 (that between calls says 0)"
  (string_of_bool(
     has_sub (def_rhs s2n_srv_fields_in)
       `read (memory :> bytes8
               (word_add conn (word s2n_connection__negotiate_in_use))) s =
        word 1` &&
     has_sub (def_rhs s2n_srv_fields)
       `read (memory :> bytes8
               (word_add conn (word s2n_connection__negotiate_in_use))) s =
        word 0`)) "true";;

t146_check "1.5"
  "the definitions inside a call have no hypothesis and no free variable"
  (string_of_bool(forall (fun th -> hyp th = [] && frees(concl th) = [])
     [s2n_srv_fields_in; s2n_srv_record_consumed; s2n_srv_pending_in_h;
      s2n_srv_mem_in; s2n_srv_io_hmsg; s2n_srv_inv_send_in;
      s2n_srv_inv_pend_in; s2n_hs_send_contract_in; s2n_hs_recv_contract_in;
      s2n_hs_ccs_send_contract_in; s2n_hs_ccs_recv_contract_in])) "true";;

Printf.printf "TOPLEVEL CHECKS DONE\n%!";;
