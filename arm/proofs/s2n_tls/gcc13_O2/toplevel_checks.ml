(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Regression checks of the statements of the top-level theorem on the image *)
(* side (toplevel_env.ml, toplevel_stmt.ml): the statement-level checks of   *)
(* the second and third reviews that look at the shape of the environment,   *)
(* the handler contracts and the runs of calls. The memory definitions       *)
(* (toplevel_mem.ml) are tested on the dumps of the image by the memory      *)
(* regression (TOPLEVEL_DESIGN.md, 1.6).                                     *)
(* ========================================================================= *)

needs "common/tls13_server_checks.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_stmt.ml";;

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
Printf.printf "TOPLEVEL CHECKS DONE\n%!";;
