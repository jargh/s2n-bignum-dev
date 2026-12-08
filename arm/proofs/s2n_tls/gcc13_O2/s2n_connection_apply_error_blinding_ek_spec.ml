(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The EK variant (error code kept, s2n_ek.ml) of the statement of           *)
(* s2n_connection_apply_error_blinding                                       *)
(* (s2n_connection_apply_error_blinding_spec.ml: read its header for what    *)
(* the function does) and of its contract s2n_blinding_contract_gcc13_O2.    *)
(*                                                                           *)
(* The committed statement fixes the error code after the call only on the   *)
(* paths that report an error itself (S2N_ERR_NULL, S2N_ERR_CANCELLED): its  *)
(* frame has the thread-local block, and the code e that the caller set      *)
(* (the ghost e of the statement, the 32-bit word at tlsb + tls_s2n_errno at *)
(* the call) is not said to be still there when the error is ignored (its    *)
(* type is OK or BLOCKED), when the connection is closed without delay, or   *)
(* when the delay has been waited. The variant has one more conjunct in the  *)
(* postcondition (the precondition and the frame are those of the committed  *)
(* statement):                                                               *)
(*                                                                           *)
(*     the code after the call is e, or it is not ignored by the blinding    *)
(*     (s2n_blinding_ignored_gcc13_O2: its type is not OK or BLOCKED)        *)
(*                                                                           *)
(* True of the code: when e is ignored, or the function stops before it      *)
(* reports an error, nothing writes the code; the errors that it reports    *)
(* (NULL, CANCELLED) and those of the callees that fail (s2n_stuffer_wipe,   *)
(* s2n_connection_calculate_blinding, s2n_public_random, s2n_timer_start)    *)
(* have types other than OK and BLOCKED. s2n_read_full_record uses it: the   *)
(* blinding is applied after a failed parse of the header or of the record   *)
(* (the code is BAD_MESSAGE or another code of the parse, not of the         *)
(* blocked type), and the code afterwards must still not be of the blocked   *)
(* type. s2n_blinding_contract_ek_gcc13_O2 is the contract with the same     *)
(* clause: the committed contract with the conjunct added to its             *)
(* postcondition.                                                            *)
(*                                                                           *)
(* One hypothesis differs from the committed statement: the contract of      *)
(* s2n_public_random is s2n_public_random_contract_ek_gcc13_O2               *)
(* (s2n_public_random_contract_ek.ml: a success keeps the code, a failure    *)
(* leaves a code that is not ignored) in place of the committed contract,    *)
(* which says nothing of the code after a success (the clause could not be   *)
(* proved on the paths that call it). The EK contract of s2n_public_random   *)
(* implies the committed one (S2N_PUBLIC_RANDOM_CONTRACT_EK_IMP) but not     *)
(* conversely, so the committed statement and contract (whose hypothesis is  *)
(* the weaker one) do not follow from the EK ones: they keep their own proof *)
(* (s2n_connection_apply_error_blinding_proof.ml) and lemma, and there is no *)
(* lemma that the committed blinding contract follows from the EK one. The  *)
(* chain of variants that the proof uses (the callees whose frame has the    *)
(* thread-local block are replaced by their EK variants; the others need     *)
(* none: s2n_error_get_type, s2n_atomic_flag_set, the contract of            *)
(* nanosleep, the clock callback, memset and the contract of AWS-LC):        *)
(* s2n_stuffer_wipe_ek, s2n_connection_calculate_blinding_ek,                *)
(* s2n_timer_start_ek, and the contract of s2n_public_random                 *)
(* (s2n_public_random_contract_ek_gcc13_O2).                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_public_random_contract_ek.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

(* The clause: the code at tlsb in the state s is e, or it is not ignored   *)

let s2n_blinding_ek_clause (s:term) : term =
  let c = ek_errno `tlsb:int64` s in
  mk_disj(mk_eq(c,`e:int32`),
          mk_neg(mk_comb(`s2n_blinding_ignored_gcc13_O2`,c)));;

(* The committed statement or contract with the EK contract of               *)
(* s2n_public_random as its hypothesis.                                      *)

let s2n_blinding_ek_pubrand (tm:term) : term =
  let old_name = "s2n_public_random_contract_gcc13_O2"
  and new_name = "s2n_public_random_contract_ek_gcc13_O2" in
  let rec go t =
    match t with
      Const(n,ty) when n = old_name ->
        mk_const(new_name,type_match (get_const_type new_name) ty [])
    | Comb(a,b) -> mk_comb(go a,go b)
    | Abs(v,b) -> mk_abs(v,go b)
    | _ -> t in
  let tm' = go tm in
  if tm' = tm then failwith "s2n_blinding_ek_pubrand" else tm';;

let S2N_CONNECTION_APPLY_ERROR_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 =
  ek_add_post s2n_blinding_ek_clause
   (s2n_blinding_ek_pubrand
     S2N_CONNECTION_APPLY_ERROR_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   );;

let () =
  if frees
   S2N_CONNECTION_APPLY_ERROR_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_CONNECTION_APPLY_ERROR_BLINDING_EK_..._STMT";;

let S2N_CONNECTION_APPLY_ERROR_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_APPLY_ERROR_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* The contract: that of s2n_connection_apply_error_blinding_spec.ml with    *)
(* the EK contract of s2n_public_random and the clause added to its          *)
(* postcondition, with the same parameters.                                  *)

let s2n_blinding_contract_ek_gcc13_O2 =
  let th = SPEC_ALL s2n_blinding_contract_gcc13_O2 in
  let l,r = dest_eq(concl th) in
  let c,args = strip_comb l in
  let r' = ek_add_post s2n_blinding_ek_clause (s2n_blinding_ek_pubrand r) in
  new_definition
   (mk_eq(list_mk_comb(mk_var("s2n_blinding_contract_ek_gcc13_O2",type_of c),
                       args),r'));;
