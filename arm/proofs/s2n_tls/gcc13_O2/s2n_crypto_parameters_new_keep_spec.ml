(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_crypto_parameters_new(new_params) in the image, as in                 *)
(* s2n_crypto_parameters_new_spec.ml, with the X.509 objects of AWS-LC's     *)
(* region (ka,kl) kept. The function changes that region only through the    *)
(* AWS-LC functions that its callees call: the digest functions keep the     *)
(* digest decoder ko and the AEAD and cipher functions keep the AEAD         *)
(* decoder ko' (crypto_contracts.ml, crypto_aead_contracts.ml). So for a     *)
(* decoder xv of the X.509 objects (s2n_x509_validator_init_spec.ml) that    *)
(* is a function of ko and of ko' (the two ties), the X.509 objects of the   *)
(* region at the end, whatever the outcome (the error reports, a failed      *)
(* allocation, a failure after it with the cleanup, or the success), are     *)
(* those of the contents m at the start: xv m' = xv m for the contents m' at *)
(* the return.                                                               *)
(*                                                                           *)
(* The statement is that of s2n_crypto_parameters_new_spec.ml with the       *)
(* decoder xv as its last variable, the two ties added to its hypotheses and *)
(* the conjunct ?m'. read (memory :> bytes(ka,kl)) s = m' /\ xv m' = xv m    *)
(* added to its postcondition, so it has all the hypotheses and conclusions  *)
(* of that statement (which it implies: instantiate xv with a constant).     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_new_spec.ml";;

(* The type of the X.509 objects must be the one defined in                  *)
(* s2n_x509_validator_init_spec.ml (an unknown name would parse as a type    *)
(* variable).                                                                *)

let () = ignore(get_type_arity "x509_obj");;

(* ------------------------------------------------------------------------- *)
(* The keeping variant of s2n_crypto_parameters_new: the statement of        *)
(* s2n_crypto_parameters_new_spec.ml with the decoder xv added (last         *)
(* variable), the ties of xv with ko and ko', and the conjunct xv m' = xv m  *)
(* added to the postcondition.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CRYPTO_PARAMETERS_NEW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  let stmt0 =
    S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs,bod = strip_forall stmt0 in
  let hyps,ens = dest_imp bod in
  let f,args = strip_comb ens in
  let arm,pre,post,frame = match args with
      [a;b;c;d] -> a,b,c,d | _ -> failwith "CPN_KEEP: unexpected statement" in
  let xv = `xv:num->int64->x509_obj option` in
  let ties = `(!m1 m2. (ko:num->K) m1 = ko m2
                       ==> (xv:num->int64->x509_obj option) m1 = xv m2) /\
              (!m1 m2. (ko':num->L) m1 = ko' m2
                       ==> (xv:num->int64->x509_obj option) m1 = xv m2)` in
  let s,pbody = dest_abs post in
  let extra = vsubst [s,`s:armstate`]
    `?m'. read (memory :> bytes(ka:int64,kl:num)) s = m' /\
          (xv:num->int64->x509_obj option) m' = xv (m:num)` in
  let post' = mk_abs(s,mk_conj(pbody,extra)) in
  let ens' = list_mk_comb(f,[arm;pre;post';frame]) in
  list_mk_forall(vs @ [xv],mk_imp(mk_conj(hyps,ties),ens'));;

let S2N_CRYPTO_PARAMETERS_NEW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CRYPTO_PARAMETERS_NEW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
