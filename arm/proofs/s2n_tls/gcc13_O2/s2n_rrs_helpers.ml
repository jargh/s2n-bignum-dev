(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ         *)
(* DRIVER: helpers of the proofs of the postcondition of the call (the facts *)
(* of a goal by their terms, conjunctions as lists, chains of equations).    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Helpers: the facts of the goal by their terms, conjunctions as lists.     *)
(* ------------------------------------------------------------------------- *)

let rrs_pq_has_const name t =
  can (find_term (fun u -> is_const u && fst(dest_const u) = name)) t;;

let rec rrs_pq_flatc th =
  if is_conj(concl th) then
    rrs_pq_flatc(CONJUNCT1 th) @ rrs_pq_flatc(CONJUNCT2 th)
  else [th];;

let rrs_pq_asm_of t asl = snd(find (fun (_,th) -> concl th = t) asl);;
let rrs_pq_asm_eq_of v asl =
  snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = v) asl);;
let rrs_pq_def_of defs n =
  find (fun th -> let l = lhs(concl th) in is_var l && fst(dest_var l) = n)
       (rrs_pq_flatc defs);;

(* prove a goal with assumptions by a tactic *)

let rrs_pq_prove (asl:(string*thm) list) (c:term) (tac:tactic) : thm =
  let gs = mk_goalstate (asl,c) in
  let (_,sgs,just) = by tac gs in
  if sgs = [] then just null_inst []
  else failwith "rrs_pq_prove: unsolved goals";;

(* the theorem of a conjunction of assumptions: split only when the whole    *)
(* conjunction is not an assumption                                          *)

let rec rrs_pq_prove_conj asl p =
  try rrs_pq_asm_of p asl with Not_found | Failure _ ->
    if is_conj p then
      CONJ (rrs_pq_prove_conj asl (lhand p)) (rrs_pq_prove_conj asl (rand p))
    else failwith "rrs_pq_prove_conj";;

(* a chain of equations from l to r *)

let rec rrs_pq_chain (eqs:thm list) (l:term) (r:term) (depth:int) : thm =
  if l = r then REFL l
  else if depth = 0 then failwith "rrs_pq_chain"
  else tryfind (fun th ->
    if lhs(concl th) = l then
      TRANS th (rrs_pq_chain eqs (rhs(concl th)) r (depth-1))
    else failwith "no") eqs;;

let rrs_pq_has_var name t =
  can (find_term (fun u -> is_var u && fst(dest_var u) = name)) t;;
