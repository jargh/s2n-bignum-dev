(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness of the kept parts of the invariant to the regions that the  *)
(* tail L972 of the write pass writes, for states that agree with the entry  *)
(* state only on the bytes that are in a live block or apart from the        *)
(* regions of the allocator (S2N_L972K_BLIND1 and S2N_L972_KBLIND1_CFG).     *)
(*                                                                           *)
(* S2N_L972K_BLIND0 (s2n_l972k_spec.ml) and S2N_L972_KBLIND0_CFG             *)
(* (s2n_l972_kept_spec.ml) assume that the states agree at every byte        *)
(* outside s2n_l972_W. When the tail runs the callbacks of the secrets       *)
(* update (the server Finished), the frames of the callees have MAYCHANGE    *)
(* (MAP f regions): the free bytes of the regions of the allocator may       *)
(* change, only the live blocks are kept, so that premise cannot be met.     *)
(* The parts of the invariant read the pieces of the connection (a live      *)
(* block), the known regions (apart from the regions of the allocator) and   *)
(* the live blocks, never a free byte of the heap, so these statements ask   *)
(* for the agreement at the bytes of those two kinds only:                   *)
(*   !a. ALL (nonoverlapping (a,1)) (s2n_l972_W ...) /\                      *)
(*       (ALL (nonoverlapping (a,1)) regions \/                              *)
(*        EX (contained (a,1)) (live h))                                     *)
(*       ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s.     *)
(* The rest of each statement is that of the statement with the weaker       *)
(* premise, which follows from these (the premise there implies this one).   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972k_spec.ml";;

(* the premise of the agreement at the bytes in a live block or apart from   *)
(* the regions of the allocator: the conjunct with s2n_l972_W of the         *)
(* antecedent is weakened, the rest of the statement is kept                 *)
let s2n_l972k_blind1_weaken (tm:term) : term =
  let isagree c =
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "s2n_l972_W")) c in
  let weaken c =
    let (a,b) = dest_forall c in
    let (p,q) = dest_imp b in
    let ex = vsubst [a,`a:int64`]
      `ALL (nonoverlapping (a:int64,1)) (regions:(int64#num)list) \/
       EX (contained (a:int64,1)) ((live:H->(int64#num)list) (h:H))` in
    mk_forall(a,mk_imp(mk_conj(p,ex),q)) in
  let rec go tm =
    if is_conj tm then mk_conj(go (lhand tm),go (rand tm))
    else if is_forall tm && isagree tm then weaken tm
    else tm in
  let tm' = go tm in
  if tm' = tm then failwith "s2n_l972k_blind1_weaken: no agreement premise"
  else tm';;

let S2N_L972K_BLIND1_STMT =
  let vs,body = strip_forall S2N_L972K_BLIND0_STMT in
  let ant,con = dest_imp body in
  list_mk_forall(vs,mk_imp(s2n_l972k_blind1_weaken ant,con));;

(* the configuration relation, with the equation of the decoder of the keys  *)
(* of the certificates at the two states (S2N_L972_KBLIND0_CFG)              *)
let S2N_L972_KBLIND1_CFG_STMT =
  let vs,body = strip_forall S2N_L972_KBLIND0_CFG_STMT in
  let ant,con = dest_imp body in
  list_mk_forall(vs,mk_imp(s2n_l972k_blind1_weaken ant,con));;

let () = if frees S2N_L972K_BLIND1_STMT <> [] ||
            frees S2N_L972_KBLIND1_CFG_STMT <> []
         then failwith "S2N_L972K_BLIND1_STMT: free variables";;

let S2N_L972K_BLIND1 = assume_spec S2N_L972K_BLIND1_STMT;;
let S2N_L972_KBLIND1_CFG = assume_spec S2N_L972_KBLIND1_CFG_STMT;;
