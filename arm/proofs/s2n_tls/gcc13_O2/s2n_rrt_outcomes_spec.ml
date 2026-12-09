(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the outcomes of the call.    *)
(*                                                                           *)
(* The postcondition of the heap-aware callee (T2) has the cases: the       *)
(* status of the record 1 (not at the head: it is 0 there), the allocation   *)
(* of the input buffer fails, and otherwise the m bytes read from the        *)
(* callback (existentially, with the position off of the fragment in the     *)
(* block and the cursors hF, w) and the cases of the bytes that the stream   *)
(* then has: fewer than five (the header is incomplete), a header that the   *)
(* library rejects (the type or the version), the record is not complete    *)
(* (the fragment is incomplete), the record is complete and fails (the       *)
(* decryption, the unpadding, the length) or succeeds. The proof of          *)
(* S2N_RRT_POSTQ (s2n_rrt_postq_proof.ml) is by these cases (the lemmas of   *)
(* the frame supply the part of the postcondition of the driver that the     *)
(* frame keeps); each case is one of the eight statements below (assumed     *)
(* here, proved in their own files):                                         *)
(*  - S2N_RRT_RDF_ALLOC: the allocation fails: the failed outcome of         *)
(*    s2n_rio_rdf with nothing read;                                         *)
(*  - S2N_RRT_RDF_HDR_F, S2N_RRT_RDF_HDR_B: fewer than five bytes, the error *)
(*    is not of the blocked type (the failed outcome) or it is (the blocked  *)
(*    outcome), with the m bytes added to the ghost state;                   *)
(*  - S2N_RRT_RDF_BAD: the header is rejected: the failed outcome;           *)
(*  - S2N_RRT_RDF_FRAG_F, S2N_RRT_RDF_FRAG_B: the record is not complete,    *)
(*    as for the header;                                                     *)
(*  - S2N_RRT_RDF_CFAIL: the record is complete and the call fails: the      *)
(*    failed outcome;                                                        *)
(*  - S2N_RRT_RDOK: the record is complete and the call succeeds: the        *)
(*    outcome s2n_rio_rdok with the record in `in`.                          *)
(* The premises of each statement are those of the lift (the hypotheses,     *)
(* the state at the entry, the definitions of the ghosts, the hypotheses of  *)
(* T2, the facts SIDE), the frame of T2 and the facts of the case of the     *)
(* postcondition of T2.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_stmts_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The cases of the postcondition of T2.                                     *)
(* ------------------------------------------------------------------------- *)

let (rrt_q0,rrt_q1,rrt_q2,rrt_q3,rrt_q4) =
  match conjuncts rrt_t2post_s' with
    [a;b;c;d;e] -> (a,b,c,d,e)
  | _ -> failwith "s2n_rrt_outcomes_spec: the postcondition has not 5 parts";;

let (rrt_isv_c,(rrt_q2a,rrt_q2e)) = dest_cond rrt_q2;;
let (rrt_alloc_c,(rrt_q2b,rrt_q2c)) = dest_cond rrt_q2e;;
let (rrt_ph0,rrt_ph1,rrt_pex) =
  match conjuncts rrt_q2c with
    [a;b;c] -> (a,b,c)
  | _ -> failwith "s2n_rrt_outcomes_spec: the branch has not 3 conjuncts";;
let (rrt_mw,rrt_pexb) = strip_exists rrt_pex;;
let (rrt_m_le,rrt_inp_tie,rrt_sel) =
  match conjuncts rrt_pexb with
    [a;b;c] -> (a,b,c)
  | _ -> failwith "s2n_rrt_outcomes_spec: the existential has not 3 parts";;
let (rrt_c1,(rrt_b1,rrt_rest1)) = dest_cond rrt_sel;;
let (rrt_c2,(rrt_b2,rrt_rest2)) = dest_cond rrt_rest1;;
let (rrt_c3,(rrt_b3,rrt_b4)) = dest_cond rrt_rest2;;

(* the two outcomes of the statement of the driver *)

let rrt_outcomes = last (conjuncts rrt_post_s');;
let (rrt_rdf_ex,rrt_rdok_ex) = dest_disj rrt_outcomes;;

let rrt_x0_neg = `~(read X0 s' = word 0)`;;
let rrt_x0_zero = `read X0 s' = word 0`;;

(* the error of the callee is of the blocked type (S2N_ERR_IO_BLOCKED) *)

let rrt_blk =
 `read (memory :> bytes32 (word_add (tlsb:int64) (word 32))) (s':armstate) =
  word 201326592:int32`;;

(* ------------------------------------------------------------------------- *)
(* The statements.                                                           *)
(* ------------------------------------------------------------------------- *)

let rrt_common_prem =
  [s2n_rio_hyps; rrt_mid_tm; rrt_defs_conj; rrt_t2hyp; rrt_side_tm];;

(* the premises after the common ones: the entry facts of the postcondition *)
(* and the branch, then the frame *)

let rrt_oc_stmt (facts:term list) (concl:term) : term =
  let body =
    mk_imp(list_mk_conj (rrt_common_prem @ facts @ [rrt_t2frame_ss]),concl) in
  list_mk_forall(frees body,body);;

let rrt_not_alloc = mk_neg rrt_alloc_c;;
let rrt_not_c1 = mk_neg rrt_c1 and rrt_not_c2 = mk_neg rrt_c2
and rrt_not_c3 = mk_neg rrt_c3;;

let rrt_branch = [rrt_not_alloc; rrt_ph0; rrt_ph1; rrt_m_le; rrt_inp_tie];;

let S2N_RRT_RDF_ALLOC_STMT =
  rrt_oc_stmt [rrt_q0; rrt_q1; rrt_alloc_c; rrt_q2b; rrt_q3; rrt_q4]
              rrt_rdf_ex;;

let S2N_RRT_RDF_HDR_F_STMT =
  rrt_oc_stmt ([rrt_q0; rrt_q1] @ rrt_branch @ [rrt_c1; rrt_b1; rrt_q3;
                                                rrt_q4; mk_neg rrt_blk])
              rrt_rdf_ex;;

let S2N_RRT_RDF_HDR_B_STMT =
  rrt_oc_stmt ([rrt_q0; rrt_q1] @ rrt_branch @ [rrt_c1; rrt_b1; rrt_q3;
                                                rrt_q4; rrt_blk])
              rrt_rdf_ex;;

let S2N_RRT_RDF_BAD_STMT =
  rrt_oc_stmt ([rrt_q0; rrt_q1] @ rrt_branch @ [rrt_not_c1; rrt_c2; rrt_b2;
                                                rrt_q3; rrt_q4])
              rrt_rdf_ex;;

let S2N_RRT_RDF_FRAG_F_STMT =
  rrt_oc_stmt ([rrt_q0; rrt_q1] @ rrt_branch @ [rrt_not_c1; rrt_not_c2;
                                                rrt_c3; rrt_b3; rrt_q3;
                                                rrt_q4; mk_neg rrt_blk])
              rrt_rdf_ex;;

let S2N_RRT_RDF_FRAG_B_STMT =
  rrt_oc_stmt ([rrt_q0; rrt_q1] @ rrt_branch @ [rrt_not_c1; rrt_not_c2;
                                                rrt_c3; rrt_b3; rrt_q3;
                                                rrt_q4; rrt_blk])
              rrt_rdf_ex;;

let S2N_RRT_RDF_CFAIL_STMT =
  rrt_oc_stmt ([rrt_q0; rrt_q1] @ rrt_branch @ [rrt_not_c1; rrt_not_c2;
                                                rrt_not_c3; rrt_b4;
                                                rrt_x0_neg; rrt_q3; rrt_q4])
              rrt_rdf_ex;;

let S2N_RRT_RDOK_STMT =
  rrt_oc_stmt ([rrt_q0; rrt_q1] @ rrt_branch @ [rrt_not_c1; rrt_not_c2;
                                                rrt_not_c3; rrt_b4;
                                                rrt_x0_zero; rrt_q3; rrt_q4])
              rrt_rdok_ex;;

let () = List.iter (fun (n,t) ->
  if frees t <> [] then failwith ("s2n_rrt_outcomes_spec: frees in " ^ n))
  ["RDF_ALLOC",S2N_RRT_RDF_ALLOC_STMT; "RDF_HDR_F",S2N_RRT_RDF_HDR_F_STMT;
   "RDF_HDR_B",S2N_RRT_RDF_HDR_B_STMT; "RDF_BAD",S2N_RRT_RDF_BAD_STMT;
   "RDF_FRAG_F",S2N_RRT_RDF_FRAG_F_STMT;
   "RDF_FRAG_B",S2N_RRT_RDF_FRAG_B_STMT;
   "RDF_CFAIL",S2N_RRT_RDF_CFAIL_STMT; "RDOK",S2N_RRT_RDOK_STMT];;

let S2N_RRT_RDF_ALLOC = assume_spec S2N_RRT_RDF_ALLOC_STMT;;
let S2N_RRT_RDF_HDR_F = assume_spec S2N_RRT_RDF_HDR_F_STMT;;
let S2N_RRT_RDF_HDR_B = assume_spec S2N_RRT_RDF_HDR_B_STMT;;
let S2N_RRT_RDF_BAD = assume_spec S2N_RRT_RDF_BAD_STMT;;
let S2N_RRT_RDF_FRAG_F = assume_spec S2N_RRT_RDF_FRAG_F_STMT;;
let S2N_RRT_RDF_FRAG_B = assume_spec S2N_RRT_RDF_FRAG_B_STMT;;
let S2N_RRT_RDF_CFAIL = assume_spec S2N_RRT_RDF_CFAIL_STMT;;
let S2N_RRT_RDOK = assume_spec S2N_RRT_RDOK_STMT;;
