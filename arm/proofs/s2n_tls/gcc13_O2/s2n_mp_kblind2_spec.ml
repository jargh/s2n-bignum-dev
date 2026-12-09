(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE REPAIRED STATEMENT OF THE BLINDNESS OF THE MEMORY PART K TO THE       *)
(* WRITES OF THE CALLEES OF s2n_handshake_message_process (assumed lemma).   *)
(*                                                                           *)
(* S2N_MP_KBLIND (s2n_mp_kblind_spec.ml) is false as stated. The last two    *)
(* regions of s2n_mp_wbuf are read through POINTERS of the state: the blob   *)
(* of `in` (its data pointer and its high water mark) and the blob of        *)
(* handshake.io. The invariant K fixes the pointer of handshake.io (a live   *)
(* block that the connection owns, apart from the other blocks), but not     *)
(* the data pointer of `in`: s2n_owned gives the empty region for a stuffer  *)
(* whose flags byte has bit 0 clear, and `in` does not own its blob. A       *)
(* state in which the data pointer of `in` is conn + 2752 and its high water *)
(* mark is 833 satisfies K (the struct that s2n_int_ch reads), and the       *)
(* written region then covers bytes that K reads: the lemma has a            *)
(* counterexample. The facts that fix the pointer are in the stuffer part of *)
(* the head invariant (S2N_MP_HEAD_SPLIT, S2N_MP_MID_SPLIT: the callers have *)
(* them at the state s before the callees): s2n_int_bufs (the data of `in`   *)
(* is NULL or the data of buffer_in plus 5, and its size plus 5 is at most   *)
(* the size of buffer_in; the cursors of the stuffers are in order),         *)
(* s2n_int_shape (header_in is the inline buffer of the connection, the      *)
(* blob of buffer_in is owned) and s2n_int_blobs (the blob of buffer_in is a *)
(* live block of its allocated size).                                        *)
(*                                                                           *)
(* S2N_MP_KBLIND2 is S2N_MP_KBLIND with these three facts at s added to the  *)
(* antecedent, after ~bit 0 of the flags of `in` and before s2n_mp_K. The    *)
(* bits clause (s2n_mp_bits: bit 0 of the flags bytes of header_in,          *)
(* buffer_in and in) is complete for this list of regions: the other         *)
(* stuffers whose flags s2n_owned reads (out, alert_in) are not written.     *)
(* The statement is built from S2N_MP_KBLIND_STMT: if that statement has     *)
(* the three facts already (the landing that repairs it in place), they are  *)
(* not added again.                                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_spec.ml";;

let S2N_MP_KBLIND2_STMT =
  let (vs,body) = strip_forall S2N_MP_KBLIND_STMT in
  let (ant,con) = dest_imp body in
  let cs = conjuncts ant in
  let stuf = conjuncts
   `s2n_int_bufs (conn:int64) (live:H->(int64#num)list) (h:H)
      (s:armstate) /\
    s2n_int_shape conn s /\ s2n_int_blobs conn live h s` in
  let is_stuf c = (try mem (fst(dest_const(fst(strip_comb c))))
                        ["s2n_int_bufs"; "s2n_int_shape"; "s2n_int_blobs"]
                   with Failure _ -> false) in
  let ant' =
    if exists is_stuf cs then ant
    else
      (let (before,after) =
         (match chop_list 3 cs with
            (b,a) -> (b,a)) in
       list_mk_conj(before @ stuf @ after)) in
  list_mk_forall(vs,mk_imp(ant',con));;

let () = if frees S2N_MP_KBLIND2_STMT <> [] then
  failwith ("S2N_MP_KBLIND2_STMT has frees: " ^ String.concat " "
    (map (fun v -> fst(dest_var v)) (frees S2N_MP_KBLIND2_STMT)));;

let S2N_MP_KBLIND2 = assume_spec S2N_MP_KBLIND2_STMT;;
