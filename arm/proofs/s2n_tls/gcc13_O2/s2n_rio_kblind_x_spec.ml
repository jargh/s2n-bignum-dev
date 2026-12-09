(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BLINDNESS OF THE PARTS Kx OF THE INVARIANT THAT READ THE HEAP TO THE  *)
(* WRITES OF THE CALL OF s2n_read_full_record, FOR EVERY OUTCOME.            *)
(*                                                                           *)
(* The parts of the head invariant that do not read the stuffers written by  *)
(* the read, and that S2N_RIO_KBLIND_N leaves out because they depend on the *)
(* heap model or on the owned blocks of the connection (which change with    *)
(* the block of buffer_in and the stuffer `in`): the stored ClientHello      *)
(* (s2n_int_ch), the heap part (s2n_mp_heap_k: the blocks that the           *)
(* connection owns, the configuration and the certificates, the foreign      *)
(* regions that the invariant reads) and the bytes of handshake.io           *)
(* (s2n_srv_hs_in with the bytes hb that the state before has). The lemma    *)
(* has the antecedent of S2N_RIO_KBLIND_N, the state before with its         *)
(* handshake.io bytes, and holds at every state that agrees with it outside  *)
(* the regions of N (the regions of AWS-LC and of the MAC state and          *)
(* sequence number of the crypto parameters among them), except on the free  *)
(* bytes of the allocator, and in which the owned blocks of the stuffers     *)
(* are as the callee leaves them:                                            *)
(*  - the alloced flag of buffer_in is as before; the block of buffer_in is  *)
(*    the old one (its pointer and size are as before) or, if the connection *)
(*    had none, a new one: a live block of the heap model after, apart from  *)
(*    every live block of the heap model before;                             *)
(*  - the stuffer `in` does not own a block (the bit 0 of its flags is       *)
(*    clear: it is a view of the block of buffer_in) or is as before (the    *)
(*    flag, the data pointer and the size).                                  *)
(* The parts hold at the new state and the new heap model h'. The           *)
(* part s2n_int_ch has the version bytes of the first record (the bytes      *)
(* 3585 and 3586 of the connection) outside its read set, which are written *)
(* by the read; its agreement lemma of the invariant (S2N_AGREE_CH) reads    *)
(* the whole struct of 840 bytes, the proof here the first 833 bytes that    *)
(* the view of the stored hello reads.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__buffer_in__blob__data";
   "s2n_connection__buffer_in__blob__size";
   "s2n_connection__buffer_in__alloced"; "s2n_connection__in";
   "s2n_connection__in__alloced"; "s2n_connection__in__blob__data";
   "s2n_connection__in__blob__size"];;

(* the fields of the connection at the state st, by the offsets of the       *)
(* blobs and the flags bytes of the stuffers buffer_in (1672) and in (1712)  *)
let s2n_rkx_r64 (off:int) (st:string) : string =
  "read (memory :> bytes64 (word_add conn (word " ^ string_of_int off ^
  "))) " ^ st
and s2n_rkx_r32 (off:int) (st:string) : string =
  "read (memory :> bytes32 (word_add conn (word " ^ string_of_int off ^
  "))) " ^ st
and s2n_rkx_r8 (off:int) (st:string) : string =
  "read (memory :> bytes8 (word_add conn (word " ^ string_of_int off ^
  "))) " ^ st;;

(* the facts about the owned blocks of the stuffers at the state s'          *)
let s2n_rkx_fact_bit : string =
  "(bit 0 (" ^ s2n_rkx_r8 1708 "s'" ^ ") <=> bit 0 (" ^
  s2n_rkx_r8 1708 "s" ^ "))";;

let s2n_rkx_fact_blob : string =
  "((" ^ s2n_rkx_r64 1672 "s'" ^ " = " ^ s2n_rkx_r64 1672 "s" ^ " /\\ " ^
  s2n_rkx_r32 1680 "s'" ^ " = " ^ s2n_rkx_r32 1680 "s" ^ ") \\/ (" ^
  s2n_rkx_r64 1672 "s" ^ " = word 0 /\\ ~(" ^ s2n_rkx_r64 1672 "s'" ^
  " = word 0) /\\ MEM (" ^ s2n_rkx_r64 1672 "s'" ^ ",val(" ^
  s2n_rkx_r32 1680 "s'" ^ ")) ((live:H->(int64#num)list) (h':H)) /\\ \
   ALL (\\q:int64#num. nonoverlapping (" ^ s2n_rkx_r64 1672 "s'" ^
  ",val(" ^ s2n_rkx_r32 1680 "s'" ^ ")) q) (live h)))";;

let s2n_rkx_fact_in : string =
  "(~bit 0 (" ^ s2n_rkx_r8 1748 "s'" ^ ") \\/ (bit 0 (" ^
  s2n_rkx_r8 1748 "s" ^ ") /\\ " ^ s2n_rkx_r64 1712 "s'" ^ " = " ^
  s2n_rkx_r64 1712 "s" ^ " /\\ " ^ s2n_rkx_r32 1720 "s'" ^ " = " ^
  s2n_rkx_r32 1720 "s" ^ "))";;

let s2n_rkx_ms' : string =
  "(tls_ev_msgs (APPEND (tls_g_tr g') (tls_g_fl g')))";;

let S2N_RIO_KBLIND_X_STMT =
  let t = s2n_rio_kb_stmt
   "s2n_srv_hs_in conn (hb:byte list) s /\\"
   ("s2n_rio_blind \
       (\\s'. (" ^ s2n_rkx_fact_bit ^ " /\\ " ^ s2n_rkx_fact_blob ^ " /\\ " ^
              s2n_rkx_fact_in ^ ") \
              ==> s2n_int_ch conn live (h':H) " ^ s2n_rkx_ms' ^ " s' /\\ \
                  s2n_mp_heap_k pc cfg conn live h' " ^ s2n_rkx_ms' ^
                  " s' /\\ \
                  s2n_srv_hs_in conn hb s') \
       (APPEND (s2n_rio_wrd conn s) \
          (APPEND (s2n_rio_wcp conn s) [" ^ s2n_rio_kb_win ^ "; ka,kl])) \
       regions live h s") in
  let (vs,body) = strip_forall t in
  list_mk_forall(vs @ [`hb:byte list`],body);;

let () =
  let t = S2N_RIO_KBLIND_X_STMT in
  if frees t <> [] then
    failwith ("KBLIND_X has frees: " ^
              String.concat " " (map (fun v -> fst(dest_var v)) (frees t)));
  let tvs = map dest_vartype (type_vars_in_term t) in
  if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"] <> []
  then failwith "KBLIND_X has invented type variables";;

let S2N_RIO_KBLIND_X = assume_spec S2N_RIO_KBLIND_X_STMT;;
