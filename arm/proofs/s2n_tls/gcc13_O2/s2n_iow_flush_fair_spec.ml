(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The fair variant (s2n_send_fair.ml) of the statement of s2n_flush for a   *)
(* connection with no pending warning alert (s2n_iow_flush_spec.ml: read its *)
(* header for what the function does; it is the flush that the driver of the *)
(* handshake and s2n_handshake_message_send call): the same precondition,    *)
(* frame and postcondition, with three more variables inp:num->byte list,    *)
(* fair:bool and n:num (in this order, the last), the hypothesis that the    *)
(* send callback meets the contract s2n_send_contract_of1 fair f n .. inp    *)
(* outp intr (s2n_io_fair.ml) in place of the committed contract, the stack  *)
(* window of the function (64 bytes of frame, 64 more for                    *)
(* s2n_connection_send_stuffer and below them the 256 of the committed       *)
(* statement) as 128 + n bytes, the window n of the callback being a         *)
(* parameter (the environment of the drivers instantiates it with cbw) with  *)
(* the hypothesis 48 <= n as the first conjunct of the antecedent            *)
(* (s2n_stuffer_skip_read writes the 48 bytes below the frame of             *)
(* s2n_connection_send_stuffer, which the stack region must cover), and      *)
(* three more things in the postcondition:                                   *)
(*                                                                           *)
(*     inp(read (memory :> bytes(io,iol)) s) = inp st       (on every path)  *)
(*                                                                           *)
(* and, in the outcome of a failed flush (the result -1, *blocked 2):        *)
(*                                                                           *)
(*     the flags word of the connection (read (memory :> bytes32 conn) s) is *)
(*     the old one cfl, with bit 6 (write_fd_broken) set if errno (at eloc)  *)
(*     is 32 (EPIPE), as the statement of s2n_connection_send_stuffer says;  *)
(*     fair ==> errno (at eloc) is not 11 (EAGAIN), so that the code is not  *)
(*     S2N_ERR_IO_BLOCKED: a blocked flush needs a callback that is not      *)
(*     fair (s2n_flush is called with something to send in the failed        *)
(*     outcome: the callback was asked for a positive length).               *)
(*                                                                           *)
(* The first clause is what the invariant of the drivers needs after a       *)
(* failed flush (s2n_cfg_ok reads the bits of the first bytes of the         *)
(* connection); the cursors, the high water mark and the output of the       *)
(* callback of the failed outcome are those of the statement of              *)
(* s2n_iow_flush_spec.ml (the read cursor of out is the old one plus the     *)
(* number m of bytes sent, the write cursor and the high water mark are not  *)
(* changed): s2n_handshake_message_send restates its failed outcome on them. *)
(*                                                                           *)
(* The antecedent has one more fact than that of s2n_iow_flush_spec.ml: the  *)
(* region of the callbacks (io,iol) is apart from the stack region and from  *)
(* the thread-local block whatever conn and blocked are (the statement of    *)
(* s2n_iow_flush_spec.ml has the nonoverlapping facts of (io,iol) only for a *)
(* connection and a blocked pointer that are not NULL). The conjunct that    *)
(* inp of the region is as it was holds on every path, also for a NULL conn  *)
(* or blocked, where the function writes its frame and the thread-local      *)
(* block: io,iol is added to the two lists of regions that are apart from    *)
(* the stack region and from the thread-local block (the unconditional       *)
(* ones).                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_flush_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_send_fair.ml";;

let s2n_iff_export (fair:term) (inp:term) (qb:term) : term =
  let x0 = `read X0 s = word 0xffffffff` in
  let bl = `read (memory :> bytes32(blocked:int64)) s = word 2` in
  let cf = `read (memory :> bytes32(conn:int64)) s =
            (if read (memory :> bytes32(eloc:int64)) s = word 32
             then word_or (cfl:int32) (word 64) else cfl)` in
  let fr = vsubst [fair,`fair:bool`]
   `fair ==> ~(read (memory :> bytes32(eloc:int64)) s = word 11)` in
  fair_replace
   (fun t -> is_conj t && lhand t = x0 && is_conj(rand t) &&
             lhand(rand t) = bl)
   (fun t -> mk_conj(x0,mk_conj(bl,mk_conj(cf,mk_conj(fr,rand(rand t))))))
   qb;;

(* io,iol is added to the unconditional lists of regions apart from the      *)
(* stack region and from the thread-local block                              *)

let s2n_iff_io (stmt:term) : term =
  let l1 = `[(word pc:int64),libs2n_size;
             (word(pc + libs2n_data):int64),libs2n_data_size;
             (ea:int64),(el:num); (tlsb:int64),libs2n_tls_size]`
  and l1' = `[(word pc:int64),libs2n_size;
              (word(pc + libs2n_data):int64),libs2n_data_size;
              (ea:int64),(el:num); (tlsb:int64),libs2n_tls_size;
              (io:int64),(iol:num)]`
  and l2 = `[(word pc:int64),libs2n_size;
             (word(pc + libs2n_data):int64),libs2n_data_size;
             (ea:int64),(el:num)]`
  and l2' = `[(word pc:int64),libs2n_size;
              (word(pc + libs2n_data):int64),libs2n_data_size;
              (ea:int64),(el:num); (io:int64),(iol:num)]` in
  let all1 = `ALL (nonoverlapping (word_sub (stackpointer:int64)
                    (word(128 + n)),128 + n)):(int64#num)list->bool`
  and all2 = `ALL (nonoverlapping ((tlsb:int64),libs2n_tls_size)):
                (int64#num)list->bool` in
  let st' = s2n_sfv_rep [mk_comb(all1,l1),mk_comb(all1,l1');
                         mk_comb(all2,l2),mk_comb(all2,l2')] stmt in
  if st' = stmt then failwith "s2n_iff_io: nothing replaced" else st';;

let S2N_IOW_FLUSH_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_iff_io
   (s2n_sfv_variant 128 s2n_iff_export
     S2N_IOW_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT);;

let () =
  if frees S2N_IOW_FLUSH_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_IOW_FLUSH_FAIR_..._STMT: free variables";;

let S2N_IOW_FLUSH_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_IOW_FLUSH_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
