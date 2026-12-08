(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_recv_buffer_in(conn, n) in the image, as in                           *)
(* s2n_recv_buffer_in_heap_spec.ml (read its header for what the function    *)
(* does and for the allocator), for a receive callback whose contract is at  *)
(* the stack window cbw (the environments of the callers give a window that  *)
(* is not 256). The statement is that of s2n_recv_buffer_in_heap_spec.ml     *)
(* with these changes only: a new variable cbw:num (the last one), the       *)
(* hypothesis 256 <= cbw, the callback contract s2n_recv_contract_of1 at     *)
(* the window cbw in place of 256, and the stack window skh + 192 + cbw      *)
(* wherever the statement of that file has skh + 448 (the stack that the     *)
(* function uses is its frame of 48 bytes, the windows skh + 192 of          *)
(* s2n_stuffer_resize_if_empty and 224 of s2n_stuffer_shift, and the window  *)
(* 144 + cbw of s2n_read_in_bytes, below it; the window of the statement is  *)
(* the sum of the three sizes of the largest callees, as there). The         *)
(* statement of s2n_recv_buffer_in_heap_spec.ml is the case cbw = 256.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_codes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_heap_spec.ml";;

let S2N_RECV_BUFFER_IN_HEAP_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  let stmt = S2N_RECV_BUFFER_IN_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let win = rfc_map (fun t -> t = `skh + 448`)
                    (fun _ -> `skh + 192 + cbw`) in
  let hcs = map (fun t ->
    if is_imp t && lhand t = `~(recvf:int64 = word 0)` then
      rfc_map (fun u -> u = `256`) (fun _ -> `cbw:num`) t
    else t) (conjuncts hyp) in
  list_mk_forall(vs @ [`cbw:num`],
    mk_imp(win(list_mk_conj (`256 <= cbw` :: hcs)),win ens));;

let () =
  if frees S2N_RECV_BUFFER_IN_HEAP_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_RECV_BUFFER_IN_HEAP_CBW_..._STMT";;

let S2N_RECV_BUFFER_IN_HEAP_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_RECV_BUFFER_IN_HEAP_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
