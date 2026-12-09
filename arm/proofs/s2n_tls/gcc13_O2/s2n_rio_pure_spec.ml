(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE ABSTRACT LEMMAS OF THE TAIL OF THE HANDSHAKE RECORDS of              *)
(* s2n_handshake_read_io (statements, assumed here; their proofs are in      *)
(* s2n_rio_pure_proof.ml).                                                   *)
(*                                                                           *)
(* The tail for a handshake record (type 22) calls                           *)
(* s2n_handshake_message_process at the ghost state g1 = s2n_rio_g1 g (word  *)
(* 22) d p k (the state after the record has been read: the record is in    *)
(* ri, its bytes in R, nothing in rest, the input shortened by the k bytes   *)
(* consumed), and has to conclude the postcondition of the driver at the     *)
(* ghost state g before the read. These lemmas are what that translation    *)
(* needs; they do not mention the memory (the escape and the failure are     *)
(* the definitions of toplevel_drivers.ml, which mention the region of the   *)
(* callbacks only through the ghost state g1 or g).                          *)
(*                                                                           *)
(*  - STEP, ESCAPE, UFAIL: a step of g1 is a step of g (the read is an       *)
(*    advance, tls_adv), so the escape and the failure after s2n_handshake_  *)
(*    message_process, stated for g1, are those of g;                        *)
(*  - CONT, RD_SHAPE: a continuation of g1 (the head after the messages of   *)
(*    the record) is a continuation of g, and the shape of the messages      *)
(*    that s2n_handshake_message_process leaves (tls_mp_shape) is the shape  *)
(*    of the read step (tls_rd_shape: TLS_RD_OF_MP of tls13_server_iter.ml); *)
(*  - READS, WIRE: the entry conditions of s2n_handshake_message_process     *)
(*    that depend only on the fields that the read keeps;                    *)
(*  - VIEW_MID: the view with unprocessed bytes (tls_view_mid) of g1 for the *)
(*    unprocessed handshake bytes hb ++ d, from the view of g and the wire   *)
(*    part s2n_rio_wire of g1 (tls_wire_in of the records with the new       *)
(*    record, tls_ri_epochs): the part of s2n_drv_inv_mid at that state that *)
(*    is not read from the memory.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_defs.ml";;

let S2N_RIO_PURE_STEP_STMT =
 `!P cfg fr fw (g:tls_ghost) (ty:byte) (d:byte list) (p:bool) (k:num)
    (g':tls_ghost) oc.
     tls_g_fl g = [] /\ k <= LENGTH (tls_g_inp g) /\
     tls_step P cfg fr fw (s2n_rio_g1 g ty d p k) g' oc
     ==> tls_step P cfg fr fw g g' oc`;;

let S2N_RIO_PURE_ESCAPE_STMT =
 `!P cfg fr fw io iol (inpf:num->byte list) (outpf:num->byte list)
    (g:tls_ghost) (ty:byte) (d:byte list) (p:bool) (k:num) (s:armstate).
     tls_g_fl g = [] /\ k <= LENGTH (tls_g_inp g) /\
     s2n_drv_escape P cfg fr fw io iol inpf outpf
       (s2n_rio_g1 g ty d p k) s
     ==> s2n_drv_escape P cfg fr fw io iol inpf outpf g s`;;

let S2N_RIO_PURE_UFAIL_STMT =
 `!pc P cfg fr fw io iol (inpf:num->byte list) (outpf:num->byte list)
    (g:tls_ghost) (ty:byte) (d:byte list) (p:bool) (k:num) (s:armstate).
     tls_g_fl g = [] /\ k <= LENGTH (tls_g_inp g) /\
     s2n_drv_ufail pc P cfg fr fw io iol inpf outpf
       (s2n_rio_g1 g ty d p k) s
     ==> s2n_drv_ufail pc P cfg fr fw io iol inpf outpf g s`;;

let S2N_RIO_PURE_CONT_STMT =
 `!P cfg (g:tls_ghost) (ty:byte) (d:byte list) (p:bool) (k:num)
    (g':tls_ghost).
     tls_g_fl g = [] /\ k <= LENGTH (tls_g_inp g) /\
     tls_cont P cfg (s2n_rio_g1 g ty d p k) g'
     ==> tls_cont P cfg g g'`;;

let S2N_RIO_PURE_RD_SHAPE_STMT =
 `!(g:tls_ghost) (d:byte list) (p:bool) (k:num) (g':tls_ghost).
     tls_g_fl g = [] /\ 0 < k /\ k <= LENGTH (tls_g_inp g) /\
     tls_mp_shape (s2n_rio_g1 g (word 22) d p k) (APPEND (tls_g_hb g) d) g'
     ==> tls_rd_shape g g'`;;

let S2N_RIO_PURE_READS_STMT =
 `!P cfg (g:tls_ghost) (ty:byte) (d:byte list) (p:bool) (k:num).
     tls_srv_reads P cfg g
     ==> tls_srv_reads P cfg (s2n_rio_g1 g ty d p k)`;;

let S2N_RIO_PURE_WIRE_STMT =
 `!P (g:tls_ghost) (ty:byte) (d:byte list) (p:bool) (k:num).
     tls_g_fl g = [] /\ tls_g_S g = tls_g_wire P g
     ==> tls_g_S (s2n_rio_g1 g ty d p k) =
         tls_g_wire P (s2n_rio_g1 g ty d p k)`;;

let S2N_RIO_PURE_VIEW_MID_STMT =
 `!P cfg (g:tls_ghost) (d:byte list) (p:bool) (k:num) (g1:tls_ghost).
     g1 = s2n_rio_g1 g (word 22) d p k /\
     tls_inv_abs P cfg g /\ tls_srv_reads P cfg g /\
     k <= LENGTH (tls_g_inp g) /\
     tls_hs_incomplete (tls_g_hb g) /\
     s2n_rio_wire P g1
     ==> ?st. tls_view_mid P cfg (tls_g_ss g1) (tls_g_tr g1) (tls_g_ri g1)
                (tls_g_ro g1) (tls_g_R g1) (tls_g_rest g1) (tls_g_S g1)
                (APPEND (tls_g_hb g) d) st F`;;

let () = List.iter (fun (n,t) ->
  if frees t <> [] then
    failwith (n ^ " has frees: " ^
              String.concat " " (map (fun v -> fst(dest_var v)) (frees t)));
  let tvs = map dest_vartype (type_vars_in_term t) in
  if tvs <> [] then failwith (n ^ " has type variables"))
 ["STEP",S2N_RIO_PURE_STEP_STMT; "ESCAPE",S2N_RIO_PURE_ESCAPE_STMT;
  "UFAIL",S2N_RIO_PURE_UFAIL_STMT; "CONT",S2N_RIO_PURE_CONT_STMT;
  "RD_SHAPE",S2N_RIO_PURE_RD_SHAPE_STMT; "READS",S2N_RIO_PURE_READS_STMT;
  "WIRE",S2N_RIO_PURE_WIRE_STMT; "VIEW_MID",S2N_RIO_PURE_VIEW_MID_STMT];;

let S2N_RIO_PURE_STEP = assume_spec S2N_RIO_PURE_STEP_STMT;;
let S2N_RIO_PURE_ESCAPE = assume_spec S2N_RIO_PURE_ESCAPE_STMT;;
let S2N_RIO_PURE_UFAIL = assume_spec S2N_RIO_PURE_UFAIL_STMT;;
let S2N_RIO_PURE_CONT = assume_spec S2N_RIO_PURE_CONT_STMT;;
let S2N_RIO_PURE_RD_SHAPE = assume_spec S2N_RIO_PURE_RD_SHAPE_STMT;;
let S2N_RIO_PURE_READS = assume_spec S2N_RIO_PURE_READS_STMT;;
let S2N_RIO_PURE_WIRE = assume_spec S2N_RIO_PURE_WIRE_STMT;;
let S2N_RIO_PURE_VIEW_MID = assume_spec S2N_RIO_PURE_VIEW_MID_STMT;;
