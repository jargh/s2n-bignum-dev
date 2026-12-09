(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ DRIVER: *)
(* the statements of the lift of the callee (the statement of the prefix of  *)
(* s2n_read_full_record, s2n_read_full_record_prefix_spec.ml) to the         *)
(* statement S2N_RRS_CALL of s2n_rrs_call_spec.ml, as the lift of the        *)
(* callee of the other piece of the call (s2n_rrt_stmts_spec.ml): the        *)
(* variables of the callee are the variables of the driver, the ghosts that  *)
(* are functions of the state s at the entry of the callee (the table of     *)
(* s2n_rrt_inst.ml: the equations "defs" below) and seven witnesses that the *)
(* invariant gives only existentially. The model of the allocator of the     *)
(* callee is that of the driver with the connection, the configuration and   *)
(* the crypto parameters of the read carved out (s2n_hsee_carve.ml).         *)
(*                                                                           *)
(* Three statements, with the facts SIDE of the state at the entry that the  *)
(* proofs of the other two need (the carved blocks are valid and the         *)
(* regions of the record parse are inside the block of the crypto            *)
(* parameters):                                                              *)
(*  - S2N_RRS_ANT: the hypotheses, the precondition and SIDE of the callee   *)
(*    at the state of the call, from the head invariant and the hypotheses   *)
(*    of the driver (with the witnesses);                                    *)
(*  - S2N_RRS_FRAME: the frame of the callee is inside the frame of the      *)
(*    driver;                                                                *)
(*  - S2N_RRS_POSTQ: the postcondition of the callee at the state after the  *)
(*    call, with its frame, gives the postcondition of the statement of the  *)
(*    call.                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_prefix_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_inst.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_carve.ml";;

(* ------------------------------------------------------------------------- *)
(* The callee with its variables renamed, and the table of the ghosts.       *)
(* ------------------------------------------------------------------------- *)

(* the saved registers of the callee at its entry are ghosts of its          *)
(* statement with the names of the saved registers of the driver             *)

let rrs_extra_renames =
  ["x29_0","y29_0"; "x19_0","y19_0"; "x20_0","y20_0"; "x21_0","y21_0";
   "x22_0","y22_0"; "x23_0","y23_0"];;

let rrs_rename_var v =
  let (n,ty) = dest_var v in
  try mk_var(List.assoc n rrs_extra_renames,ty)
  with Not_found -> rrt_rename_var v;;

let rrs_t2stmt0 =
  S2N_READ_FULL_RECORD_PREFIX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let rrs_tyinst = [`:K+L`,`:K`];;
let (rrs_t2vars00,rrs_t2body00) = strip_forall rrs_t2stmt0;;
let rrs_t2vars0 = map (inst rrs_tyinst) rrs_t2vars00;;
let rrs_t2body0 = inst rrs_tyinst rrs_t2body00;;
let rrs_t2vars = map rrs_rename_var rrs_t2vars0;;
let rrs_t2body = vsubst (List.combine rrs_t2vars rrs_t2vars0) rrs_t2body0;;
let (rrs_t2hyp,rrs_t2ens) = dest_imp rrs_t2body;;
let (rrs_t2ensc,rrs_t2ensargs) = strip_comb rrs_t2ens;;
let rrs_t2step = el 0 rrs_t2ensargs;;
let rrs_t2pre = el 1 rrs_t2ensargs;;
let rrs_t2post = el 2 rrs_t2ensargs;;
let rrs_t2frame = el 3 rrs_t2ensargs;;

(* the parse environment: the variables of the callee, of the driver, s      *)

let rrs_env =
  filter (fun (n,_) -> n <> "H")
   (map dest_var rrs_t2vars @
    (filter (fun (n,_) -> not(List.mem_assoc n (map dest_var rrs_t2vars)))
            (map dest_var s2n_rio_vars)) @
    ["s",`:armstate`; "imp",`:string->int64`]);;

let rrs_parse str = parse_term (rrt_annotate rrs_env str);;

(* the definitions of the table, and those of the ghosts that this callee    *)
(* has differently: the pending bytes of the input buffer, the cursor of     *)
(* the stuffer `in` (both of its cursors are ic), the saved registers at the *)
(* entry of the callee                                                       *)

let rrs_over =
 ["ub","read (memory :> bytelist (word_add bdata (word (val brc)), \
        val bwc - val brc)) s";
  "ic",rrt_rd32 1736;
  "y29_0","word_sub stackpointer (word 112):int64";
  "y19_0","conn:int64"; "y20_0","x20_0:int64"; "y21_0","x21_0:int64";
  "y22_0","x22_0:int64"; "y23_0","x23_0:int64"];;

let rrs_tbl_terms =
  let others = filter (fun v -> not(List.mem_assoc (fst(dest_var v)) rrs_over))
                      rrs_t2vars in
  rrt_table_terms others s2n_rio_vars @
  map (fun (n,str) -> (n,rrs_parse str)) rrs_over;;

let rrs_t2v n = find (fun v -> fst(dest_var v) = n) rrs_t2vars;;

let () = List.iter (fun (n,t) ->
  if type_of (rrs_t2v n) <> type_of t then
    failwith ("s2n_rrs_call_stmts_spec: type of the ghost " ^ n))
  rrs_tbl_terms;;

(* the variables of the callee without a definition are variables of the     *)
(* driver or witnesses                                                       *)

let rrs_ws_names = ["ictx"; "ikctx"; "octx"; "okctx"; "mkey"; "a"; "k"];;
let rrs_ws = map rrs_t2v rrs_ws_names;;
let () = List.iter (fun v ->
  let n = fst(dest_var v) in
  if not(List.mem_assoc n rrs_tbl_terms) && not(mem v s2n_rio_vars) &&
     not(mem v rrs_ws)
  then failwith ("s2n_rrs_call_stmts_spec: undefined variable " ^ n))
  rrs_t2vars;;

(* ------------------------------------------------------------------------- *)
(* The state at the entry of the callee with the case of the call, the       *)
(* definitions of the ghosts, and the facts SIDE of the state.               *)
(* ------------------------------------------------------------------------- *)

let rrs_mid_tm = mk_conj(s2n_rrs_mid_t,s2n_rrs_case_t);;
let rrs_defs_conj =
  list_mk_conj (map (fun (n,t) -> mk_eq(rrs_t2v n,t)) rrs_tbl_terms);;
let rrs_pre_s =
  vsubst [`s:armstate`,fst(dest_abs rrs_t2pre)] (snd(dest_abs rrs_t2pre));;

(* the carved blocks are valid (not empty, not wrapping around), the         *)
(* connection and the crypto parameters are inside regions of the allocator, *)
(* the sequence number and the MAC state of the record parse are inside the  *)
(* crypto parameters, and the connection, the configuration and the crypto   *)
(* parameters are live blocks                                                *)

let rrs_side_tm = rrs_parse
  "s2n_hsee_carves_ok [conn,s2n_connection_size; cfgp,s2n_config_size; \
                       p,s2n_crypto_parameters_size] /\\ \
   EX (contained (conn,s2n_connection_size)) regions /\\ \
   EX (contained (p,s2n_crypto_parameters_size)) regions /\\ \
   contained (seqp,8) (p,s2n_crypto_parameters_size) /\\ \
   contained (mac,432) (p,s2n_crypto_parameters_size) /\\ \
   MEM (conn,s2n_connection_size) (live h) /\\ \
   MEM (cfgp,s2n_config_size) (live h) /\\ \
   MEM (p,s2n_crypto_parameters_size) (live h)";;

(* ------------------------------------------------------------------------- *)
(* The three statements.                                                     *)
(* ------------------------------------------------------------------------- *)

let rrs_s = `s:armstate` and rrs_s' = `s':armstate`;;
let (rrs_cl_vars,rrs_cl_body) = strip_forall S2N_RRS_CALL_STMT;;
let (rrs_cl_hyp,rrs_cl_ens) = dest_imp rrs_cl_body;;
let (rrs_cl_c,rrs_cl_args) = strip_comb rrs_cl_ens;;
let rrs_cl_pre = el 1 rrs_cl_args and rrs_cl_post = el 2 rrs_cl_args
and rrs_cl_frame = el 3 rrs_cl_args;;
let rrs_post_s' =
  vsubst [rrs_s',fst(dest_abs rrs_cl_post)] (snd(dest_abs rrs_cl_post));;
let rrs_t2post_s' =
  vsubst [rrs_s',fst(dest_abs rrs_t2post)] (snd(dest_abs rrs_t2post));;
let rrs_t2frame_ss = mk_comb(mk_comb(rrs_t2frame,rrs_s),rrs_s');;
let rrs_clframe_ss = mk_comb(mk_comb(rrs_cl_frame,rrs_s),rrs_s');;

let S2N_RRS_ANT_STMT =
  let body =
    mk_imp(list_mk_conj [s2n_rio_hyps; rrs_mid_tm; rrs_defs_conj],
           list_mk_exists(rrs_ws,
             mk_conj(mk_conj(rrs_t2hyp,rrs_side_tm),rrs_pre_s))) in
  list_mk_forall(frees body,body);;

let S2N_RRS_FRAME_STMT =
  let body =
    mk_imp(list_mk_conj [s2n_rio_hyps; rrs_mid_tm; rrs_defs_conj; rrs_t2hyp;
                         rrs_side_tm; rrs_t2frame_ss],
           rrs_clframe_ss) in
  list_mk_forall(frees body,body);;

let S2N_RRS_POSTQ_STMT =
  let body =
    mk_imp(list_mk_conj [s2n_rio_hyps; rrs_mid_tm; rrs_defs_conj; rrs_t2hyp;
                         rrs_side_tm; rrs_t2post_s'; rrs_t2frame_ss],
           rrs_post_s') in
  list_mk_forall(frees body,body);;

let () = List.iter (fun (n,t) ->
  if frees t <> [] then failwith ("s2n_rrs_call_stmts_spec: frees in " ^ n))
  ["ANT",S2N_RRS_ANT_STMT; "FRAME",S2N_RRS_FRAME_STMT;
   "POSTQ",S2N_RRS_POSTQ_STMT];;

let S2N_RRS_ANT = assume_spec S2N_RRS_ANT_STMT;;
let S2N_RRS_FRAME = assume_spec S2N_RRS_FRAME_STMT;;
let S2N_RRS_POSTQ = assume_spec S2N_RRS_POSTQ_STMT;;
