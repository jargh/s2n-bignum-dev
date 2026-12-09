(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE READ ITERATION OF s2n_negotiate_impl: what its proof assumes, and the *)
(* statements of its parts (the proof is in                                  *)
(* s2n_negotiate_impl_read_proof.ml).                                        *)
(*                                                                           *)
(* The iteration (the body of the loop when the writer of the current entry  *)
(* of the tables is the peer, S2N_NEGOTIATE_IMPL_READ_GCC13_O2_STMT) clears  *)
(* errno and s2n_errno, calls s2n_flush (nothing is pending: the flush       *)
(* succeeds), asks s2n_connection_check_io_status whether the connection is  *)
(* open (a closed one is the error S2N_ERR_CLOSED: the label lemma R1360),   *)
(* sets *blocked to 1 and calls s2n_handshake_read_io, which reads and       *)
(* processes one record (the statement of that function is a hypothesis).    *)
(* A result that is not negative goes to the test of the loop (is the        *)
(* handshake complete: offsets 308 to 324, the label lemma R308); a negative *)
(* result goes to the error exit (offset 1448: the lemma R1448): an error of *)
(* the type blocked ends the call blocked on read, any other error is a      *)
(* failure, after the removal of the session from the cache (a no-op under   *)
(* the configuration), both through s2n_set_blocked_error_from_errno.        *)
(*                                                                           *)
(* The statement S2N_IMR_READ_STMT is that of the design with the premise    *)
(* that the bytes sent are all the bytes written (the conjunct that the      *)
(* invariant of the heads is to get: the flush at the top of the pass sends  *)
(* what is pending, so that the statement is false without it).              *)
(*                                                                           *)
(* ASSUMED (to be proved by their owners):                                   *)
(*  - the lift of s2n_flush for an empty out (S2N_IMR_FLUSH0: the statement  *)
(*    of the lift of the write pass with the premise that the bytes sent are *)
(*    all the bytes written, and the success outcome only);                  *)
(*  - the blindness lemmas, the table lemmas and the pure facts of the       *)
(*    spec file of the write pass and of s2n_entry_reads_spec.ml.            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_read_io_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_reads_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_check_io_status_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_error_get_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_blocked_error_from_errno_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_try_delete_session_cache_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_x67_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_config_size"; "s2n_config__use_session_cache";
   "s2n_connection__config"; "s2n_negotiate_impl";
   "s2n_connection__read_closed"; "s2n_connection__write_closed";
   "data_handshakes"; "data_state_machine"];;

(* ------------------------------------------------------------------------- *)
(* The statement with the premise.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_READ_STMT =
  s2n_imr_add_pre S2N_NEGOTIATE_IMPL_READ_GCC13_O2_STMT
    `tls_g_S g = tls_g_wire P g`;;

let () = s2n_imr_check_stmt "S2N_IMR_READ_STMT" S2N_IMR_READ_STMT;;

(* the postcondition of the statement, as a predicate of its variables and   *)
(* the state: what the label lemmas prove                                    *)

let (S2N_IMR_RPOST,s2n_imr_rparams) =
  s2n_imr_def_post "s2n_imr_rpost" S2N_NEGOTIATE_IMPL_READ_GCC13_O2_STMT;;

let s2n_imr_rpost_abs = s2n_imr_post_abs S2N_IMR_RPOST s2n_imr_rparams;;

let s2n_imr_read_label =
  s2n_imr_mk_label S2N_NEGOTIATE_IMPL_READ_GCC13_O2_STMT;;

(* what the error exit reads of the configuration of the connection to call *)
(* s2n_try_delete_session_cache: the pointer is not NULL, it is a live       *)
(* block of the allocator and the flag use_session_cache is clear. The       *)
(* failed disjunct of the postcondition of s2n_handshake_read_io has         *)
(* s2n_cfg_ok (the flag is clear) and the block of the configuration live    *)
(* (D1b-xii); that the pointer is not NULL follows from the block being live *)
(* and apart from the first page (S2N_IMR_NONNULL)                           *)
let s2n_imr_cfg = new_definition
 `s2n_imr_cfg (conn:int64) (live:H->(int64#num)list) (h:H)
              (s:armstate) <=>
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    ~(config = word 0) /\ MEM (config,s2n_config_size) (live h) /\
    ~bit 3 (read (memory :> bytes8
              (word_add config (word s2n_config__use_session_cache))) s)`;;

(* the call of s2n_handshake_read_io: the committed statement (assumed in    *)
(* s2n_handshake_read_io_spec.ml)                                            *)
let S2N_IMR_RIO_STMT =
  S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let S2N_IMR_RIO = S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* ------------------------------------------------------------------------- *)
(* The lift of s2n_flush at an empty out: the lift of the write pass with    *)
(* the premise that the bytes sent are all the bytes written and, as its     *)
(* only outcome, the success with the ghost state unchanged.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_FLUSH0_STMT =
  let st = s2n_imr_add_pre S2N_IMW_FLUSH_STMT `tls_g_S g = tls_g_wire P g` in
  let (vs,body) = strip_forall st in
  let (hyp,conc) = dest_imp body in
  let (ens,args) = strip_comb conc in
  match args with
    [arm_t;pre;post;frame] ->
      let (sv,pb) = dest_abs post in
      let cs = conjuncts pb in
      let fl = s2n_imr_fit vs `s2n_imw_flushed P g` in
      let g' = s2n_imr_fit vs `g:tls_ghost` in
      let post' = mk_abs(sv,list_mk_conj(butlast cs @
                    [s2n_imr_replace fl g' (lhand(last cs))])) in
      list_mk_forall(vs,mk_imp(hyp,list_mk_comb(ens,[arm_t;pre;post';frame])))
  | _ -> failwith "S2N_IMR_FLUSH0_STMT";;

let () = s2n_imr_check_stmt "S2N_IMR_FLUSH0_STMT" S2N_IMR_FLUSH0_STMT;;

let S2N_IMR_FLUSH0 = assume_spec S2N_IMR_FLUSH0_STMT;;

(* ------------------------------------------------------------------------- *)
(* The label statements. Each goes from a label of the code to the end of    *)
(* the iteration, with the postcondition of the statement of the iteration   *)
(* (s2n_imr_rpost); the registers are those of s2n_imw_regs (the loop        *)
(* registers, the saved registers on the stack, X26 and X27 as set by the    *)
(* start of the pass).                                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_imr_regs_tm =
 `s2n_imw_regs pc conn blocked tlsb eloc stackpointer returnaddress x29_0
    x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 s`;;

let s2n_imr_rpost_at (xvars:term list) = s2n_imr_rpost_abs;;

let s2n_imr_pre_at (off:int) (rest:term list) : term =
  let pcf = vsubst [mk_small_numeral off,`off:num`]
    `read PC s = word(pc + s2n_negotiate_impl + off)` in
  let rest' = map (s2n_imr_fit [`s:armstate`]) rest in
  mk_abs(`s:armstate`,list_mk_conj(s2n_imr_regs_tm :: pcf :: rest'));;

(* the registers at the offsets before the pass has set X26 and X27 (the    *)
(* location of errno and the thread-local errno): s2n_imw_regs without them  *)
let s2n_imr_regs0_def =
  let (vs,eq) = strip_forall (concl s2n_imw_regs) in
  let (lhs,rhs) = dest_eq eq in
  let keep c = not (can (find_term (fun t -> t = `X26` || t = `X27`)) c) in
  let (hd,args) = strip_comb lhs in
  new_definition
    (mk_eq(list_mk_comb(mk_var("s2n_imr_regs0",type_of hd),args),
           list_mk_conj(filter keep (conjuncts rhs))));;

let s2n_imr_regs0_tm =
 `s2n_imr_regs0 pc conn blocked tlsb eloc stackpointer returnaddress x29_0
    x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 s`;;

let s2n_imr_pre_at0 (off:int) (rest:term list) : term =
  let pcf = vsubst [mk_small_numeral off,`off:num`]
    `read PC s = word(pc + s2n_negotiate_impl + off)` in
  let rest' = map (s2n_imr_fit [`s:armstate`]) rest in
  mk_abs(`s:armstate`,list_mk_conj(s2n_imr_regs0_tm :: pcf :: rest'));;

(* the facts of the environment that the error reports read: the slot of     *)
(* __tls_get_addr in the GOT and the flag of the stack traces (state facts   *)
(* about memory that the callees of the iteration keep, unlike the           *)
(* predicate s2n_srv_env of the whole environment, which the postcondition   *)
(* of s2n_handshake_read_io does not give back)                              *)
let s2n_imr_got =
  [`read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
    imp "__tls_get_addr"`;
   `read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
    word 0`];;

(* the closed connection: the report of the error S2N_ERR_CLOSED and the     *)
(* return -1 (offset 1360)                                                   *)
let S2N_IMR_R1360_STMT = s2n_imr_read_label [] []
  (s2n_imr_pre_at 1360
    (s2n_imr_got @
    [`read (memory :> bytes(ea,el)) s = ev`;
     `(heap_repr h s:bool)`; `MEM (conn,s2n_connection_size) (live h)`;
     `tls_inv_abs P cfg g`;
     `inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g`;
     `outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g`]))
  s2n_imr_rpost_abs;;

(* the test of the loop after a record has been read and processed (offsets  *)
(* 308 to 324): the head after it, or the tail                               *)
let S2N_IMR_R308_STMT = s2n_imr_read_label
  [`h1:H`; `g1:tls_ghost`; `m0:num`]
  [`tls_cont P cfg g g1`; `tls_rd_shape g g1`; `m0 < 30`;
   `32 * LENGTH(tls_g_inp g) + (32 - m0) = n`]
  (s2n_imr_pre_at 308
    [`read (memory :> bytes(ea,el)) s = ev`;
     `(heap_repr h1 s:bool)`; `MEM (conn,s2n_connection_size) (live h1)`;
     `s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
        cfg conn recvf sendf rctx sctx io iol inpf outpf live h1 g1 s`])
  s2n_imr_rpost_abs;;

(* the error exit after a failed read (offsets 1448 to 692): the type of     *)
(* the code, the cache of sessions, s2n_set_blocked_error_from_errno and the *)
(* return -1. The state is that of the postcondition of s2n_handshake_read_io*)
(* for a result -1 (blocked on read: s2n_errno S2N_ERR_IO_BLOCKED, errno 11, *)
(* the step to g1 with the outcome blocked on read and the invariant of the  *)
(* end of a blocked call; failed: an error that is not of the type blocked,  *)
(* the step to g1 with the outcome failed), with *blocked = 1                *)
let S2N_IMR_R1448_STMT = s2n_imr_read_label
  [`h1:H`; `g1:tls_ghost`] []
  (s2n_imr_pre_at 1448
    (s2n_imr_got @
    [`read (memory :> bytes(ea,el)) s = ev`;
     `read X0 s = word 0xffffffff`;
     `read (memory :> bytes32 blocked) s = word 1`;
     `(heap_repr h1 s:bool)`; `MEM (conn,s2n_connection_size) (live h1)`;
     `inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g1`;
     `outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g1`;
     `(read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
       word S2N_ERR_IO_BLOCKED /\
       read (memory :> bytes32 eloc) s = word 11 /\
       tls_step P cfg fair_r fair_w g g1 OcBlockedRead /\
       tls_head_ok P cfg g1 /\
       (tls_g_fl g1 = [] ==> tls_g_S g1 = tls_g_wire P g1) /\
       s2n_imw_bpost pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
         cfg conn recvf sendf rctx sctx live h1 g1 s \/
       ~s2n_drv_blocked_type
          (read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s) /\
       tls_step P cfg fair_r fair_w g g1 OcFailed /\
       s2n_imr_cfg conn live h1 s)`]))
  s2n_imr_rpost_abs;;

(* the result of the read (offset 304): the test of its sign                 *)
let S2N_IMR_R304_STMT = s2n_imr_read_label
  [`g1:tls_ghost`; `m0:num`]
  [`m0 < 30`; `32 * LENGTH(tls_g_inp g) + (32 - m0) = n`;
   `tls_srv_reads P cfg g`]
  (s2n_imr_pre_at 304
    (s2n_imr_got @
    [`read (memory :> bytes(ea,el)) s = ev`;
     `read (memory :> bytes32 blocked) s = word 1`;
     `s2n_drv_rd_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
        cfg fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf
        outpf heap_repr live g g1 s`]))
  s2n_imr_rpost_abs;;

(* the call of s2n_handshake_read_io (offsets 288 to 300): *blocked is set  *)
(* to 1 and the function reads and processes one record; the server waits   *)
(* for the client (tls_srv_reads) and everything written has been sent       *)
let S2N_IMR_R288_STMT = s2n_imr_read_label
  [`m0:num`]
  [`tls_g_S g = tls_g_wire P g`; `tls_srv_reads P cfg g`; `m0 < 30`;
   `32 * LENGTH(tls_g_inp g) + (32 - m0) = n`]
  (s2n_imr_pre_at 288
    [`read (memory :> bytes(ea,el)) s = ev`;
     `(heap_repr h s:bool)`;
     `s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
        cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s`])
  s2n_imr_rpost_abs;;

(* the state after the status of the connection was checked (open) and the   *)
(* flag of a paused handshake found clear (offset 204): the entry of the     *)
(* tables at the position, the writer of the entry (the peer: the statement  *)
(* has the writer 'C' for the state machine of TLS 1.3 and the TLS 1.2 first *)
(* message for the other), then the read                                     *)
let S2N_IMR_R204_STMT = s2n_imr_read_label
  [`ht:int32`; `mn:int32`; `sm:int32`]
  [`tls_g_S g = tls_g_wire P g`;
   `val(sm:int32) = 2
    ==> tls13_sm_writer_gcc13_O2
          (EL (val(mn:int32)) (tls13_handshake_row_gcc13_O2 (val(ht:int32))))
        = 67`;
   `32 * LENGTH(tls_g_inp g) + (32 - val(mn:int32)) = n`;
   `val(mn:int32) < 30`]
  (s2n_imr_pre_at 204
    [`read X20 s = word(pc + data_handshakes)`;
     `read (memory :> bytes(ea,el)) s = ev`;
     `(heap_repr h s:bool)`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__handshake_type))) s = ht`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__message_number))) s = mn`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__state_machine))) s = sm`;
     `s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
        cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s`])
  s2n_imr_rpost_abs;;

(* the state after the test of the end of the table (offset 128): errno and *)
(* s2n_errno are cleared and s2n_flush is called (nothing is pending: it     *)
(* returns 0 and leaves the state alone); then the lemma at offset 176       *)
let S2N_IMR_R128_STMT = s2n_imr_read_label
  [`ht:int32`; `mn:int32`; `sm:int32`]
  [`tls_g_S g = tls_g_wire P g`;
   `val(sm:int32) = 2
    ==> tls13_sm_writer_gcc13_O2
          (EL (val(mn:int32)) (tls13_handshake_row_gcc13_O2 (val(ht:int32))))
        = 67`;
   `tls_srv_reads P cfg g`;
   `32 * LENGTH(tls_g_inp g) + (32 - val(mn:int32)) = n`;
   `val(mn:int32) < 30`]
  (s2n_imr_pre_at0 128
    [`read X20 s = word(pc + data_handshakes)`;
     `read (memory :> bytes(ea,el)) s = ev`;
     `(heap_repr h s:bool)`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__handshake_type))) s = ht`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__message_number))) s = mn`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__state_machine))) s = sm`;
     `s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
        cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s`])
  s2n_imr_rpost_abs;;

(* the state after s2n_flush returned 0 (offset 176): the check of the       *)
(* status, then the lemma at offset 204                                      *)
let S2N_IMR_R176_STMT = s2n_imr_read_label
  [`ht:int32`; `mn:int32`; `sm:int32`]
  [`tls_g_S g = tls_g_wire P g`;
   `val(sm:int32) = 2
    ==> tls13_sm_writer_gcc13_O2
          (EL (val(mn:int32)) (tls13_handshake_row_gcc13_O2 (val(ht:int32))))
        = 67`;
   `32 * LENGTH(tls_g_inp g) + (32 - val(mn:int32)) = n`;
   `val(mn:int32) < 30`]
  (s2n_imr_pre_at 176
    [`read X0 s = word 0`;
     `read X20 s = word(pc + data_handshakes)`;
     `read (memory :> bytes(ea,el)) s = ev`;
     `(heap_repr h s:bool)`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__handshake_type))) s = ht`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__message_number))) s = mn`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__state_machine))) s = sm`;
     `s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
        cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s`])
  s2n_imr_rpost_abs;;

let () = List.iter (fun (n,t) -> s2n_imr_check_stmt n t)
  ["S2N_IMR_R1360_STMT",S2N_IMR_R1360_STMT;
   "S2N_IMR_R308_STMT",S2N_IMR_R308_STMT;
   "S2N_IMR_R1448_STMT",S2N_IMR_R1448_STMT;
   "S2N_IMR_R304_STMT",S2N_IMR_R304_STMT;
   "S2N_IMR_R288_STMT",S2N_IMR_R288_STMT;
   "S2N_IMR_R204_STMT",S2N_IMR_R204_STMT;
   "S2N_IMR_R176_STMT",S2N_IMR_R176_STMT;
   "S2N_IMR_R128_STMT",S2N_IMR_R128_STMT];;

let S2N_IMR_R1360 = assume_spec S2N_IMR_R1360_STMT;;
let S2N_IMR_R308 = assume_spec S2N_IMR_R308_STMT;;
let S2N_IMR_R1448 = assume_spec S2N_IMR_R1448_STMT;;
let S2N_IMR_R304 = assume_spec S2N_IMR_R304_STMT;;
let S2N_IMR_R288 = assume_spec S2N_IMR_R288_STMT;;
let S2N_IMR_R204 = assume_spec S2N_IMR_R204_STMT;;
let S2N_IMR_R176 = assume_spec S2N_IMR_R176_STMT;;
let S2N_IMR_R128 = assume_spec S2N_IMR_R128_STMT;;
