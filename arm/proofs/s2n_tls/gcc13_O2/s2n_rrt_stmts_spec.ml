(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES (S2N_RIO_RD_TLS): the three   *)
(* statements of the lift of the heap-aware statement of the callee (T2:     *)
(* s2n_read_full_record_heap_spec.ml) to the call, assumed here and proved   *)
(* in s2n_rrt_ant_proof.ml, s2n_rrt_frame_proof.ml and s2n_rrt_postq_proof.  *)
(* ml; the proof of the piece (s2n_rio_rd_tls_proof.ml) is the lift          *)
(* (S2N_RRT_LIFTX of s2n_rrt_lemmas.ml) of T2 at the instance of its         *)
(* variables below, with the three statements as its premises.               *)
(*                                                                           *)
(* The variables of T2 are the variables of the statement of the driver,     *)
(* the ghosts that are functions of the state s at the entry of the callee   *)
(* (reads of the connection and of the regions of the call, defined by the   *)
(* table of s2n_rrt_inst.ml: the equations "defs" below) and seven           *)
(* witnesses that the invariant gives only existentially (the digest         *)
(* contexts and key of the keyed MAC state of the null cipher, the           *)
(* algorithm and key of the AEAD context). The variables of T2 that the      *)
(* driver also has (the stack pointer, the return address, the               *)
(* configuration, the allocator regions, live blocks and representation)     *)
(* are renamed, as in the table; the model of the allocator of T2 is the one *)
(* of the driver with the connection, the configuration and the crypto       *)
(* parameters of the read carved out (s2n_hsee_carve.ml).                    *)
(*                                                                           *)
(*  - S2N_RRT_ANT: the hypotheses and the precondition of T2 at the state of *)
(*    the call, and the facts SIDE of the state, from the head invariant and *)
(*    the hypotheses of the driver (with the witnesses);                     *)
(*  - S2N_RRT_FRAME: the frame of T2 is inside the frame of the driver;      *)
(*  - S2N_RRT_POSTQ: the postcondition of T2 at the state after the call,    *)
(*    with the frame, gives the postcondition of the piece.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_heap_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_entry_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_inst.ml";;

(* ------------------------------------------------------------------------- *)
(* T2 with its variables renamed, and the table of the ghosts.               *)
(* ------------------------------------------------------------------------- *)

let rrt_t2stmt0 =
  S2N_READ_FULL_RECORD_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* the decoder of T2 is the sum of the decoders of the digest group and of   *)
(* the AEAD group of the environment                                         *)

let rrt_tyinst = [`:K+L`,`:K`];;
let (rrt_t2vars00,rrt_t2body00) = strip_forall rrt_t2stmt0;;
let rrt_t2vars0 = map (inst rrt_tyinst) rrt_t2vars00;;
let rrt_t2body0 = inst rrt_tyinst rrt_t2body00;;
let rrt_t2vars = map rrt_rename_var rrt_t2vars0;;
let rrt_t2body = vsubst (List.combine rrt_t2vars rrt_t2vars0) rrt_t2body0;;
let (rrt_t2hyp,rrt_t2ens) = dest_imp rrt_t2body;;
let (rrt_t2ensc,rrt_t2ensargs) = strip_comb rrt_t2ens;;
let rrt_t2step = el 0 rrt_t2ensargs;;
let rrt_t2pre = el 1 rrt_t2ensargs;;
let rrt_t2post = el 2 rrt_t2ensargs;;
let rrt_t2frame = el 3 rrt_t2ensargs;;
let rrt_tbl_terms = rrt_table_terms rrt_t2vars s2n_rio_vars;;
let rrt_t2v n = find (fun v -> fst(dest_var v) = n) rrt_t2vars;;

let () = List.iter (fun (n,t) ->
  if type_of (rrt_t2v n) <> type_of t then
    failwith ("s2n_rrt_stmts_spec: type of the ghost " ^ n)) rrt_tbl_terms;;

(* the variables of T2 without a definition are variables of the driver or   *)
(* witnesses                                                                 *)

let rrt_ws_names = ["ictx"; "ikctx"; "octx"; "okctx"; "mkey"; "a"; "k"];;
let rrt_ws = map rrt_t2v rrt_ws_names;;
let () = List.iter (fun v ->
  let n = fst(dest_var v) in
  if not(List.mem_assoc n rrt_tbl_terms) && not(mem v s2n_rio_vars) &&
     not(mem v rrt_ws)
  then failwith ("s2n_rrt_stmts_spec: undefined variable " ^ n)) rrt_t2vars;;

(* ------------------------------------------------------------------------- *)
(* The state at the entry of the callee (the state of the entry lemma of the *)
(* two parts of the call, with the conditions of the part) and the           *)
(* definitions of the ghosts.                                                *)
(* ------------------------------------------------------------------------- *)

let rrt_extra_tm =
 `~(s2n_rio_cond_ssl2 g) /\ ~(s2n_rio_cond_x11 g) /\
  ~(tls_x14 P cfg (tls_g_R g) (tls_g_S g))`;;
let rrt_mid_tm = mk_conj(s2n_rrs_mid_t,rrt_extra_tm);;
let rrt_defs_conj =
  list_mk_conj (map (fun (n,t) -> mk_eq(rrt_t2v n,t)) rrt_tbl_terms);;
let rrt_pre_s =
  vsubst [`s:armstate`,fst(dest_abs rrt_t2pre)] (snd(dest_abs rrt_t2pre));;

(* the conjuncts of the hypotheses and of the precondition of T2 (the        *)
(* precondition at the state s)                                              *)

let rrt_hyp_cs = conjuncts rrt_t2hyp;;
let rrt_pre_cs = conjuncts rrt_pre_s;;

(* the ghosts as terms in the reads of s, fully expanded (the definitions    *)
(* refer to each other)                                                      *)

let rrt_defined = map fst rrt_tbl_terms;;

let rrt_expand (t:term) : term =
  let rec go n t =
    if n = 0 then failwith "rrt_expand: no fixpoint" else
    let sub = mapfilter (fun v ->
      let nm = fst(dest_var v) in
      if List.mem nm rrt_defined && v = rrt_t2v nm
      then (List.assoc nm rrt_tbl_terms,v) else failwith "no") (frees t) in
    if sub = [] then t else go (n-1) (vsubst sub t) in
  go 40 t;;

let rrt_exp_tbl = map (fun (n,t) -> (n,rrt_expand t)) rrt_tbl_terms;;

(* ------------------------------------------------------------------------- *)
(* The three statements.                                                     *)
(* ------------------------------------------------------------------------- *)

let rrt_s = `s:armstate` and rrt_s' = `s':armstate`;;
let (rrt_rd_vars,rrt_rd_body) = strip_forall S2N_RIO_RD_TLS_STMT;;
let (rrt_rd_hyp,rrt_rd_ens) = dest_imp rrt_rd_body;;
let (rrt_rd_c,rrt_rd_args) = strip_comb rrt_rd_ens;;
let rrt_rd_pre = el 1 rrt_rd_args and rrt_rd_post = el 2 rrt_rd_args
and rrt_rd_frame = el 3 rrt_rd_args;;
let rrt_post_s' =
  vsubst [rrt_s',fst(dest_abs rrt_rd_post)] (snd(dest_abs rrt_rd_post));;
let rrt_t2post_s' =
  vsubst [rrt_s',fst(dest_abs rrt_t2post)] (snd(dest_abs rrt_t2post));;
let rrt_t2frame_ss = mk_comb(mk_comb(rrt_t2frame,rrt_s),rrt_s');;
let rrt_rdframe_ss = mk_comb(mk_comb(rrt_rd_frame,rrt_s),rrt_s');;

(* ------------------------------------------------------------------------- *)
(* The facts that the hypotheses and the precondition of T2 ask of the state *)
(* of the call and that the head invariant, as it is, does not give          *)
(* (S2N_RRT_HEAD_EXTRA below: assumed, and reported to the owner of the     *)
(* invariant; the proof of S2N_RRT_ANT takes them from it, with the          *)
(* witnesses). In the variables of T2 and its defined ghosts:                *)
(*  - the kTLS receive flag, bit 18 of the first word of the connection, is  *)
(*    clear;                                                                 *)
(*  - when the header is not complete (hwc < 5), the read cursor of          *)
(*    buffer_in is the number of header bytes (brc = hwc: the bytes of the   *)
(*    header that were read are at the start of the block);                  *)
(*  - when the header buffer is full (hwc = 5), buffer_in has a block        *)
(*    (bdata is not NULL) and no unread bytes of its own (bwc = brc);        *)
(*  - the cipher suite, the record algorithm and the cipher in use are       *)
(*    static objects of the image (inside the data segment);                 *)
(*  - the type word of the null cipher of the image is 0 (a stream cipher), *)
(*    and with the null cipher the protocol version of the record is not 30 *)
(*    (SSLv3);                                                               *)
(*  - with the null cipher, the record MAC is a keyed HMAC state (the        *)
(*    digest contexts ictx, ikctx, octx, okctx and the key mkey: witnesses); *)
(*  - with another cipher, the cipher object is an AEAD cipher object (type *)
(*    word 2, the sizes 12, 0 and 16), whose decrypt function is the one of *)
(*    AES-GCM or of ChaCha20-Poly1305 of the image, the context flags have   *)
(*    bit 2 set and bit 0 clear, and the AEAD object of the context is one  *)
(*    of AWS-LC's table (aeadv am actx = SOME(a,k), a not 0: witnesses a,k). *)
(* ------------------------------------------------------------------------- *)

let rrt_mentions (n:string) (t:term) : bool =
  can (find_term (fun u -> is_const u && fst(dest_const u) = n)) t;;

let rrt_he_ktls = `~bit 18 (cfl:int32)`;;
let rrt_he_hwcbrc = `val (hwc:int32) < 5 ==> val (brc:int32) = val hwc`;;
let rrt_he_hdr =
  `val (hwc:int32) = 5 ==> ~((bdata:int64) = word 0) /\
                           val (bwc:int32) = val (brc:int32)`;;
let rrt_he_cs =
  `contained ((cs:int64),104) (word (pc + 1016080):int64,205832)`;;
let rrt_he_ra =
  `contained ((ra:int64),24) (word (pc + 1016080):int64,205832)`;;
let rrt_he_c =
  `contained ((c:int64),104) (word (pc + 1016080):int64,205832)`;;
let rrt_he_nullty =
  `read (memory :> bytes32 (word (pc + 1017784))) s = word 0`;;
let rrt_he_apv =
  `(c:int64) = word (pc + 1017784) ==> ~(val (apv:byte) = 30)`;;
let rrt_he_keyed =
  find (fun c -> is_imp c && rrt_mentions "s2n_hmac_keyed_gcc13_O2" c)
       rrt_pre_cs;;
let rrt_he_aead_obj =
  find (fun c -> is_imp c && rrt_mentions "bytes8" c &&
                 not(rrt_mentions "s2n_hmac_keyed_gcc13_O2" c) &&
                 can (find_term (fun u -> u = `decf:int64`)) c)
       rrt_pre_cs;;
let rrt_he_aead_ctx =
  `~((c:int64) = word (pc + 1017784)) ==>
     ((decf:int64) = word (pc + s2n_aead_cipher_aes_gcm_decrypt) \/
      decf = word (pc + s2n_aead_chacha20_poly1305_decrypt)) /\
     bit 2 (flg:int32) /\ ~bit 0 flg /\
     (aeadv:num->int64->(num#byte list)option) (am:num) (actx:int64) =
       SOME (a:num,k:byte list) /\ ~(a = 0)`;;

(* the block that the first receive allocates for buffer_in (T2: a          *)
(* hypothesis of the allocator, until the allocator model has the clause     *)
(* that a live block does not end at 2^64) does not end at 2^64              *)

let rrt_he_pb = `val (pb:int64) + 16384 < 2 EXP 64`;;

let rrt_he_facts : term list =
  [rrt_he_ktls; rrt_he_hwcbrc; rrt_he_hdr; rrt_he_cs; rrt_he_ra; rrt_he_c;
   rrt_he_nullty; rrt_he_apv; rrt_he_keyed; rrt_he_aead_obj;
   rrt_he_aead_ctx; rrt_he_pb];;

(* some of them are conjuncts of T2 *)

let () = List.iter (fun t ->
  if not (mem t (rrt_hyp_cs @ rrt_pre_cs))
  then failwith "s2n_rrt_stmts_spec: a fact of HEAD_EXTRA is not a conjunct")
  [rrt_he_ktls; rrt_he_hwcbrc; rrt_he_nullty; rrt_he_keyed;
   rrt_he_aead_obj; rrt_he_pb];;

let rrt_he_body = list_mk_conj rrt_he_facts;;

let S2N_RRT_HEAD_EXTRA_STMT =
  let body =
    mk_imp(list_mk_conj [s2n_rio_hyps; rrt_mid_tm; rrt_defs_conj],
           list_mk_exists(rrt_ws,rrt_he_body)) in
  list_mk_forall(frees body,body);;

(* ------------------------------------------------------------------------- *)
(* The facts SIDE of the state at the entry that the proofs of the frame and *)
(* of the postcondition need: the carved blocks are valid (not empty, not    *)
(* wrapping around), the connection and the crypto parameters are inside     *)
(* regions of the allocator, the sequence number and the MAC state of the    *)
(* record parse are inside the crypto parameters, and the connection, the    *)
(* configuration and the crypto parameters are live blocks. They are part of *)
(* what S2N_RRT_ANT proves (with the hypotheses of the callee) and an        *)
(* assumption of the other two statements. The last two are about the bytes  *)
(* pending in the connection: their number is the bytes in the header and in *)
(* the input buffer (ucnt, with the bytes of the stuffer in), and they are   *)
(* the header bytes followed by the unread bytes of the input buffer.        *)
(* ------------------------------------------------------------------------- *)

let rrt_penv =
  filter (fun (n,_) -> n <> "H")
   (map dest_var rrt_t2vars @
    (filter (fun (n,_) -> not(List.mem_assoc n (map dest_var rrt_t2vars)))
            (map dest_var s2n_rio_vars)) @
    ["s",`:armstate`; "imp",`:string->int64`]);;

let rrt_parse str = parse_term (rrt_annotate rrt_penv str);;

let rrt_side_base = rrt_parse
  "s2n_hsee_carves_ok [conn,s2n_connection_size; cfgp,s2n_config_size; \
                       p,s2n_crypto_parameters_size] /\\ \
   EX (contained (conn,s2n_connection_size)) regions /\\ \
   EX (contained (p,s2n_crypto_parameters_size)) regions /\\ \
   contained (seqp,8) (p,s2n_crypto_parameters_size) /\\ \
   contained (mac,432) (p,s2n_crypto_parameters_size) /\\ \
   MEM (conn,s2n_connection_size) (live h) /\\ \
   MEM (cfgp,s2n_config_size) (live h) /\\ \
   MEM (p,s2n_crypto_parameters_size) (live h) /\\ \
   LENGTH (tls_g_rest g) = val hwc + ucnt /\\ \
   APPEND hb ub = tls_g_rest g";;

(* and the last: with the null cipher the record MAC is a keyed HMAC state,  *)
(* of the witnesses ictx, ikctx, octx, okctx and mkey (a fact of the         *)
(* precondition of T2, which the outcomes in which the callee opens the      *)
(* record need to tell the digest contexts of the record MAC from those of   *)
(* the handshake hashes: S2N_RRT_OK_EXTRA)                                   *)

let rrt_side_tm = list_mk_conj (conjuncts rrt_side_base @ [rrt_he_keyed]);;

let S2N_RRT_ANT_STMT =
  let body =
    mk_imp(list_mk_conj [s2n_rio_hyps; rrt_mid_tm; rrt_defs_conj],
           list_mk_exists(rrt_ws,
             mk_conj(mk_conj(rrt_t2hyp,rrt_side_tm),rrt_pre_s))) in
  list_mk_forall(frees body,body);;

let S2N_RRT_FRAME_STMT =
  let body =
    mk_imp(list_mk_conj [s2n_rio_hyps; rrt_mid_tm; rrt_defs_conj; rrt_t2hyp;
                         rrt_side_tm; rrt_t2frame_ss],
           rrt_rdframe_ss) in
  list_mk_forall(frees body,body);;

let S2N_RRT_POSTQ_STMT =
  let body =
    mk_imp(list_mk_conj [s2n_rio_hyps; rrt_mid_tm; rrt_defs_conj; rrt_t2hyp;
                         rrt_side_tm; rrt_t2post_s'; rrt_t2frame_ss],
           rrt_post_s') in
  list_mk_forall(frees body,body);;

let () = List.iter (fun (n,t) ->
  if frees t <> [] then failwith ("s2n_rrt_stmts_spec: frees in " ^ n))
  ["ANT",S2N_RRT_ANT_STMT; "FRAME",S2N_RRT_FRAME_STMT;
   "POSTQ",S2N_RRT_POSTQ_STMT; "HEAD_EXTRA",S2N_RRT_HEAD_EXTRA_STMT];;

let S2N_RRT_HEAD_EXTRA = assume_spec S2N_RRT_HEAD_EXTRA_STMT;;
let S2N_RRT_ANT = assume_spec S2N_RRT_ANT_STMT;;
let S2N_RRT_FRAME = assume_spec S2N_RRT_FRAME_STMT;;
let S2N_RRT_POSTQ = assume_spec S2N_RRT_POSTQ_STMT;;
