(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hmac_new(state) in the image, for the struct s2n_hmac_state at st: if *)
(* st is NULL the error S2N_ERR_NULL is reported and the result is -1.       *)
(* Otherwise s2n_hash_new (see s2n_hash_new_spec.ml) sets up each of its     *)
(* four hash states inner, inner_just_key, outer and outer_just_key in turn, *)
(* each with a new AWS-LC digest context from EVP_MD_CTX_new, and the result *)
(* is -1 as soon as one fails (a NULL context; the error S2N_ERR_NULL). If   *)
(* all succeed the result is 0, and the four hash states have the            *)
(* implementation s2n_evp_hash and four new contexts ictx, ikctx, octx and   *)
(* okctx (at which no relation held before) with the initial relation        *)
(* (s2n_hmac_ctxs_gcc13_O2 below); all the relations of the other contexts   *)
(* are kept and the other objects of AWS-LC are unchanged. The function uses *)
(* 32 bytes of stack for its frame, and s2n_hash_new sk + 32 below it.       *)
(*                                                                           *)
(* This file also has the representation of an HMAC state, which             *)
(* s2n_hmac_init sets up. The struct s2n_hmac_state (432 bytes; its layout,  *)
(* which offsets.ml does not have, is installed below) has the 32-bit HMAC   *)
(* algorithm at 0, the 16-bit hash_block_size at 4, the 32-bit               *)
(* currently_in_hash_block at 8, the 16-bit xor_pad_size at 12, the 8-bit    *)
(* digest_size at 14, the four hash states (s2n_hash_state, 56 bytes each)   *)
(* inner, inner_just_key, outer and outer_just_key at 16, 72, 128 and 184,   *)
(* and the buffers xor_pad (128 bytes) at 240 and digest_pad (64 bytes) at   *)
(* 368. For an HMAC algorithm alg from 0 to 6 (S2N_HMAC_NONE, MD5, SHA1,     *)
(* SHA224, SHA256, SHA384, SHA512; the SSLv3 algorithms 7 and 8 are not      *)
(* covered) the hash algorithm is alg itself, and                            *)
(*                                                                           *)
(*  - s2n_hmac_hash_gcc13_O2 H alg is the hash function of the algorithm:    *)
(*    H alg for alg from 1 to 6, with H the hash of crypto_contracts.ml, and *)
(*    for alg 0 (no hash) the function with the empty digest, since          *)
(*    s2n_hash_digest writes nothing for the algorithm 0;                    *)
(*  - s2n_hmac_block_gcc13_O2 alg is its block size B: 128 for SHA384 and    *)
(*    SHA512, 64 for the others;                                             *)
(*  - the padded key K of a key is tls_hmac_key (s2n_hmac_hash_gcc13_O2 H    *)
(*    alg) B key (common/tls13_hkdf.ml: the key, or its hash if it is longer *)
(*    than B bytes, followed by zero bytes up to B bytes), and the inner and *)
(*    outer pads are K XOR 0x36 and K XOR 0x5c (s2n_hmac_ipad_gcc13_O2 and   *)
(*    s2n_hmac_opad_gcc13_O2).                                               *)
(*                                                                           *)
(* The predicates, for the AWS-LC region with contents m and its relation    *)
(* mdr of digest contexts, in a state s:                                     *)
(*                                                                           *)
(*  - s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s: the four   *)
(*    hash states have the implementation s2n_evp_hash and the four          *)
(*    different contexts ictx, ikctx, octx and okctx (not NULL), each with   *)
(*    the initial relation (as after s2n_hmac_new);                          *)
(*  - s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg    *)
(*    key s: moreover the state has the algorithm alg (from 0 to 6), the     *)
(*    block size B as hash_block_size and xor_pad_size, s2n's length of the  *)
(*    digests of alg (s2n_hash_digest_sizes_gcc13_O2) as digest_size,        *)
(*    inner_just_key and outer_just_key are ready and consistent with the    *)
(*    inner and outer pads of key, outer has the algorithm alg and no bytes  *)
(*    (ready or not), and the padded key has B bytes (which s2n_hmac_init    *)
(*    shows from the length of the hash of a key longer than B bytes): the   *)
(*    state has the key key (as after s2n_hmac_digest, which leaves inner    *)
(*    and outer not ready);                                                  *)
(*  - s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg    *)
(*    key msg s: moreover inner is ready and consistent with the inner pad   *)
(*    followed by the message msg, and currently_in_hash_block is the length *)
(*    of msg modulo B: the state is the HMAC of key under alg with the       *)
(*    message msg so far (as after s2n_hmac_init, s2n_hmac_update and        *)
(*    s2n_hmac_reset), whose digest is tls_hmac (s2n_hmac_hash_gcc13_O2 H    *)
(*    alg) B key msg (s2n_hmac_digest_spec.ml).                              *)
(*                                                                           *)
(* s2n_hmac_frame mdr ko m ps m' says that every context not in the list ps  *)
(* keeps all its relations from m to m', and that the other objects of       *)
(* AWS-LC are unchanged (as evp_md_ctx_frame of crypto_contracts.ml, for     *)
(* several contexts).                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_size_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of struct s2n_hmac_state (from gen_offsets.py with the         *)
(* structure added; the fields of its hash states are those of               *)
(* s2n_hash_state, installed in s2n_evp_hash_new_spec.ml).                   *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_hmac_state_size",432;
  "s2n_hmac_state__alg",0;
  "s2n_hmac_state__alg_size",4;
  "s2n_hmac_state__hash_block_size",4;
  "s2n_hmac_state__hash_block_size_size",2;
  "s2n_hmac_state__currently_in_hash_block",8;
  "s2n_hmac_state__currently_in_hash_block_size",4;
  "s2n_hmac_state__xor_pad_size",12;
  "s2n_hmac_state__xor_pad_size_size",2;
  "s2n_hmac_state__digest_size",14;
  "s2n_hmac_state__digest_size_size",1;
  "s2n_hmac_state__inner",16;
  "s2n_hmac_state__inner_size",56;
  "s2n_hmac_state__inner_just_key",72;
  "s2n_hmac_state__inner_just_key_size",56;
  "s2n_hmac_state__outer",128;
  "s2n_hmac_state__outer_size",56;
  "s2n_hmac_state__outer_just_key",184;
  "s2n_hmac_state__outer_just_key_size",56;
  "s2n_hmac_state__xor_pad",240;
  "s2n_hmac_state__xor_pad_sizeof",128;
  "s2n_hmac_state__digest_pad",368;
  "s2n_hmac_state__digest_pad_size",64];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hmac_new"; "s2n_hash_new"; "data_s2n_evp_hash";
   "got_EVP_MD_CTX_new"; "S2N_ERR_NULL"; "s2n_hash_state__hash_impl";
   "s2n_hash_state__digest__high_level__evp__ctx"];;

(* ------------------------------------------------------------------------- *)
(* Frames of several digest contexts.                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_hmac_frame = new_definition
 `s2n_hmac_frame (mdr:num->int64->num->byte list->bool) (ko:num->K)
                 (m:num) (ps:int64 list) (m':num) <=>
    (!q a bs. ~(MEM q ps) /\ mdr m q a bs ==> mdr m' q a bs) /\
    ko m' = ko m`;;

let S2N_HMAC_FRAME_REFL = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m ps.
        s2n_hmac_frame mdr ko m ps m`,
  REWRITE_TAC[s2n_hmac_frame] THEN MESON_TAC[]);;

let S2N_HMAC_FRAME_TRANS = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m1 m2 m3 ps.
        s2n_hmac_frame mdr ko m1 ps m2 /\ s2n_hmac_frame mdr ko m2 ps m3
        ==> s2n_hmac_frame mdr ko m1 ps m3`,
  REWRITE_TAC[s2n_hmac_frame] THEN MESON_TAC[]);;

let S2N_HMAC_FRAME_MONO = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m ps qs m'.
        s2n_hmac_frame mdr ko m ps m' /\ (!q. MEM q ps ==> MEM q qs)
        ==> s2n_hmac_frame mdr ko m qs m'`,
  REWRITE_TAC[s2n_hmac_frame] THEN MESON_TAC[]);;

let S2N_HMAC_FRAME_EVP = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m p ps m'.
        evp_md_ctx_frame mdr ko m p m' /\ MEM p ps
        ==> s2n_hmac_frame mdr ko m ps m'`,
  REWRITE_TAC[s2n_hmac_frame; evp_md_ctx_frame] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The hash function and the block size of an HMAC algorithm from 0 to 6,    *)
(* and the inner and outer pads of a key.                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_hmac_hash_gcc13_O2 = new_definition
 `s2n_hmac_hash_gcc13_O2 (H:num->byte list->byte list) alg =
    if alg = 0 then (\m:byte list. []:byte list) else H alg`;;

let s2n_hmac_block_gcc13_O2 = new_definition
 `s2n_hmac_block_gcc13_O2 alg = if alg = 5 \/ alg = 6 then 128 else 64`;;

let s2n_hmac_ipad_gcc13_O2 = new_definition
 `s2n_hmac_ipad_gcc13_O2 (H:num->byte list->byte list) alg key =
    MAP (word_xor (word 0x36))
        (tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                      (s2n_hmac_block_gcc13_O2 alg) key)`;;

let s2n_hmac_opad_gcc13_O2 = new_definition
 `s2n_hmac_opad_gcc13_O2 (H:num->byte list->byte list) alg key =
    MAP (word_xor (word 0x5c))
        (tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                      (s2n_hmac_block_gcc13_O2 alg) key)`;;

(* ------------------------------------------------------------------------- *)
(* The representation of an HMAC state (the offsets are those of the fields  *)
(* above and of s2n_hash_state: the implementation at 0 and the context at   *)
(* 32 of a hash state).                                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_hmac_ctxs_gcc13_O2 = new_definition
 `s2n_hmac_ctxs_gcc13_O2 (pc:num) (mdr:num->int64->num->byte list->bool)
     (m:num) (st:int64) (ictx:int64) (ikctx:int64) (octx:int64)
     (okctx:int64) (s:armstate) <=>
    read (memory :> bytes64(word_add st (word 16))) s =
    word(pc + data_s2n_evp_hash) /\
    read (memory :> bytes64(word_add st (word 48))) s = ictx /\
    read (memory :> bytes64(word_add st (word 72))) s =
    word(pc + data_s2n_evp_hash) /\
    read (memory :> bytes64(word_add st (word 104))) s = ikctx /\
    read (memory :> bytes64(word_add st (word 128))) s =
    word(pc + data_s2n_evp_hash) /\
    read (memory :> bytes64(word_add st (word 160))) s = octx /\
    read (memory :> bytes64(word_add st (word 184))) s =
    word(pc + data_s2n_evp_hash) /\
    read (memory :> bytes64(word_add st (word 216))) s = okctx /\
    ~(ictx = word 0) /\ ~(ikctx = word 0) /\
    ~(octx = word 0) /\ ~(okctx = word 0) /\
    ~(ictx = ikctx) /\ ~(ictx = octx) /\ ~(ictx = okctx) /\
    ~(ikctx = octx) /\ ~(ikctx = okctx) /\ ~(octx = okctx) /\
    mdr m ictx 0 [] /\ mdr m ikctx 0 [] /\
    mdr m octx 0 [] /\ mdr m okctx 0 []`;;

let s2n_hmac_keyed_gcc13_O2 = new_definition
 `s2n_hmac_keyed_gcc13_O2 (pc:num) (mds:num->int64)
     (mdr:num->int64->num->byte list->bool) (H:num->byte list->byte list)
     (m:num) (st:int64) (ictx:int64) (ikctx:int64) (octx:int64)
     (okctx:int64) (alg:num) (key:byte list) (s:armstate) <=>
    s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s /\
    read (memory :> bytes32 st) s = word alg /\
    read (memory :> bytes16(word_add st (word 4))) s =
    word(s2n_hmac_block_gcc13_O2 alg) /\
    read (memory :> bytes16(word_add st (word 12))) s =
    word(s2n_hmac_block_gcc13_O2 alg) /\
    read (memory :> bytes8(word_add st (word 14))) s =
    word(EL alg s2n_hash_digest_sizes_gcc13_O2) /\
    s2n_hash_state_gcc13_O2 pc mds mdr m (word_add st (word 72)) ikctx alg T
      (s2n_hmac_ipad_gcc13_O2 H alg key) s /\
    (?r. s2n_hash_state_gcc13_O2 pc mds mdr m (word_add st (word 128)) octx
           alg r [] s) /\
    s2n_hash_state_gcc13_O2 pc mds mdr m (word_add st (word 184)) okctx alg T
      (s2n_hmac_opad_gcc13_O2 H alg key) s /\
    alg <= 6 /\
    LENGTH(tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                        (s2n_hmac_block_gcc13_O2 alg) key) =
    s2n_hmac_block_gcc13_O2 alg`;;

let s2n_hmac_state_gcc13_O2 = new_definition
 `s2n_hmac_state_gcc13_O2 (pc:num) (mds:num->int64)
     (mdr:num->int64->num->byte list->bool) (H:num->byte list->byte list)
     (m:num) (st:int64) (ictx:int64) (ikctx:int64) (octx:int64)
     (okctx:int64) (alg:num) (key:byte list) (msg:byte list)
     (s:armstate) <=>
    s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
      s /\
    s2n_hash_state_gcc13_O2 pc mds mdr m (word_add st (word 16)) ictx alg T
      (APPEND (s2n_hmac_ipad_gcc13_O2 H alg key) msg) s /\
    read (memory :> bytes32(word_add st (word 8))) s =
    word(LENGTH msg MOD s2n_hmac_block_gcc13_O2 alg)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st m pc returnaddress stackpointer tga nwf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 64)),sk + 64))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(st = word 0)
      ==> ALL (nonoverlapping (st,432))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 64)),sk + 64;
            tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hmac_new) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if st = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (read X0 s = word 0 /\
                   ?ictx ikctx octx okctx m'.
                     read (memory :> bytes(ka,kl)) s = m' /\
                     s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx okctx
                       s /\
                     (!a bs. ~mdr m ictx a bs) /\ (!a bs. ~mdr m ikctx a bs) /\
                     (!a bs. ~mdr m octx a bs) /\ (!a bs. ~mdr m okctx a bs) /\
                     s2n_hmac_frame mdr ko m [] m') \/
                  (read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_NULL)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 64)),
                                      sk + 64);
                      memory :> bytes(word_add st (word 16),208);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HMAC_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HMAC_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
