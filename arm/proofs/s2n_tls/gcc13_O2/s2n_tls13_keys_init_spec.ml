(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_keys_init(keys, alg) in the image sets up the struct            *)
(* s2n_tls13_keys at keys (zeroed by its callers) for the 32-bit HMAC        *)
(* algorithm alg (an s2n_hmac_algorithm, the PRF of a cipher suite). If keys *)
(* is NULL the error S2N_ERR_NULL is reported and the result is -1.          *)
(* Otherwise it stores alg as the HMAC algorithm (at 0) and, with            *)
(* s2n_hmac_hash_alg, its hash algorithm ha (at 4: EL alg                    *)
(* s2n_hmac_hash_algs_gcc13_O2), which fails with                            *)
(* S2N_ERR_HMAC_INVALID_ALGORITHM for an alg above 8 (result -1); then, with *)
(* s2n_hash_digest_size, the length of the digests of ha (the byte at 8),    *)
(* which is the length of the HMAC of alg (EL alg                            *)
(* s2n_hmac_digest_sizes_gcc13_O2); then, with s2n_blob_init, the blobs      *)
(* extract_secret (at 16) and derive_secret (at 40) over the buffers         *)
(* extract_secret_bytes (at 64) and derive_secret_bytes (at 112) with that   *)
(* length; and last, with s2n_hmac_new, new AWS-LC digest contexts for the   *)
(* four hash states of the HMAC state hmac (at 160), whose result (0 or -1)  *)
(* is the result. So on success the keys are s2n_tls13_keys_gcc13_O2 below,  *)
(* with the HMAC state as after s2n_hmac_new (s2n_hmac_ctxs_gcc13_O2 of      *)
(* s2n_hmac_new_spec.ml).                                                    *)
(*                                                                           *)
(* For non-NULL keys the statement also says, for every outcome, what the    *)
(* callers need to free the keys afterwards with s2n_tls13_keys_free         *)
(* (s2n_tls13_keys_free_spec.ml), which they do on every path: each of the   *)
(* four hash states has the implementation NULL or s2n_evp_hash and a        *)
(* context NULL or a context of AWS-LC (s2n_tls13_keys_hstate_gcc13_O2), the *)
(* contexts are new (no relation held at them before:                        *)
(* s2n_tls13_keys_new_gcc13_O2) and those that are not NULL are different    *)
(* (s2n_tls13_keys_distinct_gcc13_O2), and every relation                    *)
(* of the other contexts is kept. The statement of s2n_hmac_new_spec.ml does *)
(* not say what the hash states hold when s2n_hmac_new fails, so this file   *)
(* also has a statement of s2n_hmac_new that does,                           *)
(* S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2 (proved in the proof file from the       *)
(* theorem of s2n_hash_new, for a zeroed HMAC state): when the call of       *)
(* s2n_hash_new for one of the hash states fails, the states before it have  *)
(* new contexts, that state has the implementation s2n_evp_hash and a NULL   *)
(* context, and the states after it are untouched.                           *)
(*                                                                           *)
(* The statement assumes that the 592 bytes of the keys are 0 (as their      *)
(* callers make them) and apart from the other regions. The struct           *)
(* s2n_tls13_keys (592 bytes; its layout, which offsets.ml does not have, is *)
(* installed below from gen_offsets.py with the structure added, with the    *)
(* values of the names that s2n_tls13_generate_unsigned_cert_verify_content_ *)
(* spec.ml installs) has the fields above, and its HMAC state has the hash   *)
(* states inner, inner_just_key, outer and outer_just_key at 176, 232, 288   *)
(* and 344. The frame is conditional, so that callers can use the statement  *)
(* for NULL keys too: then only the stack and the thread-local block are     *)
(* written. The function uses 32 bytes of stack for its frame, and           *)
(* s2n_hmac_new 64 + sk below it.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_hash_alg_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of struct s2n_tls13_keys (from gen_offsets.py with the         *)
(* structure added).                                                         *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_tls13_keys_size",592;
  "s2n_tls13_keys__hmac_algorithm",0;
  "s2n_tls13_keys__hmac_algorithm_size",4;
  "s2n_tls13_keys__hash_algorithm",4;
  "s2n_tls13_keys__hash_algorithm_size",4;
  "s2n_tls13_keys__size",8;
  "s2n_tls13_keys__size_size",1;
  "s2n_tls13_keys__extract_secret",16;
  "s2n_tls13_keys__extract_secret_size",24;
  "s2n_tls13_keys__derive_secret",40;
  "s2n_tls13_keys__derive_secret_size",24;
  "s2n_tls13_keys__extract_secret_bytes",64;
  "s2n_tls13_keys__extract_secret_bytes_size",48;
  "s2n_tls13_keys__derive_secret_bytes",112;
  "s2n_tls13_keys__derive_secret_bytes_size",48;
  "s2n_tls13_keys__hmac",160;
  "s2n_tls13_keys__hmac_size",432;
  "s2n_tls13_keys__hmac__inner",176;
  "s2n_tls13_keys__hmac__inner_just_key",232;
  "s2n_tls13_keys__hmac__outer",288;
  "s2n_tls13_keys__hmac__outer_just_key",344];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_keys_init"; "s2n_hmac_hash_alg"; "s2n_hash_digest_size_fn";
   "s2n_blob_init"; "s2n_hmac_new"; "s2n_hash_new"; "data_s2n_evp_hash";
   "got_EVP_MD_CTX_new"; "S2N_ERR_NULL"; "S2N_ERR_HMAC_INVALID_ALGORITHM"];;

(* ------------------------------------------------------------------------- *)
(* A hash state at st that s2n_hash_free can free, with the implementation i *)
(* (NULL or s2n_evp_hash) and the context c (NULL or a context of AWS-LC:    *)
(* the initial relation holds at it); contexts of which those that are not   *)
(* NULL are different; and contexts that are NULL or at which no relation    *)
(* holds in the contents m (new ones). They are predicates, so that the case *)
(* splits of a simulation do not split their disjunctions.                   *)
(* ------------------------------------------------------------------------- *)

let s2n_tls13_keys_hstate_gcc13_O2 = new_definition
 `s2n_tls13_keys_hstate_gcc13_O2 (pc:num)
     (mdr:num->int64->num->byte list->bool) (m:num) (st:int64) (i:int64)
     (c:int64) (s:armstate) <=>
    read (memory :> bytes64 st) s = i /\
    read (memory :> bytes64(word_add st (word 32))) s = c /\
    (i = word 0 \/ i = word(pc + data_s2n_evp_hash)) /\
    (c = word 0 \/ mdr m c 0 [])`;;

let s2n_tls13_keys_distinct_gcc13_O2 = new_definition
 `s2n_tls13_keys_distinct_gcc13_O2 (l:int64 list) <=>
    PAIRWISE (\c d. c = d ==> c = word 0) l`;;

let s2n_tls13_keys_new_gcc13_O2 = new_definition
 `s2n_tls13_keys_new_gcc13_O2 (mdr:num->int64->num->byte list->bool)
     (m:num) (l:int64 list) <=>
    ALL (\c. c = word 0 \/ !a bs. ~mdr m c a bs) l`;;

(* ------------------------------------------------------------------------- *)
(* The keys at keys as s2n_tls13_keys_init leaves them on success for the    *)
(* HMAC algorithm alg (at most 8), with the contexts ictx, ikctx, octx and   *)
(* okctx of the four hash states of the HMAC state: the HMAC algorithm, its  *)
(* hash algorithm, the length of its digests (in 8 bits), the two blobs over *)
(* their buffers with that length (allocated 0, not growable), and the HMAC  *)
(* state as after s2n_hmac_new.                                              *)
(* ------------------------------------------------------------------------- *)

let s2n_tls13_keys_gcc13_O2 = new_definition
 `s2n_tls13_keys_gcc13_O2 (pc:num) (mdr:num->int64->num->byte list->bool)
     (m:num) (keys:int64) (alg:num) (ictx:int64) (ikctx:int64)
     (octx:int64) (okctx:int64) (s:armstate) <=>
    alg <= 8 /\
    read (memory :> bytes32 keys) s = word alg /\
    read (memory :> bytes32(word_add keys (word 4))) s =
    word(EL alg s2n_hmac_hash_algs_gcc13_O2) /\
    read (memory :> bytes8(word_add keys (word 8))) s =
    word(EL alg s2n_hmac_digest_sizes_gcc13_O2) /\
    read (memory :> bytes64(word_add keys (word 16))) s =
    word_add keys (word 64) /\
    read (memory :> bytes32(word_add keys (word 24))) s =
    word(EL alg s2n_hmac_digest_sizes_gcc13_O2) /\
    read (memory :> bytes32(word_add keys (word 28))) s = word 0 /\
    ~bit 0 (read (memory :> bytes8(word_add keys (word 32))) s) /\
    read (memory :> bytes64(word_add keys (word 40))) s =
    word_add keys (word 112) /\
    read (memory :> bytes32(word_add keys (word 48))) s =
    word(EL alg s2n_hmac_digest_sizes_gcc13_O2) /\
    read (memory :> bytes32(word_add keys (word 52))) s = word 0 /\
    ~bit 0 (read (memory :> bytes8(word_add keys (word 56))) s) /\
    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add keys (word 160)) ictx ikctx
      octx okctx s`;;

(* The length of the HMAC of alg is that of the digests of its hash          *)

let S2N_TLS13_KEYS_HMAC_DIGEST_SIZES = prove
 (`!alg. alg <= 8
         ==> EL (EL alg s2n_hmac_hash_algs_gcc13_O2)
                s2n_hash_digest_sizes_gcc13_O2 =
             EL alg s2n_hmac_digest_sizes_gcc13_O2`,
  REWRITE_TAC[ARITH_RULE `n <= 8 <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/
                          n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_hmac_hash_algs_gcc13_O2; s2n_hash_digest_sizes_gcc13_O2;
              s2n_hmac_digest_sizes_gcc13_O2] THEN
  CONV_TAC(TOP_DEPTH_CONV EL_CONV) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_hmac_new for a zeroed HMAC state, with the hash states for every      *)
(* outcome (see the header).                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2_STMT =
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
               (~(st = word 0) ==> read (memory :> bytes(st,432)) s = 0) /\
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
                  ?i0 i1 i2 i3 c0 c1 c2 c3 m'.
                    read (memory :> bytes(ka,kl)) s = m' /\
                    evp_md_ctx_frame mdr ko m (word 0) m' /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m'
                      (word_add st (word 16)) i0 c0 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m'
                      (word_add st (word 72)) i1 c1 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m'
                      (word_add st (word 128)) i2 c2 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m'
                      (word_add st (word 184)) i3 c3 s /\
                    s2n_tls13_keys_new_gcc13_O2 mdr m [c0; c1; c2; c3] /\
                    s2n_tls13_keys_distinct_gcc13_O2 [c0; c1; c2; c3] /\
                    (read X0 s = word 0 /\
                     s2n_hmac_ctxs_gcc13_O2 pc mdr m' st c0 c1 c2 c3 s \/
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 64)),
                                      sk + 64);
                      memory :> bytes(word_add st (word 16),208);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2 =
  assume_spec S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_KEYS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!keys alg m pc returnaddress stackpointer tga nwf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 96)),sk + 96))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(keys = word 0)
      ==> ALL (nonoverlapping (keys,592))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 96)),sk + 96;
            tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_keys_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = keys /\ read W1 s = alg /\
               (~(keys = word 0) ==> read (memory :> bytes(keys,592)) s = 0) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if keys = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  ?i0 i1 i2 i3 c0 c1 c2 c3 m'.
                    read (memory :> bytes(ka,kl)) s = m' /\
                    evp_md_ctx_frame mdr ko m (word 0) m' /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m'
                      (word_add keys (word 176)) i0 c0 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m'
                      (word_add keys (word 232)) i1 c1 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m'
                      (word_add keys (word 288)) i2 c2 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m'
                      (word_add keys (word 344)) i3 c3 s /\
                    s2n_tls13_keys_new_gcc13_O2 mdr m [c0; c1; c2; c3] /\
                    s2n_tls13_keys_distinct_gcc13_O2 [c0; c1; c2; c3] /\
                    (if 8 < val alg then
                       read X0 s = word 0xffffffff /\
                       read (memory :> bytes32
                              (word_add tlsb (word tls_s2n_errno))) s =
                       word S2N_ERR_HMAC_INVALID_ALGORITHM
                     else
                       read X0 s = word 0 /\
                       s2n_tls13_keys_gcc13_O2 pc mdr m' keys (val alg)
                         c0 c1 c2 c3 s \/
                       read X0 s = word 0xffffffff /\
                       read (memory :> bytes32
                              (word_add tlsb (word tls_s2n_errno))) s =
                       word S2N_ERR_NULL)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 96)),
                                      sk + 96)] ,,
           (if keys = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(keys,592);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_TLS13_KEYS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_TLS13_KEYS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
