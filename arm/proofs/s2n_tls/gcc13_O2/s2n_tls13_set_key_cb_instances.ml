(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract s2n_tls13_set_key_cb_contract_gcc13_O2 of the set-key        *)
(* callbacks of s2n_tls13_key_schedule_set_key (see its spec file), proved   *)
(* for the ciphers of the three TLS 1.3 record algorithms of the image from  *)
(* the theorems of their set_encryption_key and set_decryption_key           *)
(* functions:                                                                *)
(*                                                                           *)
(*  - data_s2n_tls13_aes128_gcm, the cipher of                               *)
(*    data_s2n_tls13_record_alg_aes128_gcm: the AEAD algorithm 5 of          *)
(*    crypto_aead_contracts.ml (AES-128-GCM for TLS 1.3) and keys of 16      *)
(*    bytes (S2N_TLS13_SET_KEY_CB_AES128_GCM_GCC13_O2);                      *)
(*  - data_s2n_tls13_aes256_gcm, the cipher of                               *)
(*    data_s2n_tls13_record_alg_aes256_gcm: the algorithm 6 (AES-256-GCM for *)
(*    TLS 1.3) and keys of 32 bytes (S2N_TLS13_SET_KEY_CB_AES256_GCM_...);   *)
(*  - data_s2n_chacha20_poly1305, the cipher of                              *)
(*    data_s2n_tls13_record_alg_chacha20_poly1305: the algorithm 7           *)
(*    (ChaCha20-Poly1305) and keys of 32 bytes                               *)
(*    (S2N_TLS13_SET_KEY_CB_CHACHA20_POLY1305_GCC13_O2).                     *)
(*                                                                           *)
(* The cipher structures are in the library's writable data, and the         *)
(* loader's RELATIVE relocations set their function pointers: each lemma has *)
(* as preconditions the values that tools/reloc.py --object gives for the    *)
(* slots s2n_cipher__set_decryption_key and s2n_cipher__set_encryption_key   *)
(* of the cipher (checked below against relocs.ml), and states the contract  *)
(* for the pointers fdec and fenc read from them (in the form in which       *)
(* s2n_tls13_key_schedule_set_key reads them, with ciph the address of the   *)
(* cipher), with the algorithm and the key size of the cipher, under the     *)
(* contracts of the two AWS-LC functions that the callbacks call             *)
(* (EVP_aead_..., which gives the object of the algorithm, and               *)
(* EVP_AEAD_CTX_init). The contract of each function comes from its theorem: *)
(* the contract's non-NULL arguments and key blob of the cipher's key size   *)
(* select the outcome of the theorem in which EVP_AEAD_CTX_init is called,   *)
(* whose error case is merged into the result -1, and the theorem's frame is *)
(* the contract's without X30.                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_set_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes256_gcm_set_encryption_key_tls13_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_chacha20_poly1305_set_encryption_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_chacha20_poly1305_set_decryption_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/relocs.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["data_s2n_tls13_aes128_gcm"; "data_s2n_tls13_aes256_gcm";
   "data_s2n_chacha20_poly1305"; "s2n_cipher__set_decryption_key";
   "s2n_cipher__set_encryption_key";
   "s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13";
   "s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13";
   "s2n_aead_cipher_aes256_gcm_set_encryption_key_tls13";
   "s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13";
   "s2n_aead_chacha20_poly1305_set_encryption_key";
   "s2n_aead_chacha20_poly1305_set_decryption_key"];;

(* The slots and their values, as in relocs.ml                              *)

let () =
  let l = dest_list(rhs(concl(SPEC_ALL
            s2n_tls_libs2n_gcc13_O2_relocated))) in
  let wpc n = mk_comb(`word:num->int64`,
                mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n)) in
  List.iter (fun (d,f,v) ->
    if not(mem (mk_pair(wpc(layout d + layout f),wpc(layout v))) l) then
      failwith ("not relocated: "^d^" "^f))
   ["data_s2n_tls13_aes128_gcm","s2n_cipher__set_decryption_key",
    "s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13";
    "data_s2n_tls13_aes128_gcm","s2n_cipher__set_encryption_key",
    "s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13";
    "data_s2n_tls13_aes256_gcm","s2n_cipher__set_decryption_key",
    "s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13";
    "data_s2n_tls13_aes256_gcm","s2n_cipher__set_encryption_key",
    "s2n_aead_cipher_aes256_gcm_set_encryption_key_tls13";
    "data_s2n_chacha20_poly1305","s2n_cipher__set_decryption_key",
    "s2n_aead_chacha20_poly1305_set_decryption_key";
    "data_s2n_chacha20_poly1305","s2n_cipher__set_encryption_key",
    "s2n_aead_chacha20_poly1305_set_encryption_key"];;

(* ------------------------------------------------------------------------- *)
(* The contract of one callback from the theorem th of its function, whose   *)
(* algorithm is a and key size n (val ksize = n gives ksize = word n), for   *)
(* the GOT slot agf of its AEAD object.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_TSKCB_PREPOST = prove
 (`!P Q C P' Q' C'.
      ensures (arm:armstate->armstate->bool) P Q C ==>
      (!x. P' x ==> P x) /\ (!x. Q x ==> Q' x) /\ C subsumed C' ==>
      ensures arm P' Q' C'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC `C:armstate->armstate->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  MAP_EVERY EXISTS_TAC [`P:armstate->bool`; `Q:armstate->bool`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_TSKCB_TAC th n agf =
  let nt = mk_small_numeral n in
  let kth = prove
   (mk_forall(`ksize:int32`,
      mk_imp(mk_eq(`val(ksize:int32)`,nt),
             mk_eq(`ksize:int32`,mk_comb(`word:num->int32`,nt)))),
    GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_tls13_set_key_cb_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC
   [`keyp:int64`; `inb:int64`; `actx:int64`; `kdata:int64`;
    `ksize:int32`; `kb:byte list`; `m:num`; `stackpointer:int64`;
    `returnaddress:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if concl th = mk_eq(`val(ksize:int32)`,nt)
                          then SUBST_ALL_TAC(MATCH_MP kth th)
                          else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)) THEN
  CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
  MP_TAC(SPECL
   [`keyp:int64`; `inb:int64`; `actx:int64`; `kdata:int64`;
    mk_comb(`word:num->int32`,nt); `kb:byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; agf;
    `itf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`; `aeads:num->int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] th) THEN
  ASM_REWRITE_TAC[ALL] THEN
  W(fun (_,w) ->
    if is_imp w && is_imp(lhand w) then
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        NONOVERLAPPING_TAC;
        ALL_TAC]
    else ALL_TAC) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP S2N_TSKCB_PREPOST) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `s:armstate` THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    SUBSUMED_MAYCHANGE_TAC];;

(* ------------------------------------------------------------------------- *)
(* The six callbacks.                                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The six callbacks.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_TSKCB_AES128_GCM_ENC = prove
 (`!pc tga agf5 agf6 agf7 itf sk ka kl
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) (aeads:num->int64) tlsb ea el ev.
     evp_aead_contract agf5 ea el ev sk ka kl aeadv blkv cipv ko (aeads 5) /\
     evp_aead_ctx_init_contract itf ea el ev sk ka kl aeadv blkv cipv ko aeads
     ==> s2n_tls13_set_key_cb_contract_gcc13_O2
           (word(pc + s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13))
           5 16 pc tga agf5 agf6 agf7 itf sk ka kl aeadv blkv cipv ko tlsb
           ea el ev`,
  S2N_TSKCB_TAC
   S2N_AEAD_CIPHER_AES128_GCM_SET_ENCRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   16 `agf5:int64`);;

let S2N_TSKCB_AES128_GCM_DEC = prove
 (`!pc tga agf5 agf6 agf7 itf sk ka kl
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) (aeads:num->int64) tlsb ea el ev.
     evp_aead_contract agf5 ea el ev sk ka kl aeadv blkv cipv ko (aeads 5) /\
     evp_aead_ctx_init_contract itf ea el ev sk ka kl aeadv blkv cipv ko aeads
     ==> s2n_tls13_set_key_cb_contract_gcc13_O2
           (word(pc + s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13))
           5 16 pc tga agf5 agf6 agf7 itf sk ka kl aeadv blkv cipv ko tlsb
           ea el ev`,
  S2N_TSKCB_TAC
   S2N_AEAD_CIPHER_AES128_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   16 `agf5:int64`);;

let S2N_TSKCB_AES256_GCM_ENC = prove
 (`!pc tga agf5 agf6 agf7 itf sk ka kl
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) (aeads:num->int64) tlsb ea el ev.
     evp_aead_contract agf6 ea el ev sk ka kl aeadv blkv cipv ko (aeads 6) /\
     evp_aead_ctx_init_contract itf ea el ev sk ka kl aeadv blkv cipv ko aeads
     ==> s2n_tls13_set_key_cb_contract_gcc13_O2
           (word(pc + s2n_aead_cipher_aes256_gcm_set_encryption_key_tls13))
           6 32 pc tga agf5 agf6 agf7 itf sk ka kl aeadv blkv cipv ko tlsb
           ea el ev`,
  S2N_TSKCB_TAC
   S2N_AEAD_CIPHER_AES256_GCM_SET_ENCRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   32 `agf6:int64`);;

let S2N_TSKCB_AES256_GCM_DEC = prove
 (`!pc tga agf5 agf6 agf7 itf sk ka kl
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) (aeads:num->int64) tlsb ea el ev.
     evp_aead_contract agf6 ea el ev sk ka kl aeadv blkv cipv ko (aeads 6) /\
     evp_aead_ctx_init_contract itf ea el ev sk ka kl aeadv blkv cipv ko aeads
     ==> s2n_tls13_set_key_cb_contract_gcc13_O2
           (word(pc + s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13))
           6 32 pc tga agf5 agf6 agf7 itf sk ka kl aeadv blkv cipv ko tlsb
           ea el ev`,
  S2N_TSKCB_TAC
   S2N_AEAD_CIPHER_AES256_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   32 `agf6:int64`);;

let S2N_TSKCB_CHACHA20_POLY1305_ENC = prove
 (`!pc tga agf5 agf6 agf7 itf sk ka kl
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) (aeads:num->int64) tlsb ea el ev.
     evp_aead_contract agf7 ea el ev sk ka kl aeadv blkv cipv ko (aeads 7) /\
     evp_aead_ctx_init_contract itf ea el ev sk ka kl aeadv blkv cipv ko aeads
     ==> s2n_tls13_set_key_cb_contract_gcc13_O2
           (word(pc + s2n_aead_chacha20_poly1305_set_encryption_key))
           7 32 pc tga agf5 agf6 agf7 itf sk ka kl aeadv blkv cipv ko tlsb
           ea el ev`,
  S2N_TSKCB_TAC
   S2N_AEAD_CHACHA20_POLY1305_SET_ENCRYPTION_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   32 `agf7:int64`);;

let S2N_TSKCB_CHACHA20_POLY1305_DEC = prove
 (`!pc tga agf5 agf6 agf7 itf sk ka kl
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) (aeads:num->int64) tlsb ea el ev.
     evp_aead_contract agf7 ea el ev sk ka kl aeadv blkv cipv ko (aeads 7) /\
     evp_aead_ctx_init_contract itf ea el ev sk ka kl aeadv blkv cipv ko aeads
     ==> s2n_tls13_set_key_cb_contract_gcc13_O2
           (word(pc + s2n_aead_chacha20_poly1305_set_decryption_key))
           7 32 pc tga agf5 agf6 agf7 itf sk ka kl aeadv blkv cipv ko tlsb
           ea el ev`,
  S2N_TSKCB_TAC
   S2N_AEAD_CHACHA20_POLY1305_SET_DECRYPTION_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   32 `agf7:int64`);;

(* ------------------------------------------------------------------------- *)
(* The ciphers: for the pointers fenc and fdec read from the slots of the    *)
(* cipher structure at data (word_add (word(pc + data)) (word off), as       *)
(* s2n_tls13_key_schedule_set_key reads them), relocated to the code of the  *)
(* callbacks, the contracts from the lemmas enc and dec above.               *)
(* ------------------------------------------------------------------------- *)

let S2N_TSKCB_CIPHER_TAC enc dec =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    if is_var r then SUBST_ALL_TAC(SYM th) else NO_TAC)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC enc; MATCH_MP_TAC dec] THEN
  EXISTS_TAC `aeads:num->int64` THEN ASM_REWRITE_TAC[];;

let S2N_TLS13_SET_KEY_CB_AES128_GCM_GCC13_O2 = prove
 (`!pc s fenc fdec tga agf5 agf6 agf7 itf sk ka kl
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) (aeads:num->int64) tlsb ea el ev.
     evp_aead_contract agf5 ea el ev sk ka kl aeadv blkv cipv ko (aeads 5) /\
     evp_aead_ctx_init_contract itf ea el ev sk ka kl aeadv blkv cipv ko
       aeads /\
     read (memory :> bytes64
       (word(pc + data_s2n_tls13_aes128_gcm +
             s2n_cipher__set_decryption_key))) s =
     word(pc + s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13) /\
     read (memory :> bytes64
       (word(pc + data_s2n_tls13_aes128_gcm +
             s2n_cipher__set_encryption_key))) s =
     word(pc + s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13) /\
     read (memory :> bytes64(word_add (word(pc + data_s2n_tls13_aes128_gcm))
            (word s2n_cipher__set_decryption_key))) s = fdec /\
     read (memory :> bytes64(word_add (word(pc + data_s2n_tls13_aes128_gcm))
            (word s2n_cipher__set_encryption_key))) s = fenc
     ==> s2n_tls13_set_key_cb_contract_gcc13_O2 fenc 5 16 pc tga agf5 agf6
           agf7 itf sk ka kl aeadv blkv cipv ko tlsb ea el ev /\
         s2n_tls13_set_key_cb_contract_gcc13_O2 fdec 5 16 pc tga agf5 agf6
           agf7 itf sk ka kl aeadv blkv cipv ko tlsb ea el ev`,
  S2N_TSKCB_CIPHER_TAC S2N_TSKCB_AES128_GCM_ENC S2N_TSKCB_AES128_GCM_DEC);;

let S2N_TLS13_SET_KEY_CB_AES256_GCM_GCC13_O2 = prove
 (`!pc s fenc fdec tga agf5 agf6 agf7 itf sk ka kl
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) (aeads:num->int64) tlsb ea el ev.
     evp_aead_contract agf6 ea el ev sk ka kl aeadv blkv cipv ko (aeads 6) /\
     evp_aead_ctx_init_contract itf ea el ev sk ka kl aeadv blkv cipv ko
       aeads /\
     read (memory :> bytes64
       (word(pc + data_s2n_tls13_aes256_gcm +
             s2n_cipher__set_decryption_key))) s =
     word(pc + s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13) /\
     read (memory :> bytes64
       (word(pc + data_s2n_tls13_aes256_gcm +
             s2n_cipher__set_encryption_key))) s =
     word(pc + s2n_aead_cipher_aes256_gcm_set_encryption_key_tls13) /\
     read (memory :> bytes64(word_add (word(pc + data_s2n_tls13_aes256_gcm))
            (word s2n_cipher__set_decryption_key))) s = fdec /\
     read (memory :> bytes64(word_add (word(pc + data_s2n_tls13_aes256_gcm))
            (word s2n_cipher__set_encryption_key))) s = fenc
     ==> s2n_tls13_set_key_cb_contract_gcc13_O2 fenc 6 32 pc tga agf5 agf6
           agf7 itf sk ka kl aeadv blkv cipv ko tlsb ea el ev /\
         s2n_tls13_set_key_cb_contract_gcc13_O2 fdec 6 32 pc tga agf5 agf6
           agf7 itf sk ka kl aeadv blkv cipv ko tlsb ea el ev`,
  S2N_TSKCB_CIPHER_TAC S2N_TSKCB_AES256_GCM_ENC
    S2N_TSKCB_AES256_GCM_DEC);;

let S2N_TLS13_SET_KEY_CB_CHACHA20_POLY1305_GCC13_O2 = prove
 (`!pc s fenc fdec tga agf5 agf6 agf7 itf sk ka kl
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) (aeads:num->int64) tlsb ea el ev.
     evp_aead_contract agf7 ea el ev sk ka kl aeadv blkv cipv ko (aeads 7) /\
     evp_aead_ctx_init_contract itf ea el ev sk ka kl aeadv blkv cipv ko
       aeads /\
     read (memory :> bytes64
       (word(pc + data_s2n_chacha20_poly1305 +
             s2n_cipher__set_decryption_key))) s =
     word(pc + s2n_aead_chacha20_poly1305_set_decryption_key) /\
     read (memory :> bytes64
       (word(pc + data_s2n_chacha20_poly1305 +
             s2n_cipher__set_encryption_key))) s =
     word(pc + s2n_aead_chacha20_poly1305_set_encryption_key) /\
     read (memory :> bytes64(word_add (word(pc + data_s2n_chacha20_poly1305))
            (word s2n_cipher__set_decryption_key))) s = fdec /\
     read (memory :> bytes64(word_add (word(pc + data_s2n_chacha20_poly1305))
            (word s2n_cipher__set_encryption_key))) s = fenc
     ==> s2n_tls13_set_key_cb_contract_gcc13_O2 fenc 7 32 pc tga agf5 agf6
           agf7 itf sk ka kl aeadv blkv cipv ko tlsb ea el ev /\
         s2n_tls13_set_key_cb_contract_gcc13_O2 fdec 7 32 pc tga agf5 agf6
           agf7 itf sk ka kl aeadv blkv cipv ko tlsb ea el ev`,
  S2N_TSKCB_CIPHER_TAC S2N_TSKCB_CHACHA20_POLY1305_ENC
    S2N_TSKCB_CHACHA20_POLY1305_DEC);;
