(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Abstract contracts for the functions of AWS-LC with which s2n-tls         *)
(* protects records: the AEAD functions (EVP_AEAD_CTX_zero, _init, _seal,    *)
(* _open, _cleanup and _free, and the functions that return the objects of   *)
(* the AEAD algorithms, such as EVP_aead_aes_128_gcm_tls13), AWS-LC's        *)
(* allocator (OPENSSL_malloc and OPENSSL_free), with which s2n-tls allocates *)
(* the AEAD contexts of its session keys, and the creation and freeing of    *)
(* the cipher contexts (EVP_CIPHER_CTX_new and EVP_CIPHER_CTX_free) that the *)
(* session keys also hold. This is the AEAD group of the design of the      *)
(* digest group in crypto_contracts.ml, in its style: a contract states the  *)
(* behaviour of the function at an address f (which a caller reads from the  *)
(* GOT) in any state where the region (ea,el) holding its code and constant  *)
(* data has the contents ev; the function uses up to sk bytes of stack below *)
(* the stack pointer (16-byte aligned), and all of AWS-LC's own state is in  *)
(* one region (ka,kl), which the callers never write.                        *)
(*                                                                           *)
(* The primitives are parameters, about which nothing is assumed beyond     *)
(* being functions: SEAL a k n d p is the output (the ciphertext with its    *)
(* tag) of sealing the plaintext p with the additional data d and the nonce  *)
(* n by the algorithm a with the key k (all byte lists), and OPEN a k n d c  *)
(* is SOME p for the plaintext p of the ciphertext c, or NONE when c is not  *)
(* authentic (nothing says that OPEN undoes SEAL, or what the lengths of     *)
(* their results are). The algorithms are numbered by AWS-LC's objects for   *)
(* them: 1 AES-128-GCM, 2 AES-256-GCM, 3 and 4 the same with the nonce       *)
(* checks for TLS 1.2, 5 and 6 the same with the nonce checks for TLS 1.3,   *)
(* and 7 ChaCha20-Poly1305 (0 for none). The addresses of the objects are a  *)
(* parameter aeads as well: aeads a for the algorithm a, as the functions    *)
(* that return them give it (evp_aead_contract). On success the variants for *)
(* TLS compute what the plain ones do (their checks only add failures), but  *)
(* since they are different objects they have their own numbers.             *)
(*                                                                           *)
(* The abstract values of AWS-LC's objects are given by decoders of the      *)
(* contents m of the region (ka,kl):                                         *)
(*  - aeadv m p is SOME(a,k) for an AEAD context (EVP_AEAD_CTX) at p with    *)
(*    the algorithm a and the key k (and tags of 16 bytes), SOME(0,[]) for   *)
(*    one with no algorithm (zeroed or cleaned up), and NONE if there is no  *)
(*    AEAD context at p;                                                     *)
(*  - blkv m p is SOME n for a block of n bytes at p that OPENSSL_malloc     *)
(*    returned and that has not been freed (s2n-tls's AEAD contexts are in   *)
(*    such blocks), and NONE otherwise;                                      *)
(*  - cipv m p is SOME for a cipher context (EVP_CIPHER_CTX) at p, with a    *)
(*    value of an arbitrary type that the contracts here do not use, and     *)
(*    NONE if there is none;                                                 *)
(*  - ko m gives the values of all of AWS-LC's other objects, as in          *)
(*    crypto_contracts.ml (a caller that uses both groups instantiates the   *)
(*    ko of each group with the decoders of the other).                      *)
(* A call changes the decoders only at the objects it works on (aead_frame   *)
(* below), whether it succeeds or fails; a failure leaves an object it works *)
(* on an object of the same kind, with an unknown value, and its outputs     *)
(* changed arbitrarily, so that the error paths of the callers, which free   *)
(* their objects, can be verified. A call that can fail may always fail      *)
(* (nondeterministically, with its error result), so nothing is assumed     *)
(* about failure-freedom. New objects are where the decoder was NONE before; *)
(* NULL results are allowed. The contracts ask only for what any             *)
(* implementation of the interface does (a real AWS-LC satisfies them, with  *)
(* its own SEAL, OPEN and aeads and decoders that map its objects to their   *)
(* algorithms, keys and sizes), and they cover the cases that s2n-tls uses:  *)
(* the AEAD contexts are in blocks of at least 584 bytes (the size of        *)
(* EVP_AEAD_CTX in AWS-LC 5.15.0, which s2n-tls allocates),                  *)
(* EVP_AEAD_CTX_init is called on a context with no algorithm or with one    *)
(* that holds a key (which s2n-tls replaces during a handshake), with tags   *)
(* of 16 bytes and no engine, EVP_AEAD_CTX_seal and EVP_AEAD_CTX_open on a   *)
(* context that holds an algorithm (the AWS-LC build of the image, run under *)
(* QEMU, fails with SIGSEGV when sealing or opening with a context that has  *)
(* none, zeroed or after a failed initialization), and the outputs of        *)
(* sealing and opening are their inputs (in-place operation) or disjoint     *)
(* from them. A decoder of the memory exists for the contexts themselves     *)
(* (the state of a context determines its algorithm and its key), but the    *)
(* memory alone does not tell a fresh block of OPENSSL_malloc, whose         *)
(* contents are arbitrary, from an object of another kind; as for the        *)
(* digests (crypto_contracts.ml), a relational decoder, or one with the      *)
(* history of the allocations, would close that gap.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/contracts.ml";;

(* ------------------------------------------------------------------------- *)
(* The change of the region from m to m' by calls that work on the AEAD      *)
(* contexts at the addresses in xa, the blocks of OPENSSL_malloc in xb and   *)
(* the cipher contexts in xc: each decoder is unchanged at all other         *)
(* addresses, and the other objects are unchanged.                           *)
(* ------------------------------------------------------------------------- *)

let aead_frame = new_definition
 `aead_frame (aeadv:num->int64->(num#byte list)option)
             (blkv:num->int64->num option) (cipv:num->int64->C option)
             (ko:num->K) (m:num) (xa:int64->bool) (xb:int64->bool)
             (xc:int64->bool) (m':num) <=>
    (!p. ~(p IN xa) ==> aeadv m' p = aeadv m p) /\
    (!p. ~(p IN xb) ==> blkv m' p = blkv m p) /\
    (!p. ~(p IN xc) ==> cipv m' p = cipv m p) /\
    ko m' = ko m`;;

let AEAD_FRAME_REFL = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) m xa xb xc.
        aead_frame aeadv blkv cipv ko m xa xb xc m`,
  REWRITE_TAC[aead_frame]);;

let AEAD_FRAME_TRANS = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) m1 m2 m3 xa xb xc ya yb yc.
        aead_frame aeadv blkv cipv ko m1 xa xb xc m2 /\
        aead_frame aeadv blkv cipv ko m2 ya yb yc m3
        ==> aead_frame aeadv blkv cipv ko m1 (xa UNION ya) (xb UNION yb)
                       (xc UNION yc) m3`,
  REWRITE_TAC[aead_frame; IN_UNION; DE_MORGAN_THM] THEN MESON_TAC[]);;

let AEAD_FRAME_MONO = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) m m' xa xb xc ya yb yc.
        aead_frame aeadv blkv cipv ko m xa xb xc m' /\
        xa SUBSET ya /\ xb SUBSET yb /\ xc SUBSET yc
        ==> aead_frame aeadv blkv cipv ko m ya yb yc m'`,
  REWRITE_TAC[aead_frame; SUBSET] THEN MESON_TAC[]);;

let AEAD_FRAME_OTHER = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) m m' xa xb xc p.
        aead_frame aeadv blkv cipv ko m xa xb xc m'
        ==> (~(p IN xa) ==> aeadv m' p = aeadv m p) /\
            (~(p IN xb) ==> blkv m' p = blkv m p) /\
            (~(p IN xc) ==> cipv m' p = cipv m p) /\
            ko m' = ko m`,
  REWRITE_TAC[aead_frame] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The functions that return the object of an algorithm (EVP_aead_aes_128_   *)
(* gcm_tls13 and the others): the result aead, with no change to any         *)
(* decoder (they may initialize the object in AWS-LC's region on their       *)
(* first call).                                                              *)
(* ------------------------------------------------------------------------- *)

let evp_aead_contract = new_definition
 `evp_aead_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
     (aead:int64) <=>
    !m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  read X0 s = aead /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       aead_frame aeadv blkv cipv ko m {} {} {} m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_AEAD_CTX_zero(ctx), for a block of at least 584 bytes (which may hold *)
(* a context already): it is an AEAD context with no algorithm.              *)
(* ------------------------------------------------------------------------- *)

let evp_aead_ctx_zero_contract = new_definition
 `evp_aead_ctx_zero_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option)
     (ko:num->K) <=>
    !ctx n m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        blkv m ctx = SOME n /\ 584 <= n
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       aeadv m' ctx = SOME(0,[]) /\
                       aead_frame aeadv blkv cipv ko m {ctx} {} {} m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_AEAD_CTX_init(ctx, aeads a, key, keylen, 16, NULL), for any context   *)
(* (one with no algorithm, or one that holds an algorithm and a key, which   *)
(* the call replaces) and one of the algorithms 1 to 7, with the keylen      *)
(* bytes kb at key: on success (the int result 1) the context has the        *)
(* algorithm a and the key kb; in any case it is still a context. The AWS-LC *)
(* build of the image (5.15.0, run under QEMU on several CPU models)         *)
(* initializes a context that holds a key, of any of the algorithms 1 to 7,  *)
(* as it initializes a zeroed one: the same results of sealing and opening   *)
(* afterwards, the nonce checks of the TLS variants started afresh and no    *)
(* allocation; after a failed initialization (a wrong key length) a good one *)
(* also works.                                                               *)
(* ------------------------------------------------------------------------- *)

let evp_aead_ctx_init_contract = new_definition
 `evp_aead_ctx_init_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
     (aeads:num->int64) <=>
    !ctx a key keylen kb m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        nonoverlapping (key,val keylen) (word_sub stackpointer (word sk),sk) /\
        nonoverlapping (key,val keylen) (ka,kl) /\
        ~(aeadv m ctx = NONE) /\ 1 <= a /\ a <= 7
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; aeads a; key; keylen; word 16; word 0] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  read (memory :> bytelist(key,val keylen)) s = kb)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         ~(aeadv m' ctx = NONE) /\
                         aead_frame aeadv blkv cipv ko m {ctx} {} {} m' /\
                         (word_zx r:int32 = word 1
                          ==> aeadv m' ctx = SOME(a,kb)))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_AEAD_CTX_seal(ctx, out, outlen, maxout, nonce, nlen, in, inlen, ad,   *)
(* adlen), with the last two arguments on the stack, for a context with an   *)
(* algorithm a (not 0: with a context that has no algorithm the AWS-LC build *)
(* of the image fails with SIGSEGV) and the key k, the nonce n, the          *)
(* additional data d and the plaintext p: on success (1) the output          *)
(* SEAL a k n d p, of at most maxout bytes, is at out and its length in the  *)
(* size_t at outlen, and the context is unchanged; in any case it is still a *)
(* context. The output is the input or disjoint from it, and the function    *)
(* may also write its stack arguments.                                       *)
(* ------------------------------------------------------------------------- *)

let evp_aead_ctx_seal_contract = new_definition
 `evp_aead_ctx_seal_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
     (SEAL:num->byte list->byte list->byte list->byte list->byte list) <=>
    !ctx out outlen maxout nonce nlen inp inlen ad adlen a k n d p m
     stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        aeadv m ctx = SOME(a,k) /\ ~(a = 0) /\
        ALL (nonoverlapping (out,val maxout))
            [word_sub stackpointer (word sk),sk; stackpointer,16; ka,kl;
             ea,el; outlen,8; nonce,val nlen; ad,val adlen] /\
        (out = inp \/ nonoverlapping (out,val maxout) (inp,val inlen)) /\
        ALL (nonoverlapping (outlen,8))
            [word_sub stackpointer (word sk),sk; stackpointer,16; ka,kl;
             ea,el; nonce,val nlen; ad,val adlen; inp,val inlen] /\
        ALL (nonoverlapping (nonce,val nlen))
            [word_sub stackpointer (word sk),sk; stackpointer,16; ka,kl] /\
        ALL (nonoverlapping (ad,val adlen))
            [word_sub stackpointer (word sk),sk; stackpointer,16; ka,kl] /\
        ALL (nonoverlapping (inp,val inlen))
            [word_sub stackpointer (word sk),sk; stackpointer,16; ka,kl]
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; out; outlen; maxout; nonce; nlen; inp;
                               inlen] s /\
                  read (memory :> bytes64 stackpointer) s = ad /\
                  read (memory :> bytes64(word_add stackpointer (word 8))) s =
                  adlen /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  read (memory :> bytelist(nonce,val nlen)) s = n /\
                  read (memory :> bytelist(ad,val adlen)) s = d /\
                  read (memory :> bytelist(inp,val inlen)) s = p)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         ~(aeadv m' ctx = NONE) /\
                         aead_frame aeadv blkv cipv ko m {ctx} {} {} m' /\
                         (word_zx r:int32 = word 1
                          ==> aeadv m' ctx = SOME(a,k) /\
                              LENGTH(SEAL a k n d p) <= val maxout /\
                              read (memory :> bytes64 outlen) s =
                              word(LENGTH(SEAL a k n d p)) /\
                              read (memory :> bytelist
                                     (out,LENGTH(SEAL a k n d p))) s =
                              SEAL a k n d p))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(stackpointer,16);
                         memory :> bytes(ka,kl);
                         memory :> bytes(out,val maxout);
                         memory :> bytes(outlen,8)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_AEAD_CTX_open(ctx, out, outlen, maxout, nonce, nlen, in, inlen, ad,   *)
(* adlen), as EVP_AEAD_CTX_seal (for a context with an algorithm a, not 0),  *)
(* for the ciphertext c: on success (1) OPEN a k n d c is SOME p for the     *)
(* plaintext p, of at most maxout bytes, at out, with its length at outlen,  *)
(* and the context is unchanged.                                             *)
(* ------------------------------------------------------------------------- *)

let evp_aead_ctx_open_contract = new_definition
 `evp_aead_ctx_open_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
     (OPEN:num->byte list->byte list->byte list->byte list->
           (byte list)option) <=>
    !ctx out outlen maxout nonce nlen inp inlen ad adlen a k n d c m
     stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        aeadv m ctx = SOME(a,k) /\ ~(a = 0) /\
        ALL (nonoverlapping (out,val maxout))
            [word_sub stackpointer (word sk),sk; stackpointer,16; ka,kl;
             ea,el; outlen,8; nonce,val nlen; ad,val adlen] /\
        (out = inp \/ nonoverlapping (out,val maxout) (inp,val inlen)) /\
        ALL (nonoverlapping (outlen,8))
            [word_sub stackpointer (word sk),sk; stackpointer,16; ka,kl;
             ea,el; nonce,val nlen; ad,val adlen; inp,val inlen] /\
        ALL (nonoverlapping (nonce,val nlen))
            [word_sub stackpointer (word sk),sk; stackpointer,16; ka,kl] /\
        ALL (nonoverlapping (ad,val adlen))
            [word_sub stackpointer (word sk),sk; stackpointer,16; ka,kl] /\
        ALL (nonoverlapping (inp,val inlen))
            [word_sub stackpointer (word sk),sk; stackpointer,16; ka,kl]
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; out; outlen; maxout; nonce; nlen; inp;
                               inlen] s /\
                  read (memory :> bytes64 stackpointer) s = ad /\
                  read (memory :> bytes64(word_add stackpointer (word 8))) s =
                  adlen /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  read (memory :> bytelist(nonce,val nlen)) s = n /\
                  read (memory :> bytelist(ad,val adlen)) s = d /\
                  read (memory :> bytelist(inp,val inlen)) s = c)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         ~(aeadv m' ctx = NONE) /\
                         aead_frame aeadv blkv cipv ko m {ctx} {} {} m' /\
                         (word_zx r:int32 = word 1
                          ==> aeadv m' ctx = SOME(a,k) /\
                              ?p. OPEN a k n d c = SOME p /\
                                  LENGTH p <= val maxout /\
                                  read (memory :> bytes64 outlen) s =
                                  word(LENGTH p) /\
                                  read (memory :> bytelist(out,LENGTH p)) s =
                                  p))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(stackpointer,16);
                         memory :> bytes(ka,kl);
                         memory :> bytes(out,val maxout);
                         memory :> bytes(outlen,8)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_AEAD_CTX_cleanup(ctx), for a context: it has no algorithm.            *)
(* ------------------------------------------------------------------------- *)

let evp_aead_ctx_cleanup_contract = new_definition
 `evp_aead_ctx_cleanup_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option)
     (ko:num->K) <=>
    !ctx m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ~(aeadv m ctx = NONE)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       aeadv m' ctx = SOME(0,[]) /\
                       aead_frame aeadv blkv cipv ko m {ctx} {} {} m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_AEAD_CTX_free(ctx), for NULL (no change) or a context in a block of   *)
(* OPENSSL_malloc: the context and the block are gone.                       *)
(* ------------------------------------------------------------------------- *)

let evp_aead_ctx_free_contract = new_definition
 `evp_aead_ctx_free_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option)
     (ko:num->K) <=>
    !ctx m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (ctx = word 0 \/ ~(aeadv m ctx = NONE) /\ ~(blkv m ctx = NONE))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       (ctx = word 0
                        ==> aead_frame aeadv blkv cipv ko m {} {} {} m') /\
                       (~(ctx = word 0)
                        ==> aeadv m' ctx = NONE /\ blkv m' ctx = NONE /\
                            aead_frame aeadv blkv cipv ko m {ctx} {ctx} {}
                                       m'))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* OPENSSL_malloc(n): a new block r of n bytes, or NULL (which changes no    *)
(* object); the decoders may change only at r.                               *)
(* ------------------------------------------------------------------------- *)

let openssl_malloc_contract = new_definition
 `openssl_malloc_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option)
     (ko:num->K) <=>
    !n m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = n /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (r = word 0
                          ==> aead_frame aeadv blkv cipv ko m {} {} {} m') /\
                         (~(r = word 0)
                          ==> blkv m r = NONE /\ blkv m' r = SOME(val n) /\
                              aead_frame aeadv blkv cipv ko m {r} {r} {} m'))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* OPENSSL_free(p), for NULL (no change) or a block of OPENSSL_malloc: the   *)
(* block is gone (with whatever object it held).                             *)
(* ------------------------------------------------------------------------- *)

let openssl_free_aead_contract = new_definition
 `openssl_free_aead_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option)
     (ko:num->K) <=>
    !p m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (p = word 0 \/ ~(blkv m p = NONE))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = p /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       (p = word 0
                        ==> aead_frame aeadv blkv cipv ko m {} {} {} m') /\
                       (~(p = word 0)
                        ==> blkv m' p = NONE /\
                            aead_frame aeadv blkv cipv ko m {p} {p} {} m'))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_CIPHER_CTX_new(): a new cipher context r (with no cipher set), or     *)
(* NULL (which changes no object).                                           *)
(* ------------------------------------------------------------------------- *)

let evp_cipher_ctx_new_contract = new_definition
 `evp_cipher_ctx_new_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option)
     (ko:num->K) <=>
    !m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (r = word 0
                          ==> aead_frame aeadv blkv cipv ko m {} {} {} m') /\
                         (~(r = word 0)
                          ==> cipv m r = NONE /\ ~(cipv m' r = NONE) /\
                              aead_frame aeadv blkv cipv ko m {} {} {r} m'))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_CIPHER_CTX_free(ctx), for NULL (no change) or a cipher context: it is *)
(* gone.                                                                     *)
(* ------------------------------------------------------------------------- *)

let evp_cipher_ctx_free_contract = new_definition
 `evp_cipher_ctx_free_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option)
     (ko:num->K) <=>
    !ctx m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (ctx = word 0 \/ ~(cipv m ctx = NONE))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       (ctx = word 0
                        ==> aead_frame aeadv blkv cipv ko m {} {} {} m') /\
                       (~(ctx = word 0)
                        ==> cipv m' ctx = NONE /\
                            aead_frame aeadv blkv cipv ko m {} {} {ctx} m'))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;
