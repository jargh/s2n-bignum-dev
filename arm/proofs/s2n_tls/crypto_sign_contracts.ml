(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Abstract contracts for the functions of AWS-LC with which s2n-tls signs:  *)
(* the size of a key (EVP_PKEY_size), the pkey contexts for signing          *)
(* (EVP_PKEY_CTX_new and EVP_PKEY_CTX_free, EVP_PKEY_sign_init and the       *)
(* settings EVP_PKEY_CTX_set_signature_md, EVP_PKEY_CTX_set_rsa_padding and  *)
(* EVP_PKEY_CTX_set_rsa_pss_saltlen), signing a digest (EVP_PKEY_sign), and  *)
(* signing the digest of a digest context (EVP_MD_CTX_set_pkey_ctx and       *)
(* EVP_DigestSignFinal). This is the signing group of the design of the      *)
(* digest group in crypto_contracts.ml, in its style: a contract states the  *)
(* behaviour of the function at an address f (which a caller reads from the  *)
(* GOT) in any state where the region (ea,el) holding its code and constant  *)
(* data has the contents ev; the function uses up to sk bytes of stack below *)
(* the stack pointer (16-byte aligned), and all of AWS-LC's own state is in  *)
(* one region (ka,kl), which the callers never write.                        *)
(*                                                                           *)
(* The cryptography is abstract. A key is a number k (an encoding of the     *)
(* private key, of any type), and the primitives are parameters about which  *)
(* nothing is assumed beyond being functions:                                *)
(*                                                                           *)
(*  - SIGN v d r, the signature of the input d (the digest to sign) by a     *)
(*    context with the value v, when the random choices of the signer are r  *)
(*    (principle 5 of CRYPTO_CONTRACTS.md): a signing call gives SIGN v d r  *)
(*    for SOME r, an existential of its contract, so that the randomized     *)
(*    schemes (RSA-PSS, ECDSA, ML-DSA) are nondeterministic; for a           *)
(*    deterministic scheme (RSA PKCS#1 v1.5) SIGN ignores r;                 *)
(*  - ksz k, the int that EVP_PKEY_size gives for the key k (the largest     *)
(*    size of its signatures);                                               *)
(*  - dps k, the RSA padding mode and PSS salt length (two ints) that a new  *)
(*    pkey context for the key k has.                                        *)
(*                                                                           *)
(* The value of a pkey context is Evp_sign_ctx k md pad salt: its key k, the *)
(* digest algorithm md of its signatures (as s2n-tls numbers them, see       *)
(* crypto_contracts.ml: the object mds md for md from 1 to 8, and 0 for      *)
(* none), its RSA padding mode pad and its PSS salt length salt; the         *)
(* signature that it makes is a function of this value, the input and the    *)
(* random choices, whatever the type of its key (for an EC or ML-DSA key the *)
(* padding and the salt length stay those of dps k, since the settings fail  *)
(* for such keys).                                                           *)
(*                                                                           *)
(* The abstract values of AWS-LC's objects are given by decoders of the      *)
(* contents m of the region (ka,kl), functions where the value is in the     *)
(* object's memory (principle 6):                                            *)
(*                                                                           *)
(*  - pkv m p is SOME k for a key (EVP_PKEY) at p with the key k, and NONE   *)
(*    if there is none;                                                      *)
(*  - scv m p is SOME v for a pkey context (EVP_PKEY_CTX) at p with the      *)
(*    value v, and NONE if there is none;                                    *)
(*  - mpc m p is the pkey context that EVP_MD_CTX_set_pkey_ctx attached to   *)
(*    the digest context at p (NULL if none), which EVP_DigestSignFinal      *)
(*    uses; only these two contracts mention it;                             *)
(*  - mdr m p a bs is the relation of the digest contexts of                 *)
(*    crypto_contracts.ml;                                                   *)
(*  - ko m gives the abstract values of all of AWS-LC's other objects (not   *)
(*    mpc), which these calls keep. A caller that uses the digest group too  *)
(*    instantiates the ko of crypto_contracts.ml with (pkv m, scv m, ko m).  *)
(*                                                                           *)
(* A call changes pkv nowhere, scv only at the pkey context it creates,      *)
(* frees or works on, and the relations only at the digest context it works  *)
(* on (evp_sign_frame below), on failure as well as on success; a failed     *)
(* call leaves the objects it works on objects of the same kind, with        *)
(* unknown values, so that the callers' error paths, which free them, can be *)
(* verified. Every call that can fail may fail (nondeterministically, with   *)
(* its error result), so nothing is assumed about failure-freedom. A new     *)
(* pkey context is at an address where there was no object; a NULL result   *)
(* is allowed. The contracts cover the cases that s2n-tls uses: contexts for *)
(* signing made from a key without an engine, the digest algorithms 1 to 8  *)
(* as signature digests and 1 to 7 for EVP_DigestSignFinal, and outputs      *)
(* that are not NULL.                                                        *)
(*                                                                           *)
(* A real AWS-LC satisfies the contracts with its own SIGN, ksz and dps (r   *)
(* encoding the output of its random generator) and these decoders: pkv m p  *)
(* = SOME k for an EVP_PKEY at p with the key k that has references besides  *)
(* those of pkey contexts (so that making and freeing a context, which takes *)
(* and drops a reference, changes no key); scv m p = SOME(Evp_sign_ctx k md  *)
(* pad salt) for an EVP_PKEY_CTX at p that no digest context owns (s2n-tls   *)
(* never calls EVP_DigestSignInit, so a context attached with                *)
(* EVP_MD_CTX_set_pkey_ctx stays one and a freed owned one changes nothing), *)
(* with its key k, the inverse under mds of its signature digest, its        *)
(* padding mode and its salt length (those of dps k for other key types),    *)
(* and with the other settings (such as the MGF1 digest) at their defaults,  *)
(* which s2n-tls does not change; mpc m p = the pkey context pointer of the  *)
(* digest context at p. Signing does not change the value of a context, and  *)
(* EVP_DigestSignFinal signs the digest of a copy of the digest context with *)
(* EVP_PKEY_sign, whose output fits the space it was given; it fails for     *)
(* keys that sign only messages (ML-DSA).                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;

(* ------------------------------------------------------------------------- *)
(* The value of a pkey context: its key, the digest algorithm of its         *)
(* signatures, its RSA padding mode and its PSS salt length.                 *)
(* ------------------------------------------------------------------------- *)

let evp_sign_ctx_INDUCT,evp_sign_ctx_RECURSION = define_type
 "evp_sign_ctx = Evp_sign_ctx num num int32 int32";;

let EVP_SIGN_CTX_INJ = injectivity "evp_sign_ctx";;

(* ------------------------------------------------------------------------- *)
(* The change of the region from m to m' by a call that creates, frees or    *)
(* works on the pkey context at p and works on the digest context at q (word *)
(* 0 for none): no key changes, every other pkey context keeps its value,    *)
(* every other digest context keeps all its relations, and the other objects *)
(* are unchanged.                                                            *)
(* ------------------------------------------------------------------------- *)

let evp_sign_frame = new_definition
 `evp_sign_frame (pkv:num->int64->num option)
                 (scv:num->int64->evp_sign_ctx option)
                 (mdr:num->int64->num->byte list->bool) (ko:num->K)
                 (m:num) (p:int64) (q:int64) (m':num) <=>
    pkv m' = pkv m /\
    (!x. ~(x = word 0) /\ ~(x = p) ==> scv m' x = scv m x) /\
    (!x a bs. ~(x = word 0) /\ ~(x = q) /\ mdr m x a bs ==> mdr m' x a bs) /\
    ko m' = ko m`;;

let EVP_SIGN_FRAME_REFL = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m p q.
        evp_sign_frame pkv scv mdr ko m p q m`,
  REWRITE_TAC[evp_sign_frame] THEN MESON_TAC[]);;

let EVP_SIGN_FRAME_TRANS = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m1 m2 m3 p q.
        evp_sign_frame pkv scv mdr ko m1 p q m2 /\
        evp_sign_frame pkv scv mdr ko m2 p q m3
        ==> evp_sign_frame pkv scv mdr ko m1 p q m3`,
  REWRITE_TAC[evp_sign_frame] THEN MESON_TAC[]);;

let EVP_SIGN_FRAME_MONO = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m m' p q p' q'.
        evp_sign_frame pkv scv mdr ko m p q m' /\
        (p = word 0 \/ p = p') /\ (q = word 0 \/ q = q')
        ==> evp_sign_frame pkv scv mdr ko m p' q' m'`,
  REWRITE_TAC[evp_sign_frame] THEN MESON_TAC[]);;

(* A pkey context made and freed within the change leaves no trace.          *)

let EVP_SIGN_FRAME_TEMP = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m m' p q.
        evp_sign_frame pkv scv mdr ko m p q m' /\
        scv m p = NONE /\ scv m' p = NONE
        ==> evp_sign_frame pkv scv mdr ko m (word 0) q m'`,
  REWRITE_TAC[evp_sign_frame] THEN MESON_TAC[]);;

(* The change by a call of the digest group, whose other objects (its ko)    *)
(* are the keys, the pkey contexts and the other objects of this group.      *)

let EVP_SIGN_FRAME_OF_MD_CTX_FRAME = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m m' q.
        evp_md_ctx_frame mdr (\m. pkv m,scv m,ko m) m q m'
        ==> evp_sign_frame pkv scv mdr ko m (word 0) q m'`,
  REWRITE_TAC[evp_md_ctx_frame; evp_sign_frame; PAIR_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_size(pkey), for a key k: the int ksz k (in w0); no memory but    *)
(* the stack changes.                                                        *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_size_contract = new_definition
 `evp_pkey_size_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (pkv:num->int64->num option) (ksz:num->int32) <=>
    !pkey k m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        pkv m pkey = SOME k
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = pkey /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  word_zx(read X0 s):int32 = ksz k)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE
               [memory :> bytes(word_sub stackpointer (word sk),sk)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_CTX_new(pkey, NULL), for a key k: a new pkey context r for k, at *)
(* an address where there was no object, with no signature digest and the   *)
(* padding and salt length dps k, or NULL.                                   *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_new_sign_contract = new_definition
 `evp_pkey_ctx_new_sign_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (pkv:num->int64->num option)
     (scv:num->int64->evp_sign_ctx option)
     (mdr:num->int64->num->byte list->bool) (ko:num->K)
     (dps:num->int32#int32) <=>
    !pkey k m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        pkv m pkey = SOME k
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [pkey; word 0] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (~(r = word 0)
                          ==> pkv m r = NONE /\ scv m r = NONE /\
                              (!a bs. ~mdr m r a bs) /\
                              scv m' r =
                              SOME(Evp_sign_ctx k 0 (FST(dps k))
                                                (SND(dps k)))) /\
                         evp_sign_frame pkv scv mdr ko m r (word 0) m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_CTX_free(ctx), for a pkey context or NULL: the context is gone.  *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_free_sign_contract = new_definition
 `evp_pkey_ctx_free_sign_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (pkv:num->int64->num option)
     (scv:num->int64->evp_sign_ctx option)
     (mdr:num->int64->num->byte list->bool) (ko:num->K) <=>
    !ctx m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (ctx = word 0 \/ ?v. scv m ctx = SOME v)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       (~(ctx = word 0) ==> scv m' ctx = NONE) /\
                       evp_sign_frame pkv scv mdr ko m ctx (word 0) m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_sign_init(ctx), for a pkey context with the value v: on success  *)
(* (the int result 1) it keeps v; in any case it is still a context.         *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_sign_init_contract = new_definition
 `evp_pkey_sign_init_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (pkv:num->int64->num option)
     (scv:num->int64->evp_sign_ctx option)
     (mdr:num->int64->num->byte list->bool) (ko:num->K) <=>
    !ctx v m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        scv m ctx = SOME v
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (word_zx r:int32 = word 1 ==> scv m' ctx = SOME v) /\
                         (?v'. scv m' ctx = SOME v') /\
                         evp_sign_frame pkv scv mdr ko m ctx (word 0) m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_CTX_set_signature_md(ctx, mds a), for a pkey context and one of  *)
(* the digest algorithms a from 1 to 8: on success (1) the signature digest  *)
(* of the context is a; in any case it is still a context.                   *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_set_signature_md_contract = new_definition
 `evp_pkey_ctx_set_signature_md_contract (f:int64) (ea:int64) (el:num)
     (ev:num) (sk:num) (ka:int64) (kl:num) (pkv:num->int64->num option)
     (scv:num->int64->evp_sign_ctx option)
     (mdr:num->int64->num->byte list->bool) (ko:num->K)
     (mds:num->int64) <=>
    !ctx k md pad salt a m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        scv m ctx = SOME(Evp_sign_ctx k md pad salt) /\ 1 <= a /\ a <= 8
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; mds a] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (word_zx r:int32 = word 1
                          ==> scv m' ctx = SOME(Evp_sign_ctx k a pad salt)) /\
                         (?v'. scv m' ctx = SOME v') /\
                         evp_sign_frame pkv scv mdr ko m ctx (word 0) m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_CTX_set_rsa_padding(ctx, pad'), for a pkey context and an int    *)
(* pad' (in w1): on success (1) the padding mode of the context is pad'; in  *)
(* any case it is still a context.                                           *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_set_rsa_padding_contract = new_definition
 `evp_pkey_ctx_set_rsa_padding_contract (f:int64) (ea:int64) (el:num)
     (ev:num) (sk:num) (ka:int64) (kl:num) (pkv:num->int64->num option)
     (scv:num->int64->evp_sign_ctx option)
     (mdr:num->int64->num->byte list->bool) (ko:num->K) <=>
    !ctx k md pad salt pad' m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        scv m ctx = SOME(Evp_sign_ctx k md pad salt)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\ read W1 s = pad' /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (word_zx r:int32 = word 1
                          ==> scv m' ctx =
                              SOME(Evp_sign_ctx k md pad' salt)) /\
                         (?v'. scv m' ctx = SOME v') /\
                         evp_sign_frame pkv scv mdr ko m ctx (word 0) m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_CTX_set_rsa_pss_saltlen(ctx, salt'), for a pkey context and an   *)
(* int salt' (in w1): on success (1) the salt length of the context is       *)
(* salt'; in any case it is still a context.                                 *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_set_rsa_pss_saltlen_contract = new_definition
 `evp_pkey_ctx_set_rsa_pss_saltlen_contract (f:int64) (ea:int64) (el:num)
     (ev:num) (sk:num) (ka:int64) (kl:num) (pkv:num->int64->num option)
     (scv:num->int64->evp_sign_ctx option)
     (mdr:num->int64->num->byte list->bool) (ko:num->K) <=>
    !ctx k md pad salt salt' m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        scv m ctx = SOME(Evp_sign_ctx k md pad salt)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\ read W1 s = salt' /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (word_zx r:int32 = word 1
                          ==> scv m' ctx =
                              SOME(Evp_sign_ctx k md pad salt')) /\
                         (?v'. scv m' ctx = SOME v') /\
                         evp_sign_frame pkv scv mdr ko m ctx (word 0) m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_sign(ctx, sig, siglen, tbs, tbslen), for a pkey context with the *)
(* value v, the tbslen bytes d at tbs and the size_t sl at siglen, the space *)
(* at sig (not NULL): on success (1) the signature SIGN v d r, for some      *)
(* random choices r, fits the sl bytes, is written at sig, and its length is *)
(* the size_t at siglen; the context keeps v. In any case it is still a      *)
(* context.                                                                  *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_sign_contract = new_definition
 `evp_pkey_sign_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (pkv:num->int64->num option)
     (scv:num->int64->evp_sign_ctx option)
     (mdr:num->int64->num->byte list->bool) (ko:num->K)
     (SIGN:evp_sign_ctx->byte list->num->byte list) <=>
    !ctx v sig siglen sl tbs tbslen d m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (sig,val sl))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el; siglen,8] /\
        ALL (nonoverlapping (siglen,8))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el] /\
        ALL (nonoverlapping (tbs,val tbslen))
            [word_sub stackpointer (word sk),sk; ka,kl] /\
        ~(sig = word 0) /\ ~(siglen = word 0) /\
        scv m ctx = SOME v
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; sig; siglen; tbs; tbslen] s /\
                  read (memory :> bytes64 siglen) s = sl /\
                  read (memory :> bytelist(tbs,val tbslen)) s = d /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (word_zx r:int32 = word 1
                          ==> ?rnd. LENGTH(SIGN v d rnd) <= val sl /\
                                    read (memory :> bytes64 siglen) s =
                                    word(LENGTH(SIGN v d rnd)) /\
                                    read (memory :> bytelist
                                           (sig,LENGTH(SIGN v d rnd))) s =
                                    SIGN v d rnd /\
                                    scv m' ctx = SOME v) /\
                         (?v'. scv m' ctx = SOME v') /\
                         evp_sign_frame pkv scv mdr ko m ctx (word 0) m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(sig,val sl);
                         memory :> bytes(siglen,8)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_MD_CTX_set_pkey_ctx(mdctx, pctx), for a digest context and a pkey     *)
(* context or NULL: pctx is the one attached to mdctx (mpc); the digest      *)
(* context keeps its relations and the pkey contexts their values.           *)
(* ------------------------------------------------------------------------- *)

let evp_md_ctx_set_pkey_ctx_contract = new_definition
 `evp_md_ctx_set_pkey_ctx_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (pkv:num->int64->num option)
     (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
     (mdr:num->int64->num->byte list->bool) (ko:num->K) <=>
    !mdctx pctx m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        mdr m mdctx 0 [] /\ (pctx = word 0 \/ ?v. scv m pctx = SOME v)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [mdctx; pctx] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mpc m' mdctx = pctx /\
                       (!a bs. mdr m mdctx a bs ==> mdr m' mdctx a bs) /\
                       evp_sign_frame pkv scv mdr ko m (word 0) mdctx m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_DigestSignFinal(mdctx, sig, siglen), for a digest context consistent  *)
(* with the bytes bs under one of the algorithms a from 1 to 7, with the     *)
(* pkey context pctx of value v attached, the size_t sl at siglen and the    *)
(* space at sig (not NULL): on success (1) the signature SIGN v (H a bs) r   *)
(* of the digest, for some random choices r, fits the sl bytes, is written   *)
(* at sig, and its length is the size_t at siglen. In any case both contexts *)
(* are still contexts.                                                       *)
(* ------------------------------------------------------------------------- *)

let evp_digestsignfinal_contract = new_definition
 `evp_digestsignfinal_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (pkv:num->int64->num option)
     (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
     (mdr:num->int64->num->byte list->bool) (ko:num->K)
     (H:num->byte list->byte list)
     (SIGN:evp_sign_ctx->byte list->num->byte list) <=>
    !mdctx pctx v sig siglen sl a bs m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (sig,val sl))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el; siglen,8] /\
        ALL (nonoverlapping (siglen,8))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el] /\
        ~(sig = word 0) /\ ~(siglen = word 0) /\
        mdr m mdctx a bs /\ 1 <= a /\ a <= 7 /\
        mpc m mdctx = pctx /\ scv m pctx = SOME v
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [mdctx; sig; siglen] s /\
                  read (memory :> bytes64 siglen) s = sl /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (word_zx r:int32 = word 1
                          ==> ?rnd. LENGTH(SIGN v (H a bs) rnd) <= val sl /\
                                    read (memory :> bytes64 siglen) s =
                                    word(LENGTH(SIGN v (H a bs) rnd)) /\
                                    read (memory :> bytelist
                                           (sig,LENGTH(SIGN v (H a bs) rnd)))
                                         s =
                                    SIGN v (H a bs) rnd) /\
                         mdr m' mdctx 0 [] /\ (?v'. scv m' pctx = SOME v') /\
                         evp_sign_frame pkv scv mdr ko m pctx mdctx m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(sig,val sl);
                         memory :> bytes(siglen,8)])`;;
