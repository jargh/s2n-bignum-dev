(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Abstract contracts for the functions of AWS-LC that s2n-tls calls for     *)
(* elliptic-curve key generation and key agreement, in the style of the      *)
(* digest contracts of crypto_contracts.ml: a contract states the behaviour  *)
(* of the function at an address f (which a caller reads from the GOT), in   *)
(* any state where the region (ea,el) holding its code and constant data has *)
(* the contents ev; the function uses up to sk bytes of stack below the      *)
(* stack pointer (16-byte aligned), and all of AWS-LC's own state is in one  *)
(* region (ka,kl) of memory, which the callers never write and which their   *)
(* own memory (stack, data, heap blocks) lies outside of.                    *)
(*                                                                           *)
(* The cryptography is abstract. A group (an elliptic curve) is named by the *)
(* number that AWS-LC uses for it (the libcrypto NID of s2n-tls's curves:    *)
(* 948 for X25519, 415, 715 and 716 for the NIST curves P-256, P-384 and     *)
(* P-521). A key pair of the group g is given by its private key k, a        *)
(* number, which key generation chooses nondeterministically (the contract   *)
(* of EVP_PKEY_keygen has an existential for it). The primitives are three   *)
(* parameters, about which nothing is assumed beyond being functions:        *)
(*                                                                           *)
(*  - pub g k, the encoding of the public key of the key pair (g,k) as TLS   *)
(*    sends it (the bytes that EVP_PKEY_get1_tls_encodedpoint gives);        *)
(*  - pt g b, the public key, as a byte list, that the encoding b denotes in *)
(*    the group g (EVP_PKEY_set1_tls_encodedpoint decodes it; different      *)
(*    encodings may denote the same key, so a key remembers pt g b, not b);  *)
(*  - dh g k p, the shared secret of the key pair (g,k) with the public key  *)
(*    p of a peer in the same group (what EVP_PKEY_derive writes).           *)
(*                                                                           *)
(* The objects of this group of functions are given by one decoder kv of     *)
(* the contents m of AWS-LC's region: kv m p is the object at the address p, *)
(* or NONE if there is none (and the address 0 is never one):                *)
(*                                                                           *)
(*  - Kex_pkey v: a key (EVP_PKEY) with the value v, which is                *)
(*    Evp_pkey_empty (a new key, of no type), Evp_pkey_params g (the group g *)
(*    and no key material), Evp_pkey_pair g k or Evp_pkey_public g p;        *)
(*  - Kex_ctx c: a context (EVP_PKEY_CTX), with c Evp_ctx_id id (made from   *)
(*    the key type id), Evp_ctx_gen g (an EC context with the curve g set    *)
(*    for parameter generation), Evp_ctx_key p (made for the key at p) or    *)
(*    Evp_ctx_peer p q (for the key at p, with the peer's key at q); the     *)
(*    operation that a context was initialized for is not recorded, since    *)
(*    the init functions change no value and the calls fail if it is wrong;  *)
(*  - Kex_ec_key n: an EC_KEY of which the caller holds n + 1 references     *)
(*    (from EVP_PKEY_get1_EC_KEY), NONE when it holds none;                  *)
(*  - Kex_buffer n: a buffer of n bytes that AWS-LC allocated for the caller *)
(*    (from EVP_PKEY_get1_tls_encodedpoint), to be freed with OPENSSL_free.  *)
(*                                                                           *)
(* ko m gives the abstract values of all of AWS-LC's other objects (of an    *)
(* arbitrary type: for example the digest contexts of crypto_contracts.ml),  *)
(* which these calls keep. A call changes kv only at the object that it      *)
(* creates, frees or works on (evp_kex_frame below), on failure as well as   *)
(* on success, and a new object is at an address where kv was NONE. Every    *)
(* call that can fail may fail (nondeterministically, with its error result  *)
(* and the bytes of the region changed arbitrarily), so the proofs of the    *)
(* callers cover their error paths; the contracts say only what the callers  *)
(* need to know after a failure (which objects still exist).                 *)
(*                                                                           *)
(* The contracts ask only for what AWS-LC does: it satisfies them with its   *)
(* own primitives and with decoders that read its objects (counting, for a   *)
(* key or an EC_KEY, the references that the caller holds, beyond those of   *)
(* the contexts and keys that use it, and taking for buffers the blocks of   *)
(* OPENSSL_malloc, which record their size, that no object of AWS-LC refers  *)
(* to). The decoder can be a function of the contents of the region          *)
(* (principle 6 of CRYPTO_CONTRACTS.md) because every abstract value here is *)
(* determined by the object's memory: a key holds its group and its private  *)
(* key or its point (whose canonical encoding is pt g b), a context its key  *)
(* type, curve and key pointers. Some cover only the cases that              *)
(* s2n-tls uses (no engines; contexts and keys in the states in which        *)
(* s2n-tls calls the functions). The derivation gives in addition that the   *)
(* length of a secret fits the 32-bit sizes of s2n-tls's blobs (secrets are  *)
(* at most 66 bytes long in the groups of TLS), and, for X25519, that a      *)
(* secret has 32 bytes and that a secret that it writes is not all zero      *)
(* (AWS-LC's check, which RFC 8446, 7.4.2 requires; see EVP_PKEY_derive      *)
(* below).                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/contracts.ml";;

(* ------------------------------------------------------------------------- *)
(* The abstract values.                                                      *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_val_INDUCT,evp_pkey_val_RECURSION = define_type
 "evp_pkey_val = Evp_pkey_empty
               | Evp_pkey_params num
               | Evp_pkey_pair num num
               | Evp_pkey_public num (byte list)";;

let evp_ctx_val_INDUCT,evp_ctx_val_RECURSION = define_type
 "evp_ctx_val = Evp_ctx_id num
              | Evp_ctx_gen num
              | Evp_ctx_key int64
              | Evp_ctx_peer int64 int64";;

let kex_obj_INDUCT,kex_obj_RECURSION = define_type
 "kex_obj = Kex_pkey evp_pkey_val
          | Kex_ctx evp_ctx_val
          | Kex_ec_key num
          | Kex_buffer num";;

let KEX_OBJ_DISTINCT = prove
 (`(!v c. ~(Kex_pkey v = Kex_ctx c)) /\ (!v n. ~(Kex_pkey v = Kex_ec_key n)) /\
   (!v n. ~(Kex_pkey v = Kex_buffer n)) /\
   (!c n. ~(Kex_ctx c = Kex_ec_key n)) /\
   (!c n. ~(Kex_ctx c = Kex_buffer n)) /\
   (!n n'. ~(Kex_ec_key n = Kex_buffer n'))`,
  REWRITE_TAC[distinctness "kex_obj"]);;

let KEX_OBJ_INJ = injectivity "kex_obj";;

let EVP_PKEY_VAL_DISTINCT = distinctness "evp_pkey_val";;

let EVP_PKEY_VAL_INJ = injectivity "evp_pkey_val";;

let EVP_CTX_VAL_DISTINCT = distinctness "evp_ctx_val";;

let EVP_CTX_VAL_INJ = injectivity "evp_ctx_val";;

(* ------------------------------------------------------------------------- *)
(* The change of the region from m to m' by a call that creates, frees or    *)
(* works on the object at p: the decoder is unchanged at all other nonzero   *)
(* addresses, and the other objects are unchanged. With p = word 0 nothing   *)
(* changes.                                                                  *)
(* ------------------------------------------------------------------------- *)

let evp_kex_frame = new_definition
 `evp_kex_frame (kv:num->int64->kex_obj option) (ko:num->K)
                (m:num) (p:int64) (m':num) <=>
    (!q. ~(q = word 0) /\ ~(q = p) ==> kv m' q = kv m q) /\ ko m' = ko m`;;

let EVP_KEX_FRAME_REFL = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m p.
        evp_kex_frame kv ko m p m`,
  REWRITE_TAC[evp_kex_frame]);;

let EVP_KEX_FRAME_TRANS = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m1 m2 m3 p.
        evp_kex_frame kv ko m1 p m2 /\ evp_kex_frame kv ko m2 p m3
        ==> evp_kex_frame kv ko m1 p m3`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let EVP_KEX_FRAME_NULL = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m p m'.
        evp_kex_frame kv ko m (word 0) m' ==> evp_kex_frame kv ko m p m'`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let EVP_KEX_FRAME_OTHER = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m p m' q.
        evp_kex_frame kv ko m p m' /\ ~(q = word 0) /\ ~(q = p)
        ==> kv m' q = kv m q`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

(*** A temporary object at c (none there before and after) does not count ***)

let EVP_KEX_FRAME_TEMP = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m1 m2 m3 c p.
        evp_kex_frame kv ko m1 c m2 /\ evp_kex_frame kv ko m2 p m3 /\
        kv m3 c = kv m1 c
        ==> evp_kex_frame kv ko m1 p m3`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_new(): a new key of no type, or NULL.                            *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_new_contract = new_definition
 `evp_pkey_new_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (kv:num->int64->kex_obj option) (ko:num->K) <=>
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
                         evp_kex_frame kv ko m r m' /\
                         (~(r = word 0)
                          ==> kv m r = NONE /\
                              kv m' r = SOME(Kex_pkey Evp_pkey_empty)))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_free(pkey), for a key or NULL: the key is gone.                  *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_free_contract = new_definition
 `evp_pkey_free_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (kv:num->int64->kex_obj option) (ko:num->K) <=>
    !pkey m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (pkey = word 0 \/ ?v. kv m pkey = SOME(Kex_pkey v))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = pkey /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_kex_frame kv ko m pkey m' /\
                       (~(pkey = word 0) ==> kv m' pkey = NONE))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_CTX_new_id(id, NULL): a new context for the key type id, or      *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_new_id_contract = new_definition
 `evp_pkey_ctx_new_id_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !id m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read W0 s = id /\ read X1 s = word 0 /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         evp_kex_frame kv ko m r m' /\
                         (~(r = word 0)
                          ==> kv m r = NONE /\
                              kv m' r = SOME(Kex_ctx(Evp_ctx_id(val id)))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_CTX_new(pkey, NULL), for a key: a new context for that key, or   *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_new_contract = new_definition
 `evp_pkey_ctx_new_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !pkey m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (?v. kv m pkey = SOME(Kex_pkey v))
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
                         evp_kex_frame kv ko m r m' /\
                         (~(r = word 0)
                          ==> kv m r = NONE /\
                              kv m' r = SOME(Kex_ctx(Evp_ctx_key pkey))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_CTX_free(ctx), for a context or NULL: the context is gone.       *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_free_contract = new_definition
 `evp_pkey_ctx_free_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !ctx m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (ctx = word 0 \/ ?c. kv m ctx = SOME(Kex_ctx c))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_kex_frame kv ko m ctx m' /\
                       (~(ctx = word 0) ==> kv m' ctx = NONE))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_keygen_init(ctx), EVP_PKEY_paramgen_init(ctx) and                *)
(* EVP_PKEY_derive_init(ctx), for a context: they set the operation of the   *)
(* context (which the abstract values do not record), with the int result 1  *)
(* on success, and change no abstract value.                                 *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_init_contract = new_definition
 `evp_pkey_ctx_init_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !ctx m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (?c. kv m ctx = SOME(Kex_ctx c))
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
                         evp_kex_frame kv ko m (word 0) m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_CTX_set_ec_paramgen_curve_nid(ctx, nid), for a context made from *)
(* a key type: on success (1) it is an EC context for the curve nid; it      *)
(* stays a context.                                                          *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_set_ec_paramgen_curve_nid_contract = new_definition
 `evp_pkey_ctx_set_ec_paramgen_curve_nid_contract (f:int64) (ea:int64)
     (el:num) (ev:num) (sk:num) (ka:int64) (kl:num)
     (kv:num->int64->kex_obj option) (ko:num->K) <=>
    !ctx id nid m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        kv m ctx = SOME(Kex_ctx(Evp_ctx_id id))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\ read W1 s = nid /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         evp_kex_frame kv ko m ctx m' /\
                         (?c. kv m' ctx = SOME(Kex_ctx c)) /\
                         (word_zx r:int32 = word 1
                          ==> kv m' ctx = SOME(Kex_ctx(Evp_ctx_gen(val nid)))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_paramgen(ctx, ppkey), for an EC context for the curve g, where   *)
(* the pointer q0 at ppkey is NULL or a key. If q0 is NULL, the pointer at   *)
(* ppkey becomes NULL or a new key, which on success (1) is one with the     *)
(* parameters of g. Otherwise the parameters of g are set in the key q0 on   *)
(* success; on failure the key is either still there or freed, with NULL     *)
(* at ppkey.                                                                 *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_paramgen_contract = new_definition
 `evp_pkey_paramgen_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !ctx ppkey g q0 m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (ppkey,8))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el] /\
        kv m ctx = SOME(Kex_ctx(Evp_ctx_gen g)) /\
        (q0 = word 0 \/ ?v. kv m q0 = SOME(Kex_pkey v))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; ppkey] s /\
                  read (memory :> bytes64 ppkey) s = q0 /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r q m'. read X0 s = r /\
                           read (memory :> bytes64 ppkey) s = q /\
                           read (memory :> bytes(ka,kl)) s = m' /\
                           (if q0 = word 0 then
                              evp_kex_frame kv ko m q m' /\
                              (~(q = word 0)
                               ==> kv m q = NONE /\
                                   ?v. kv m' q = SOME(Kex_pkey v)) /\
                              (word_zx r:int32 = word 1
                               ==> ~(q = word 0) /\
                                   kv m' q =
                                   SOME(Kex_pkey(Evp_pkey_params g)))
                            else
                              evp_kex_frame kv ko m q0 m' /\
                              (q = word 0 /\ kv m' q0 = NONE \/
                               q = q0 /\ ?v. kv m' q0 = SOME(Kex_pkey v)) /\
                              (word_zx r:int32 = word 1
                               ==> q = q0 /\
                                   kv m' q0 =
                                   SOME(Kex_pkey(Evp_pkey_params g)))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(ppkey,8)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_keygen(ctx, ppkey), for a context that generates keys of the     *)
(* group g (one made from the key type g, or for a key with the parameters   *)
(* of g) and NULL at ppkey: the pointer at ppkey becomes NULL or a new key,  *)
(* which on success (1) is a key pair of g, with a private key k chosen by   *)
(* the generator.                                                            *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_keygen_contract = new_definition
 `evp_pkey_keygen_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !ctx ppkey g m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (ppkey,8))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el] /\
        (kv m ctx = SOME(Kex_ctx(Evp_ctx_id g)) \/
         ?p. kv m ctx = SOME(Kex_ctx(Evp_ctx_key p)) /\
             kv m p = SOME(Kex_pkey(Evp_pkey_params g)))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; ppkey] s /\
                  read (memory :> bytes64 ppkey) s = word 0 /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r q m'. read X0 s = r /\
                           read (memory :> bytes64 ppkey) s = q /\
                           read (memory :> bytes(ka,kl)) s = m' /\
                           evp_kex_frame kv ko m q m' /\
                           (~(q = word 0)
                            ==> kv m q = NONE /\
                                ?v. kv m' q = SOME(Kex_pkey v)) /\
                           (word_zx r:int32 = word 1
                            ==> ~(q = word 0) /\
                                ?k. kv m' q =
                                    SOME(Kex_pkey(Evp_pkey_pair g k))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(ppkey,8)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_derive_set_peer(ctx, peer), for a context made for the key at p  *)
(* and a key at peer: on success (1) the context has the peer; it stays a    *)
(* context.                                                                  *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_derive_set_peer_contract = new_definition
 `evp_pkey_derive_set_peer_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !ctx peer p m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        kv m ctx = SOME(Kex_ctx(Evp_ctx_key p)) /\
        (?v. kv m peer = SOME(Kex_pkey v))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; peer] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         evp_kex_frame kv ko m ctx m' /\
                         (?c. kv m' ctx = SOME(Kex_ctx c)) /\
                         (word_zx r:int32 = word 1
                          ==> kv m' ctx = SOME(Kex_ctx(Evp_ctx_peer p peer))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_derive(ctx, out, outlen), for a context for the key pair (g,k)   *)
(* at p with the peer's public key pp (of the same group) at q: two cases,   *)
(* as s2n-tls calls it. With a NULL out it asks for the length: on success   *)
(* (1) the size at outlen becomes the length of the secret dh g k pp (which  *)
(* fits 32 bits, and is 32 for X25519, g = 948). With an out that is not     *)
(* NULL and that length at outlen, on success the secret is written at out   *)
(* and the size at outlen is its length, and for X25519 the secret is not    *)
(* all zero. No abstract value changes.                                      *)
(*                                                                           *)
(* RFC 8446, 7.4.2 requires the check for X25519 (RFC 7748, 6.1): AWS-LC's   *)
(* X25519 fails when its output is all zero, and EVP_PKEY_derive with it,    *)
(* so AWS-LC meets the contract with dh 948 k pp the X25519 function of the  *)
(* private key k and the 32 bytes pp (pt 948 keeps them). The output is all  *)
(* zero exactly for the peer values of small order (for any private key,     *)
(* whose clamped scalar is a multiple of 8): u = 0, 1, p - 1, p, p + 1 and   *)
(* the two points of order 8, each also with bit 255 set (which X25519       *)
(* ignores). A test of the AWS-LC build of the verified image (v5.15.0,      *)
(* aarch64, 2026-12-03) on the path that s2n-tls takes (EVP_PKEY_set_type,   *)
(* EVP_PKEY_set1_tls_encodedpoint, which takes any 32 bytes, then            *)
(* EVP_PKEY_derive for the length and with that length) found that the       *)
(* derivation fails for each of these 14 values with each of four new key    *)
(* pairs (the length is 32 for all of them), and gives a nonzero secret of   *)
(* 32 bytes for valid peer values.                                           *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_derive_contract = new_definition
 `evp_pkey_derive_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) (dh:num->num->byte list->byte list) <=>
    (!ctx outlen n p q g k pp m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (outlen,8))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el] /\
        kv m ctx = SOME(Kex_ctx(Evp_ctx_peer p q)) /\
        kv m p = SOME(Kex_pkey(Evp_pkey_pair g k)) /\
        kv m q = SOME(Kex_pkey(Evp_pkey_public g pp))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; word 0; outlen] s /\
                  read (memory :> bytes64 outlen) s = n /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         evp_kex_frame kv ko m (word 0) m' /\
                         (word_zx r:int32 = word 1
                          ==> LENGTH(dh g k pp) < 2 EXP 32 /\
                              (g = 948 ==> LENGTH(dh g k pp) = 32) /\
                              read (memory :> bytes64 outlen) s =
                              word(LENGTH(dh g k pp))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(outlen,8)])) /\
    (!ctx out outlen p q g k pp m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (outlen,8))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el] /\
        ALL (nonoverlapping (out,LENGTH(dh g k pp)))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el; outlen,8] /\
        ~(out = word 0) /\
        kv m ctx = SOME(Kex_ctx(Evp_ctx_peer p q)) /\
        kv m p = SOME(Kex_pkey(Evp_pkey_pair g k)) /\
        kv m q = SOME(Kex_pkey(Evp_pkey_public g pp))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; out; outlen] s /\
                  read (memory :> bytes64 outlen) s =
                  word(LENGTH(dh g k pp)) /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         evp_kex_frame kv ko m (word 0) m' /\
                         (word_zx r:int32 = word 1
                          ==> read (memory :> bytes64 outlen) s =
                              word(LENGTH(dh g k pp)) /\
                              read (memory :> bytelist
                                     (out,LENGTH(dh g k pp))) s =
                              dh g k pp /\
                              (g = 948
                               ==> ~ALL (\b:byte. b = word 0) (dh g k pp))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(out,LENGTH(dh g k pp));
                         memory :> bytes(outlen,8)]))`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_get1_EC_KEY(pkey), for a key: NULL, or an EC_KEY of which the    *)
(* caller holds one more reference (n + 1 after the call, n before).         *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_get1_ec_key_contract = new_definition
 `evp_pkey_get1_ec_key_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !pkey m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (?v. kv m pkey = SOME(Kex_pkey v))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = pkey /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         evp_kex_frame kv ko m r m' /\
                         (~(r = word 0)
                          ==> ?n. kv m' r = SOME(Kex_ec_key n) /\
                                  kv m r = (if n = 0 then NONE
                                            else SOME(Kex_ec_key(n - 1)))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EC_KEY_check_key(key) and EC_KEY_check_fips(key), for an EC_KEY that the  *)
(* caller holds: an int result (1 if the key passes the check), and no       *)
(* change of any abstract value.                                             *)
(* ------------------------------------------------------------------------- *)

let ec_key_check_contract = new_definition
 `ec_key_check_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !key n m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        kv m key = SOME(Kex_ec_key n)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = key /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         evp_kex_frame kv ko m (word 0) m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EC_KEY_free(key), for NULL or an EC_KEY that the caller holds: it holds   *)
(* one reference fewer.                                                      *)
(* ------------------------------------------------------------------------- *)

let ec_key_free_contract = new_definition
 `ec_key_free_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !key m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (key = word 0 \/ ?n. kv m key = SOME(Kex_ec_key n))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = key /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_kex_frame kv ko m key m' /\
                       (!n. ~(key = word 0) /\ kv m key = SOME(Kex_ec_key n)
                            ==> kv m' key =
                                (if n = 0 then NONE
                                 else SOME(Kex_ec_key(n - 1)))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_get1_tls_encodedpoint(pkey, pbuf), for a key pair (g,k) and NULL *)
(* at pbuf: the pointer b at pbuf becomes NULL or a new buffer, and the      *)
(* result len (a size_t) is 0 on failure; otherwise b is a buffer of len     *)
(* bytes in AWS-LC's region, holding the encoding pub g k of the public key, *)
(* whose length is len.                                                      *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_get1_tls_encodedpoint_contract = new_definition
 `evp_pkey_get1_tls_encodedpoint_contract (f:int64) (ea:int64) (el:num)
     (ev:num) (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) (pub:num->num->byte list) <=>
    !pkey pbuf g k m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (pbuf,8))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el] /\
        kv m pkey = SOME(Kex_pkey(Evp_pkey_pair g k))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [pkey; pbuf] s /\
                  read (memory :> bytes64 pbuf) s = word 0 /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?len b m'. read X0 s = len /\
                             read (memory :> bytes64 pbuf) s = b /\
                             read (memory :> bytes(ka,kl)) s = m' /\
                             evp_kex_frame kv ko m b m' /\
                             (~(b = word 0)
                              ==> kv m b = NONE /\
                                  ?n. kv m' b = SOME(Kex_buffer n)) /\
                             (~(len = word 0)
                              ==> ~(b = word 0) /\
                                  kv m' b = SOME(Kex_buffer(val len)) /\
                                  contained (b,val len) (ka,kl) /\
                                  LENGTH(pub g k) = val len /\
                                  read (memory :> bytelist(b,val len)) s =
                                  pub g k))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(pbuf,8)])`;;

(* ------------------------------------------------------------------------- *)
(* OPENSSL_free(b), for NULL or a buffer that AWS-LC allocated for the       *)
(* caller: the buffer is gone.                                               *)
(* ------------------------------------------------------------------------- *)

let openssl_free_contract = new_definition
 `openssl_free_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !b m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (b = word 0 \/ ?n. kv m b = SOME(Kex_buffer n))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = b /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_kex_frame kv ko m b m' /\
                       (~(b = word 0) ==> kv m' b = NONE))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_set_type(pkey, ty), for a key of no type: on success (1) it is   *)
(* a key of the type (as a group with no key material); otherwise it is      *)
(* still of no type.                                                         *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_set_type_contract = new_definition
 `evp_pkey_set_type_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !pkey ty m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        kv m pkey = SOME(Kex_pkey Evp_pkey_empty)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = pkey /\ read W1 s = ty /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         evp_kex_frame kv ko m pkey m' /\
                         kv m' pkey =
                         SOME(Kex_pkey(if word_zx r:int32 = word 1
                                       then Evp_pkey_params(val ty)
                                       else Evp_pkey_empty)))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_set1_tls_encodedpoint(pkey, inp, len), for a key of no type or   *)
(* with the parameters of a group g, and the len bytes bs at inp: on success *)
(* (1) the key had the parameters of some g and is now the public key        *)
(* pt g bs of g; it stays a key.                                             *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_set1_tls_encodedpoint_contract = new_definition
 `evp_pkey_set1_tls_encodedpoint_contract (f:int64) (ea:int64) (el:num)
     (ev:num) (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) (pt:num->byte list->byte list) <=>
    !pkey inp len bs m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (kv m pkey = SOME(Kex_pkey Evp_pkey_empty) \/
         ?g. kv m pkey = SOME(Kex_pkey(Evp_pkey_params g)))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [pkey; inp; len] s /\
                  read (memory :> bytelist(inp,val len)) s = bs /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         evp_kex_frame kv ko m pkey m' /\
                         (?v. kv m' pkey = SOME(Kex_pkey v)) /\
                         (word_zx r:int32 = word 1
                          ==> ?g. kv m pkey =
                                  SOME(Kex_pkey(Evp_pkey_params g)) /\
                                  kv m' pkey =
                                  SOME(Kex_pkey(Evp_pkey_public g (pt g bs)))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;
