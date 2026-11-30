(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Abstract contracts for the functions of AWS-LC that s2n-tls calls for the *)
(* encapsulation of a key encapsulation mechanism (KEM), in the style of the *)
(* key agreement contracts of crypto_kex_contracts.ml, whose decoder kv of   *)
(* AWS-LC's objects, decoder ko of the other objects and frame evp_kex_frame *)
(* they use: a contract states the behaviour of the function at an address f *)
(* (which a caller reads from the GOT), in any state where the region        *)
(* (ea,el) holding its code and constant data has the contents ev; the       *)
(* function uses up to sk bytes of stack below the stack pointer (16-byte    *)
(* aligned), and all of AWS-LC's own state is in one region (ka,kl) of       *)
(* memory, which the callers never write.                                    *)
(*                                                                           *)
(* A KEM is named by the number that AWS-LC uses for it (the libcrypto NID   *)
(* of the struct s2n_kem). A public key of the KEM g is a key (EVP_PKEY)     *)
(* whose abstract value is Evp_pkey_public g pk, with pk the bytes of the    *)
(* raw public key (which the key holds, so that the decoder can be a         *)
(* function of the region's contents); a context for it is made by           *)
(* EVP_PKEY_CTX_new, with the contract of crypto_kex_contracts.ml. The       *)
(* primitives are two parameters, about which nothing is assumed beyond      *)
(* being functions:                                                          *)
(*                                                                           *)
(*  - kct g pk x, the ciphertext of an encapsulation for the public key pk   *)
(*    of the KEM g with the randomness x;                                    *)
(*  - kss g pk x, the shared secret of that encapsulation.                   *)
(*                                                                           *)
(* The randomness x is a number that the encapsulation chooses               *)
(* nondeterministically (the contract of EVP_PKEY_encapsulate has an         *)
(* existential for it, principle 5 of CRYPTO_CONTRACTS.md): a real KEM is a  *)
(* deterministic function of the public key and its random coins (for        *)
(* ML-KEM, the 32 bytes of the message m), which x encodes. Every call that  *)
(* can fail may fail (nondeterministically, with its error result and the    *)
(* bytes of the region and of the outputs changed arbitrarily), so that the  *)
(* proofs of the callers cover their error paths. The lengths that the       *)
(* encapsulation gives back are those of the ciphertext and the secret,      *)
(* which fit the buffers of the caller (AWS-LC fails if they do not).        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_kem_new_raw_public_key(nid, in, len): a new public key of the    *)
(* KEM nid with the len bytes bs at in as its raw public key, or NULL (also  *)
(* when nid is not a KEM or len is not the length of its public keys).       *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_kem_new_raw_public_key_contract = new_definition
 `evp_pkey_kem_new_raw_public_key_contract (f:int64) (ea:int64) (el:num)
     (ev:num) (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !nid inp len bs m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read W0 s = nid /\ read X1 s = inp /\ read X2 s = len /\
                  read (memory :> bytelist(inp,val len)) s = bs /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         evp_kex_frame kv ko m r m' /\
                         (~(r = word 0)
                          ==> kv m r = NONE /\
                              kv m' r =
                              SOME(Kex_pkey(Evp_pkey_public (val nid) bs))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_encapsulate(ctx, ct, ctlen, ss, sslen), for a context made for   *)
(* the public key pk of the KEM g at p, buffers ct and ss (not NULL) of the  *)
(* sizes cl and sl that the 64-bit numbers at ctlen and sslen give: on       *)
(* success (1), for some randomness x, the ciphertext kct g pk x and the     *)
(* secret kss g pk x fit the buffers and are written at ct and ss, and their *)
(* lengths at ctlen and sslen. No abstract value changes.                    *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_encapsulate_contract = new_definition
 `evp_pkey_encapsulate_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) (kct:num->byte list->num->byte list)
     (kss:num->byte list->num->byte list) <=>
    !ctx ct ctlen ss sslen cl sl p g pk m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (ctlen,8))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el] /\
        ALL (nonoverlapping (sslen,8))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el; ctlen,8] /\
        ALL (nonoverlapping (ct,val cl))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el; ctlen,8;
             sslen,8] /\
        ALL (nonoverlapping (ss,val sl))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el; ctlen,8;
             sslen,8; ct,val cl] /\
        ~(ct = word 0) /\ ~(ss = word 0) /\
        kv m ctx = SOME(Kex_ctx(Evp_ctx_key p)) /\
        kv m p = SOME(Kex_pkey(Evp_pkey_public g pk))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; ct; ctlen; ss; sslen] s /\
                  read (memory :> bytes64 ctlen) s = cl /\
                  read (memory :> bytes64 sslen) s = sl /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         evp_kex_frame kv ko m (word 0) m' /\
                         (word_zx r:int32 = word 1
                          ==> ?x. LENGTH(kct g pk x) <= val cl /\
                                  LENGTH(kss g pk x) <= val sl /\
                                  read (memory :> bytes64 ctlen) s =
                                  word(LENGTH(kct g pk x)) /\
                                  read (memory :> bytes64 sslen) s =
                                  word(LENGTH(kss g pk x)) /\
                                  read (memory :> bytelist
                                         (ct,LENGTH(kct g pk x))) s =
                                  kct g pk x /\
                                  read (memory :> bytelist
                                         (ss,LENGTH(kss g pk x))) s =
                                  kss g pk x))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(ct,val cl);
                         memory :> bytes(ss,val sl);
                         memory :> bytes(ctlen,8);
                         memory :> bytes(sslen,8)])`;;
