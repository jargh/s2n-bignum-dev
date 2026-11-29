(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Abstract contracts for the functions of AWS-LC, the libcrypto that        *)
(* s2n-tls is linked against, which s2n-tls calls through its PLT and GOT.   *)
(* As for the C library in contracts.ml, the code of AWS-LC is not part of   *)
(* the image, so its behaviour is assumed: a contract states the behaviour   *)
(* of the function at an address f (which a caller reads from the GOT), in   *)
(* any state where the region (ea,el) holding its code and constant data has *)
(* the contents ev. Unlike the C library functions, these functions use up   *)
(* to sk bytes of stack below the stack pointer (16-byte aligned), and they  *)
(* have state that persists from one call to the next.                       *)
(*                                                                           *)
(* The cryptography itself is abstract: the primitives are parameters of the *)
(* contracts, about which nothing is assumed beyond being functions, so that *)
(* the theorems that use the contracts hold for any implementation of the    *)
(* interface, and a full specification of a primitive can replace its        *)
(* abstraction later. For the digests (the first part, below) they are the   *)
(* hash H a m of the message m (a byte list) by the algorithm a, and its     *)
(* length HL a, which the contracts give as LENGTH(H a m) = HL a. Algorithms *)
(* are numbered as s2n-tls's s2n_hash_algorithm: 1 MD5, 2 SHA-1, 3 SHA-224,  *)
(* 4 SHA-256, 5 SHA-384, 6 SHA-512, 7 MD5_SHA1 and 8 SHAKE256_64 (the XOF    *)
(* SHAKE256 with 64 bytes of output), with 0 (S2N_HASH_NONE) for no          *)
(* algorithm. The addresses of AWS-LC's objects for the algorithms (the      *)
(* static EVP_MD objects) are a parameter mds as well: mds a for the         *)
(* algorithm a, as the functions that return them give it (evp_md_contract). *)
(*                                                                           *)
(* All of AWS-LC's own state is in one region (ka,kl) of memory: the objects *)
(* that it allocates (such as digest contexts) lie in it, the callers never  *)
(* write it, and the callers' own memory (their stack, data and heap blocks) *)
(* is outside it. The abstract values of AWS-LC's objects are given by       *)
(* decoders of the contents m of the region. A digest context holds a finite *)
(* state, which is the same for some different messages, so its decoder is a *)
(* relation (principle 6 of CRYPTO_CONTRACTS.md): mdr m p a bs says that the *)
(* context at p is consistent with having absorbed the bytes bs with the     *)
(* algorithm a (from 1 to 8), and mdr m p 0 [] (no algorithm, no bytes), the *)
(* initial relation, says only that there is a context at p; where there is  *)
(* no context, no relation holds. ko m gives the abstract values of all of   *)
(* AWS-LC's other objects (of an arbitrary type, so that the decoders of     *)
(* other kinds of objects can be added by later contracts); the digest       *)
(* functions keep it. A call that works on a context keeps all the relations *)
(* of every other context (evp_md_ctx_frame below). A new context is at an   *)
(* address where no relation held before and has the initial relation; a     *)
(* NULL result is allowed. A call that can fail may always fail              *)
(* (nondeterministically, with its error result, and with the context it     *)
(* works on and any output changed arbitrarily, except that the context is   *)
(* still a context, while every other context keeps its relations and the    *)
(* other objects are unchanged, as in a real AWS-LC, where a failed call     *)
(* leaves its context allocated), so the proofs of the callers cover their   *)
(* error paths and nothing is assumed about failure-freedom, and callers can *)
(* still free the context after a failure. The contracts ask only for what   *)
(* any implementation of the interface does, and some cover only the cases   *)
(* that s2n-tls uses: the size and EVP_DigestFinal_ex only for the           *)
(* algorithms 1 to 7, EVP_DigestFinalXOF only for 8 and EVP_DigestInit_ex    *)
(* with no engine.                                                           *)
(*                                                                           *)
(* A real AWS-LC satisfies the contracts with its own H, HL and mds and this *)
(* relation: mdr m p a bs holds exactly when there is a context at p in m    *)
(* and either (a,bs) is (0,[]) or the context has the algorithm a and its    *)
(* state is the state reached from the initial state of a by absorbing bs.   *)
(* Absorbing bytes d then reaches the state of APPEND bs d for every such    *)
(* bs, a copy has the state of its source, the other contexts keep their     *)
(* states, and H a is the real hash, whose digest is a function of the       *)
(* state, so that the digest a final call writes is H a bs for every bs the  *)
(* state is consistent with.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/contracts.ml";;

(* ------------------------------------------------------------------------- *)
(* The change of the region from m to m' by a call that works on the digest  *)
(* context at p: every other context keeps all its relations, and the other  *)
(* objects are unchanged.                                                    *)
(* ------------------------------------------------------------------------- *)

let evp_md_ctx_frame = new_definition
 `evp_md_ctx_frame (mdr:num->int64->num->byte list->bool) (ko:num->K)
                   (m:num) (p:int64) (m':num) <=>
    (!q a bs. ~(q = p) /\ mdr m q a bs ==> mdr m' q a bs) /\ ko m' = ko m`;;

let EVP_MD_CTX_FRAME_REFL = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m p.
        evp_md_ctx_frame mdr ko m p m`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let EVP_MD_CTX_FRAME_TRANS = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m1 m2 m3 p.
        evp_md_ctx_frame mdr ko m1 p m2 /\ evp_md_ctx_frame mdr ko m2 p m3
        ==> evp_md_ctx_frame mdr ko m1 p m3`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let EVP_MD_CTX_FRAME_OTHER = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m p m' q a bs.
        evp_md_ctx_frame mdr ko m p m' /\ ~(q = p) /\ mdr m q a bs
        ==> mdr m' q a bs`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* EVP_MD_CTX_new(): a new digest context r, at an address where no relation *)
(* held, with the initial relation (no algorithm is set, so it cannot absorb *)
(* bytes), or NULL.                                                          *)
(* ------------------------------------------------------------------------- *)

let evp_md_ctx_new_contract = new_definition
 `evp_md_ctx_new_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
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
                         (~(r = word 0)
                          ==> (!a bs. ~mdr m r a bs) /\ mdr m' r 0 []) /\
                         evp_md_ctx_frame mdr ko m r m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_MD_CTX_free(ctx), for a context or NULL: the context is gone (no      *)
(* relation holds there).                                                    *)
(* ------------------------------------------------------------------------- *)

let evp_md_ctx_free_contract = new_definition
 `evp_md_ctx_free_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
     (ko:num->K) <=>
    !ctx m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (ctx = word 0 \/ mdr m ctx 0 [])
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       (~(ctx = word 0) ==> !a bs. ~mdr m' ctx a bs) /\
                       evp_md_ctx_frame mdr ko m ctx m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_MD_CTX_reset(ctx), for a context: it has the initial relation         *)
(* afterwards (in AWS-LC no algorithm is set), whether it succeeds (the int  *)
(* result 1) or not.                                                         *)
(* ------------------------------------------------------------------------- *)

let evp_md_ctx_reset_contract = new_definition
 `evp_md_ctx_reset_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
     (ko:num->K) <=>
    !ctx m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        mdr m ctx 0 []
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
                         mdr m' ctx 0 [] /\
                         evp_md_ctx_frame mdr ko m ctx m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_MD_CTX_copy_ex(out, src), for two different contexts: on success the  *)
(* context out has every relation that src has; in any case out is still a   *)
(* context.                                                                  *)
(* ------------------------------------------------------------------------- *)

let evp_md_ctx_copy_ex_contract = new_definition
 `evp_md_ctx_copy_ex_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
     (ko:num->K) <=>
    !out src m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        mdr m out 0 [] /\ mdr m src 0 [] /\ ~(out = src)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [out; src] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (word_zx r:int32 = word 1
                          ==> !a bs. mdr m src a bs ==> mdr m' out a bs) /\
                         mdr m' out 0 [] /\
                         evp_md_ctx_frame mdr ko m out m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_MD_CTX_md(ctx), for a context consistent with some bytes under an     *)
(* algorithm a: the object mds a of the algorithm; no memory but the stack   *)
(* changes.                                                                  *)
(* ------------------------------------------------------------------------- *)

let evp_md_ctx_md_contract = new_definition
 `evp_md_ctx_md_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
     (mds:num->int64) <=>
    !ctx a bs m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        mdr m ctx a bs /\ 1 <= a /\ a <= 8
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  read X0 s = mds a)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE
               [memory :> bytes(word_sub stackpointer (word sk),sk)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_MD_CTX_size(ctx), for a context consistent with some bytes under one  *)
(* of the algorithms a from 1 to 7: the length HL a of its digests (a        *)
(* size_t); no memory but the stack changes.                                 *)
(* ------------------------------------------------------------------------- *)

let evp_md_ctx_size_contract = new_definition
 `evp_md_ctx_size_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
     (HL:num->num) <=>
    !ctx a bs m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        mdr m ctx a bs /\ 1 <= a /\ a <= 7
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  val(read X0 s) = HL a)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE
               [memory :> bytes(word_sub stackpointer (word sk),sk)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_DigestInit_ex(ctx, type, NULL), for a context and the object type of  *)
(* the algorithm a (from 1 to 8): on success (1) the context is consistent   *)
(* with having absorbed no bytes under a; in any case it is still a context. *)
(* ------------------------------------------------------------------------- *)

let evp_digestinit_ex_contract = new_definition
 `evp_digestinit_ex_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
     (ko:num->K) (mds:num->int64) <=>
    !ctx a m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        mdr m ctx 0 [] /\ 1 <= a /\ a <= 8
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; mds a; word 0] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (word_zx r:int32 = word 1
                          ==> mdr m' ctx a []) /\
                         mdr m' ctx 0 [] /\
                         evp_md_ctx_frame mdr ko m ctx m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_DigestUpdate(ctx, data, len), for a context consistent with the bytes *)
(* bs under an algorithm a and the len bytes d at data: on success (1) it is *)
(* consistent with APPEND bs d; in any case it is still a context.           *)
(* ------------------------------------------------------------------------- *)

let evp_digestupdate_contract = new_definition
 `evp_digestupdate_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
     (ko:num->K) <=>
    !ctx data len a bs d m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        nonoverlapping (data,val len) (ka,kl) /\
        nonoverlapping (data,val len) (word_sub stackpointer (word sk),sk) /\
        mdr m ctx a bs /\ 1 <= a /\ a <= 8
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; data; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  read (memory :> bytelist(data,val len)) s = d)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (word_zx r:int32 = word 1
                          ==> mdr m' ctx a (APPEND bs d)) /\
                         mdr m' ctx 0 [] /\
                         evp_md_ctx_frame mdr ko m ctx m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_DigestFinal_ex(ctx, out, sz), for a context consistent with the bytes *)
(* bs under one of the algorithms a from 1 to 7 and a non-NULL sz: on        *)
(* success (1) the HL a bytes at out are the digest H a bs, the 32-bit       *)
(* unsigned at sz is HL a; in any case the context is still a context (it    *)
(* cannot absorb bytes in AWS-LC after a final call, so the contract says    *)
(* nothing more about it).                                                   *)
(* ------------------------------------------------------------------------- *)

let evp_digestfinal_ex_contract = new_definition
 `evp_digestfinal_ex_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
     (ko:num->K) (H:num->byte list->byte list) (HL:num->num) <=>
    !ctx out sz a bs m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (out,HL a))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el; sz,4] /\
        ALL (nonoverlapping (sz,4))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el] /\
        ~(sz = word 0) /\
        mdr m ctx a bs /\ 1 <= a /\ a <= 7
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; out; sz] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (word_zx r:int32 = word 1
                          ==> LENGTH(H a bs) = HL a /\
                              read (memory :> bytelist(out,HL a)) s =
                              H a bs /\
                              read (memory :> bytes32 sz) s = word(HL a)) /\
                         mdr m' ctx 0 [] /\
                         evp_md_ctx_frame mdr ko m ctx m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(out,HL a);
                         memory :> bytes(sz,4)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_DigestFinalXOF(ctx, out, len), for a context consistent with the      *)
(* bytes bs under the algorithm 8 (SHAKE256_64): on success (1) len bytes of *)
(* output are written at out, which are the digest H 8 bs if len is its      *)
(* length HL 8; in any case the context is still a context.                  *)
(* ------------------------------------------------------------------------- *)

let evp_digestfinalxof_contract = new_definition
 `evp_digestfinalxof_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
     (ko:num->K) (H:num->byte list->byte list) (HL:num->num) <=>
    !ctx out len bs m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (out,val len))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el] /\
        mdr m ctx 8 bs
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [ctx; out; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (word_zx r:int32 = word 1
                          ==> (val len = HL 8
                               ==> LENGTH(H 8 bs) = HL 8 /\
                                   read (memory :> bytelist(out,val len)) s =
                                   H 8 bs)) /\
                         mdr m' ctx 0 [] /\
                         evp_md_ctx_frame mdr ko m ctx m')
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(out,val len)])`;;

(* ------------------------------------------------------------------------- *)
(* The functions that return the object of an algorithm (EVP_md5,            *)
(* EVP_sha256, ...): the result md, with all the relations of every context  *)
(* kept and the other objects unchanged (they may initialize the object in   *)
(* AWS-LC's region on their first call).                                     *)
(* ------------------------------------------------------------------------- *)

let evp_md_contract = new_definition
 `evp_md_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
     (ko:num->K) (md:int64) <=>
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
                  read X0 s = md /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       (!q a bs. mdr m q a bs ==> mdr m' q a bs) /\
                       ko m' = ko m)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;
