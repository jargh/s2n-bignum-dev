(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contracts of AWS-LC for the decoding of a point of a key share with   *)
(* the verdict of the library: what s2n_ecc_evp_parse_params_point needs to  *)
(* return 0 exactly when the point is valid (ptv), and to have the key that  *)
(* the point denotes then.                                                   *)
(*                                                                           *)
(* WHY. The contracts of crypto_kex_contracts.ml let every call fail, so the *)
(* theorem of the decoder, and with it that of the key share callback, can   *)
(* say only that the library accepted or rejected a point nondeterministi-   *)
(* cally. The verdict contract of the environment (s2n_ptv_contract of       *)
(* toplevel_env.ml) is a second contract for the same function: two          *)
(* contracts for one call cannot be used together (each is an ensures about  *)
(* the run of the call, and there is no first-return argument that makes the *)
(* two runs the same), and it says nothing about the key that results. A     *)
(* proof that needs both the verdict and the value of the key at one call    *)
(* (the key share callback: the client curve kept is the fold with the       *)
(* verdicts, and the key is the public key of the share kept) needs ONE      *)
(* contract with both. The decoder also calls six other functions of AWS-LC  *)
(* before the point is set (the creation of the key, its type, the context   *)
(* for the parameters of an EC curve), each of which may fail by its generic *)
(* contract, and the decoder then returns -1 whether or not the point is     *)
(* valid: the exact verdict needs that they do not fail (H-NOFAIL of the    *)
(* verdict contract: no failure of the library for a resource reason).       *)
(*                                                                           *)
(* WHAT THE FILE DEFINES, for the window sk of stack:                        *)
(*  - evp_pkey_set1_tls_encodedpoint_vc_contract: for a key that has the     *)
(*    parameters of the group g and a point of the size ssz g (ssz: the size *)
(*    of an uncompressed point, a parameter: tls_nid_share_size of the       *)
(*    environment), ONE contract with the post of the generic one and the    *)
(*    verdict: the result is 1 exactly when ptv g bs;                        *)
(*  - the contracts of the other six functions (the creation of a key, its   *)
(*    type for X25519, the context for the key type EC, its initialization   *)
(*    for parameter generation, the curve of the context, the generation of  *)
(*    the parameters) at the arguments that the decoder uses, with the       *)
(*    post of the generic ones and the success;                              *)
(*  - s2n_lib_vc: the seven contracts of the imports, the bundle that the    *)
(*    environment must have for the exact verdict.                           *)
(* Each contract is a strengthening of the generic one of                    *)
(* crypto_kex_contracts.ml for the same call and frame: extra preconditions  *)
(* on the arguments that the decoder uses (the NID, the size of the point)   *)
(* and a postcondition that implies the generic one's, so a library that     *)
(* meets it meets what the generic contract says at those arguments. The     *)
(* only added behaviour is that the seven calls do not fail (H-NOFAIL) and   *)
(* that the result of the point is the verdict ptv.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_new(): a new key of no type (no allocation failure).             *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_new_vc_contract = new_definition
 `evp_pkey_new_vc_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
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
                         ~(r = word 0) /\
                         kv m r = NONE /\
                         kv m' r = SOME(Kex_pkey Evp_pkey_empty))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_set_type(pkey, 948) (X25519), for a key of no type: it succeeds  *)
(* and the key has the parameters of the group 948.                          *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_set_type_vc_contract = new_definition
 `evp_pkey_set_type_vc_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !pkey ty m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        kv m pkey = SOME(Kex_pkey Evp_pkey_empty) /\
        val(ty:int32) = 948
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
                         word_zx r:int32 = word 1 /\
                         kv m' pkey = SOME(Kex_pkey(Evp_pkey_params(val ty))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_CTX_new_id(408, NULL) (the key type EC): a new context.          *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_new_id_vc_contract = new_definition
 `evp_pkey_ctx_new_id_vc_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !id m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        val(id:int32) = 408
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
                         ~(r = word 0) /\
                         kv m r = NONE /\
                         kv m' r = SOME(Kex_ctx(Evp_ctx_id(val id))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_paramgen_init(ctx), for a context made for the key type EC: the  *)
(* result is 1 and no object changes.                                        *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_init_vc_contract = new_definition
 `evp_pkey_ctx_init_vc_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !ctx m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        kv m ctx = SOME(Kex_ctx(Evp_ctx_id 408))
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
                         evp_kex_frame kv ko m (word 0) m' /\
                         word_zx r:int32 = word 1)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_CTX_set_ec_paramgen_curve_nid(ctx, nid), for a context made for  *)
(* the key type EC and one of the NIDs of the NIST curves (415, 715, 716):   *)
(* the result is 1 and it is an EC context for the curve nid.                *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_ctx_set_ec_paramgen_curve_nid_vc_contract = new_definition
 `evp_pkey_ctx_set_ec_paramgen_curve_nid_vc_contract (f:int64) (ea:int64)
     (el:num) (ev:num) (sk:num) (ka:int64) (kl:num)
     (kv:num->int64->kex_obj option) (ko:num->K) <=>
    !ctx nid m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        kv m ctx = SOME(Kex_ctx(Evp_ctx_id 408)) /\
        (val(nid:int32) = 415 \/ val nid = 715 \/ val nid = 716)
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
                         word_zx r:int32 = word 1 /\
                         kv m' ctx = SOME(Kex_ctx(Evp_ctx_gen(val nid))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_paramgen(ctx, ppkey), for an EC context for the curve g of the   *)
(* NIST curves and a NULL pointer at ppkey: the result is 1 and the pointer  *)
(* becomes a new key with the parameters of g.                               *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_paramgen_vc_contract = new_definition
 `evp_pkey_paramgen_vc_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) <=>
    !ctx ppkey g m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (ppkey,8))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el] /\
        kv m ctx = SOME(Kex_ctx(Evp_ctx_gen g)) /\
        (g = 415 \/ g = 715 \/ g = 716)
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
                           ~(q = word 0) /\
                           kv m q = NONE /\
                           word_zx r:int32 = word 1 /\
                           kv m' q = SOME(Kex_pkey(Evp_pkey_params g)))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(ppkey,8)])`;;

(* ------------------------------------------------------------------------- *)
(* EVP_PKEY_set1_tls_encodedpoint(pkey, inp, len), for a key with the        *)
(* parameters of the group g and the len = ssz g bytes bs at inp (a point of *)
(* the size of the group): the result is 1 exactly when the point is valid   *)
(* (ptv g bs), and then the key is the public key pt g bs; in every case it  *)
(* stays a key and no other object changes. The generic contract's post and  *)
(* the verdict of the library in ONE ensures.                                *)
(* ------------------------------------------------------------------------- *)

let evp_pkey_set1_tls_encodedpoint_vc_contract = new_definition
 `evp_pkey_set1_tls_encodedpoint_vc_contract (f:int64) (ea:int64) (el:num)
     (ev:num) (sk:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ko:num->K) (pt:num->byte list->byte list)
     (ptv:num->byte list->bool) (ssz:num->num) <=>
    !pkey inp len bs m g stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        kv m pkey = SOME(Kex_pkey(Evp_pkey_params g)) /\
        val(len:int64) = ssz g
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
                         (word_zx r:int32 = word 1 <=> ptv g bs) /\
                         (word_zx r:int32 = word 1
                          ==> kv m' pkey =
                              SOME(Kex_pkey(Evp_pkey_public g (pt g bs)))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* The bundle: the seven contracts of the imports of the decoder, at the     *)
(* window sk (the environment takes 3072 for the key share callback).        *)
(* ------------------------------------------------------------------------- *)

let s2n_lib_vc = new_definition
 `s2n_lib_vc (imp:string->int64) (ea:int64) (el:num) (ev:num) (sk:num)
    (ka:int64) (kl:num) (kv:num->int64->kex_obj option) (kko:num->K)
    (pt:num->byte list->byte list) (ptv:num->byte list->bool)
    (ssz:num->num) <=>
    evp_pkey_new_vc_contract (imp "EVP_PKEY_new") ea el ev sk ka kl kv kko /\
    evp_pkey_set_type_vc_contract (imp "EVP_PKEY_set_type") ea el ev sk ka
      kl kv kko /\
    evp_pkey_set1_tls_encodedpoint_vc_contract
      (imp "EVP_PKEY_set1_tls_encodedpoint") ea el ev sk ka kl kv kko pt ptv
      ssz /\
    evp_pkey_ctx_new_id_vc_contract (imp "EVP_PKEY_CTX_new_id") ea el ev sk
      ka kl kv kko /\
    evp_pkey_ctx_init_vc_contract (imp "EVP_PKEY_paramgen_init") ea el ev sk
      ka kl kv kko /\
    evp_pkey_ctx_set_ec_paramgen_curve_nid_vc_contract
      (imp "EVP_PKEY_CTX_set_ec_paramgen_curve_nid") ea el ev sk ka kl kv
      kko /\
    evp_pkey_paramgen_vc_contract (imp "EVP_PKEY_paramgen") ea el ev sk ka
      kl kv kko`;;
