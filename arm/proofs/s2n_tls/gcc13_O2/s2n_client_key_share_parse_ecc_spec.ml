(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_key_share_parse_ecc(key_share, curve, ecc_params) in the       *)
(* image: the decoding of the elliptic-curve key_exchange of a key share     *)
(* (RFC 8446, 4.2.8.2) for the curve at curve, the struct                    *)
(* s2n_ecc_named_curve (whose libcrypto nid is the 32-bit nid at offset 4    *)
(* and whose share size, the length of the encoded point, is the byte cs at  *)
(* offset 16), from the struct s2n_stuffer at key_share (data pointer data,  *)
(* read and write cursors rc and wc, as in s2n_stuffer_raw_read_spec.ml)     *)
(* into the struct s2n_ecc_evp_params at ecc_params (16 bytes: the curve     *)
(* negotiated_curve at 0 and the AWS-LC key evp_pkey at 8).                  *)
(*                                                                           *)
(* For a NULL curve the error S2N_ERR_NULL is reported and the result is -1. *)
(* Otherwise the function reads the cs bytes b of the point with             *)
(* s2n_ecc_evp_read_params_point into a blob of its frame (the read cursor   *)
(* advances by cs), stores curve as negotiated_curve and parses the point    *)
(* into the key with s2n_ecc_evp_parse_params_point. If that succeeds, the   *)
(* result is 0 and the key is a new key of AWS-LC whose value is the public  *)
(* key pt (val nid) b of the group val nid. If it fails (AWS-LC may reject   *)
(* the point or fail, nondeterministically), negotiated_curve becomes NULL,  *)
(* the key that the parse may have left is freed with                        *)
(* s2n_ecc_evp_params_free (the key pointer becomes NULL), and the result is *)
(* that of the free (0), so that a point that the library rejects is not an  *)
(* error: the caller sees a NULL negotiated_curve, and no object of AWS-LC   *)
(* has changed. In both cases the other objects of AWS-LC keep their values  *)
(* (evp_kex_frame at the key pk left in ecc_params, NULL for a rejection).   *)
(*                                                                           *)
(* The callees are given by the contracts of                                 *)
(* s2n_client_key_share_callees_spec.ml (hypotheses of the statement), with  *)
(* 2048 bytes of stack for the parse and 2032 for the free (2000 for AWS-LC  *)
(* in both); s2n_client_key_share_parse_ecc_proof.ml also derives the        *)
(* version (..._PARSE_ECC_CALLEES_...) whose hypotheses are those of the     *)
(* theorems of the callees: the contracts of the AWS-LC functions with 2000  *)
(* bytes of stack. AWS-LC's state is the region (ka,kl) with the decoder kv  *)
(* of crypto_kex_contracts.ml.                                               *)
(*                                                                           *)
(* The statement assumes that key_share and ecc_params are not NULL, that    *)
(* the key of ecc_params is NULL on entry (as for the new parameters of its  *)
(* callers), that cs bytes are left before the write cursor of the stuffer,  *)
(* that its data pointer and the address of the point (data + rc) are not    *)
(* NULL, and that the stack does not wrap around the end of the address      *)
(* space (the blob of the point in the frame is then not NULL). It uses 80   *)
(* bytes of stack for its frame and 2048 more for its callees.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_key_share_parse_ecc"; "s2n_ecc_evp_read_params_point";
   "s2n_ecc_evp_parse_params_point"; "s2n_ecc_evp_params_free";
   "got_EVP_PKEY_new"; "got_EVP_PKEY_set_type";
   "got_EVP_PKEY_set1_tls_encodedpoint"; "got_EVP_PKEY_CTX_new_id";
   "got_EVP_PKEY_paramgen_init";
   "got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid"; "got_EVP_PKEY_paramgen";
   "got_EVP_PKEY_CTX_free"; "got_EVP_PKEY_free";
   "libs2n_data"; "libs2n_data_size"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!key_share curve ecc_params data rc wc cs nid b m pc returnaddress
   stackpointer tga pnf stf s1f cnf pif scf pgf cff pff tlsb ea el ev ka kl
   (kv:num->int64->kex_obj option) (ko:num->K) pt.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 2128 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_ks_read_point_contract_gcc13_O2 pc tga tlsb ea el ev /\
     s2n_ks_parse_point_contract_gcc13_O2 pc 2048 tga pnf stf s1f cnf pif
      scf pgf cff tlsb ea el ev ka kl kv ko pt /\
     s2n_ks_params_free_contract_gcc13_O2 pc 2032 pff ea el ev ka kl kv ko /\
     ~(key_share = word 0) /\ ~(ecc_params = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 2128),2128))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; key_share,40;
          ecc_params,16] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; key_share,40; ecc_params,16] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; key_share,40; ecc_params,16] /\
     ALL (nonoverlapping (key_share,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ecc_params,16] /\
     ALL (nonoverlapping (ecc_params,16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(curve = word 0)
      ==> val rc + val cs <= val wc /\ ~(data = word 0) /\
          ~(word_add data (word(val rc)) = word 0) /\
          ALL (nonoverlapping (curve,32))
           [word_sub stackpointer (word 2128),2128; tlsb,libs2n_tls_size;
            ka,kl; key_share,40; ecc_params,16] /\
          ALL (nonoverlapping (word_add data (word(val rc)),val cs))
           [word_sub stackpointer (word 2128),2128; tlsb,libs2n_tls_size;
            ka,kl; key_share,40; ecc_params,16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_key_share_parse_ecc) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = key_share /\ read X1 s = curve /\
               read X2 s = ecc_params /\
               (~(curve = word 0)
                ==> read (memory :> bytes32(word_add curve (word 4))) s =
                    nid /\
                    read (memory :> bytes8(word_add curve (word 16))) s =
                    cs) /\
               read (memory :> bytes64 key_share) s = data /\
               read (memory :> bytes32(word_add key_share (word 24))) s = rc /\
               read (memory :> bytes32(word_add key_share (word 28))) s = wc /\
               read (memory :> bytelist(word_add data (word(val rc)),val cs))
                    s = b /\
               read (memory :> bytes64(word_add ecc_params (word 8))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_new))) s =
               pnf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_set_type))) s =
               stf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_set1_tls_encodedpoint))) s =
               s1f /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new_id))) s =
               cnf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_paramgen_init))) s = pif /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid)))
                    s = scf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_paramgen))) s =
               pgf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if curve = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add key_share (word 24))) s =
                  word(val rc + val cs) /\
                  ?pk m'. read (memory :> bytes64
                                 (word_add ecc_params (word 8))) s = pk /\
                          read (memory :> bytes(ka,kl)) s = m' /\
                          evp_kex_frame kv ko m pk m' /\
                          (if pk = word 0
                           then read (memory :> bytes64 ecc_params) s = word 0
                           else read (memory :> bytes64 ecc_params) s =
                                curve /\
                                kv m pk = NONE /\
                                kv m' pk =
                                SOME(Kex_pkey(Evp_pkey_public (val nid)
                                                (pt (val nid) b))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 2128),2128);
                      memory :> bytes(word_add key_share (word 24),4);
                      memory :> bytes(word_add key_share (word 36),1);
                      memory :> bytes(ecc_params,16);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The version on the theorems of the callees: the statement with the three *)
(* contracts replaced by the hypotheses of the lemmas of                     *)
(* s2n_client_key_share_callees_proof.ml that give them, the contracts of    *)
(* the AWS-LC functions with 2000 bytes of stack (the reading of the point  *)
(* needs only the contract of __tls_get_addr). s2n_cks_replace_hyps stmt r   *)
(* replaces each conjunct c of the hypothesis of stmt by the list assoc c r, *)
(* keeping only the first copy of a conjunct that occurs more than once.     *)
(* ------------------------------------------------------------------------- *)

let s2n_cks_replace_hyps stmt r =
  let vs,bod = strip_forall stmt in
  let ant,con = dest_imp bod in
  let cjs = itlist (fun c acc -> (try assoc c r with Failure _ -> [c]) @ acc)
             (conjuncts ant) [] in
  let rec dedup l =
    match l with [] -> [] | h::t -> h :: dedup (filter (fun x -> x <> h) t) in
  let stmt' = list_mk_forall(vs,mk_imp(list_mk_conj(dedup cjs),con)) in
  if subset (frees stmt') (frees stmt) then stmt'
  else failwith "s2n_cks_replace_hyps: new free variables";;

let s2n_cks_evp_parse_hyps =
  [`evp_pkey_new_contract pnf ea el ev 2000 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_set_type_contract stf ea el ev 2000 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_set1_tls_encodedpoint_contract s1f ea el ev 2000 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K) pt`;
   `evp_pkey_ctx_new_id_contract cnf ea el ev 2000 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_ctx_init_contract pif ea el ev 2000 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_ctx_set_ec_paramgen_curve_nid_contract scf ea el ev 2000 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_paramgen_contract pgf ea el ev 2000 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_ctx_free_contract cff ea el ev 2000 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`];;

let s2n_cks_evp_free_hyps =
  [`evp_pkey_free_contract pff ea el ev 2000 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`];;

let s2n_cks_parse_ecc_contracts =
  [`s2n_ks_read_point_contract_gcc13_O2 pc tga tlsb ea el ev`,[];
   `s2n_ks_parse_point_contract_gcc13_O2 pc 2048 tga pnf stf s1f cnf pif
     scf pgf cff tlsb ea el ev ka kl (kv:num->int64->kex_obj option)
     (ko:num->K) pt`,s2n_cks_evp_parse_hyps;
   `s2n_ks_params_free_contract_gcc13_O2 pc 2032 pff ea el ev ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`,s2n_cks_evp_free_hyps];;

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_cks_replace_hyps
   S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   s2n_cks_parse_ecc_contracts;;

let s2n_cks_nhyps t = length(conjuncts(lhand(snd(strip_forall t))));;

let () = assert
  (s2n_cks_nhyps
    S2N_CLIENT_KEY_SHARE_PARSE_ECC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
   s2n_cks_nhyps
    S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT + 6);;

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_KEY_SHARE_PARSE_ECC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
