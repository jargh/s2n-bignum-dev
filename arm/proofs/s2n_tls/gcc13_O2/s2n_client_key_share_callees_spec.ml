(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Corrected contracts for the callees of the key_share functions of         *)
(* s2n_client_key_share_parse_ecc_spec.ml and s2n_client_key_share_recv_     *)
(* spec.ml, which state their callees' behaviour as contract hypotheses.     *)
(* Those contracts cannot be discharged from the proved theorems of the      *)
(* callees, because they are false in some states:                           *)
(*                                                                           *)
(*  - s2n_client_key_share_read_point_contract_gcc13_O2 does not keep the    *)
(*    stuffer apart from the code (s2n_stuffer_raw_read writes it) and       *)
(*    claims success when data + rc wraps around to 0, where                 *)
(*    s2n_ecc_evp_read_params_point fails with S2N_ERR_NULL;                 *)
(*  - s2n_client_key_share_parse_point_contract_gcc13_O2 and                 *)
(*    s2n_client_key_share_kem_recv_contract_gcc13_O2 make the result a      *)
(*    function (pv, kv) of the curve or KEM and the bytes; but the result    *)
(*    also depends on the state: on the GOT entries of the functions that    *)
(*    the callees call (AWS-LC's, or malloc), which the contracts do not     *)
(*    fix, on the allocator's state and on AWS-LC's failures, which          *)
(*    CRYPTO_CONTRACTS.md (principle 4) makes nondeterministic; and          *)
(*    s2n_ecc_evp_parse_params_point gives -1 for a NULL data pointer or a   *)
(*    size other than the share size whatever pv says (in this build         *)
(*    s2n_kem_recv_public_key does not call the library at all: it copies    *)
(*    the key into a new block of the allocator);                            *)
(*  - s2n_client_key_share_params_free_contract_gcc13_O2 and                 *)
(*    s2n_client_key_share_kem_free_contract_gcc13_O2 ask nothing of the     *)
(*    key and the blobs that they free, but EVP_PKEY_free and s2n_free only  *)
(*    have contracts for NULL or live objects (and s2n_free fails for a      *)
(*    blob that owns no memory but is not empty).                            *)
(*                                                                           *)
(* The corrected contracts below have the same parameters as the originals  *)
(* where the original form survives (the reading of the point), and         *)
(* otherwise are the theorems of the callees with their hypotheses about    *)
(* the AWS-LC functions and the allocator taken out (the stack that the      *)
(* callee uses is the parameter n), so that a caller can state them as       *)
(* hypotheses of a fixed form, as the key_share specs do;                    *)
(* s2n_client_key_share_callees_proof.ml derives each from the theorem of    *)
(* the callee. The results of the library are nondeterministic: the curve's  *)
(* point is accepted or not, and an allocation succeeds or not, in ways that *)
(* the callers cannot predict; a key or blob that a call leaves can be freed *)
(* later, which the freeing contracts require.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_read_params_point_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_parse_params_point_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_params_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_recv_public_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_group_free_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* s2n_ecc_evp_read_params_point(stuffer, n, point), as the contract of      *)
(* s2n_client_key_share_parse_ecc_spec.ml with two corrections: the stuffer *)
(* is apart from the code, the GOT slot of __tls_get_addr, the stack-trace   *)
(* flag and (ea,el), and the result is 0 only if data + rc is not 0.         *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_read_point_contract_gcc13_O2 = new_definition
 `s2n_ks_read_point_contract_gcc13_O2
    (pc:num) (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num) <=>
  !stuffer n point data rc wc returnaddress stackpointer.
     aligned 16 stackpointer /\ val rc <= val wc /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; stuffer,40; point,12] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          stuffer,40; point,12] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (point,12))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; stuffer,40]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_evp_read_params_point) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = n /\ read X2 s = point /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ~(stuffer = word 0) /\ ~(point = word 0) /\ ~bit 31 n /\
                   val rc + val n <= val wc /\ ~(data = word 0) /\
                   ~(word_add data (word(val rc)) = word 0)
                then read X0 s = word 0 /\
                     read (memory :> bytes64 point) s =
                     word_add data (word(val rc)) /\
                     read (memory :> bytes32(word_add point (word 8))) s = n /\
                     read (memory :> bytes32(word_add stuffer (word 24))) s =
                     word_add rc n
                else read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80);
                      memory :> bytes(point,12);
                      memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(word_add stuffer (word 36),1);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* s2n_ecc_evp_parse_params_point(point, params): the theorem of             *)
(* s2n_ecc_evp_parse_params_point_spec.ml for the AWS-LC functions at pnf,   *)
(* stf, s1f, cnf, pif, scf, pgf and cff (EVP_PKEY_new, _set_type,            *)
(* _set1_tls_encodedpoint, _CTX_new_id, _paramgen_init,                      *)
(* _CTX_set_ec_paramgen_curve_nid, _paramgen and _CTX_free), with n bytes of *)
(* stack: the result is 0 (and the key at params + 8 is the public key of   *)
(* the curve's group for the point) or -1, nondeterministically.            *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_parse_point_contract_gcc13_O2 = new_definition
 `s2n_ks_parse_point_contract_gcc13_O2
    (pc:num) (n:num) (tga:int64) (pnf:int64) (stf:int64) (s1f:int64)
    (cnf:int64) (pif:int64) (scf:int64) (pgf:int64) (cff:int64) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (kv:num->int64->kex_obj option) (ko:num->K)
    (pt:num->byte list->byte list) <=>
  !point params pdata psize b curve nid ss m returnaddress stackpointer.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add params (word 8),8))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word n),n;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (point,12))
         [word_sub stackpointer (word n),n; ka,kl;
          word_add params (word 8),8] /\
     ALL (nonoverlapping (params,8))
         [word_sub stackpointer (word n),n; ka,kl] /\
     (~(curve = word 0)
      ==> ALL (nonoverlapping (curve,32))
           [word_sub stackpointer (word n),n; ka,kl;
            word_add params (word 8),8]) /\
     (~(pdata = word 0)
      ==> ALL (nonoverlapping (pdata,val psize))
           [word_sub stackpointer (word n),n; ka,kl;
            word_add params (word 8),8])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_evp_parse_params_point) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = point /\ read X1 s = params /\
               read (memory :> bytes64 point) s = pdata /\
               read (memory :> bytes32(word_add point (word 8))) s = psize /\
               read (memory :> bytelist(pdata,val psize)) s = b /\
               read (memory :> bytes64 params) s = curve /\
               read (memory :> bytes64(word_add params (word 8))) s =
               word 0 /\
               (~(curve = word 0)
                ==> read (memory :> bytes32(word_add curve (word 4))) s =
                    nid /\
                    read (memory :> bytes8(word_add curve (word 16))) s =
                    ss) /\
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
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if pdata = word 0 \/ curve = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes64(word_add params (word 8))) s =
                  word 0 /\
                  read (memory :> bytes(ka,kl)) s = m
                else if ~(val psize = val ss) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ECDHE_SERIALIZING /\
                  read (memory :> bytes64(word_add params (word 8))) s =
                  word 0 /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  ?pk m'. read (memory :> bytes64(word_add params (word 8)))
                               s = pk /\
                          read (memory :> bytes(ka,kl)) s = m' /\
                          evp_kex_frame kv ko m pk m' /\
                          (~(pk = word 0)
                           ==> kv m pk = NONE /\
                               ?v. kv m' pk = SOME(Kex_pkey v)) /\
                          (if read X0 s = word 0
                           then ~(pk = word 0) /\
                                kv m' pk =
                                SOME(Kex_pkey(Evp_pkey_public (val nid)
                                                (pt (val nid) b)))
                           else read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add params (word 8),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* s2n_ecc_evp_params_free(params): the theorem of                          *)
(* s2n_ecc_evp_params_free_spec.ml for EVP_PKEY_free at pff, with n bytes of *)
(* stack, for a key that is NULL or a key of AWS-LC's region.                *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_params_free_contract_gcc13_O2 = new_definition
 `s2n_ks_params_free_contract_gcc13_O2
    (pc:num) (n:num) (pff:int64) (ea:int64) (el:num) (ev:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K) <=>
  !params pkey m returnaddress stackpointer.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping
           (word_add params (word s2n_ecc_evp_params__evp_pkey),8))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word n),n; ea,el; ka,kl] /\
     (pkey = word 0 \/ ?v. kv m pkey = SOME(Kex_pkey v))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_evp_params_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\
               read (memory :> bytes64(word_add params
                      (word s2n_ecc_evp_params__evp_pkey))) s = pkey /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes64(word_add params
                      (word s2n_ecc_evp_params__evp_pkey))) s = word 0 /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    evp_kex_frame kv ko m pkey m' /\
                    (~(pkey = word 0) ==> kv m' pkey = NONE) /\
                    (pkey = word 0 ==> m' = m))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add params
                                       (word s2n_ecc_evp_params__evp_pkey),8);
                      memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* s2n_kem_recv_public_key(stuffer, kem_params): the theorem of              *)
(* s2n_kem_recv_public_key_spec.ml for the allocator and the C library       *)
(* functions at fm, ff, msf and mmf, with n bytes of stack: the key is       *)
(* copied into a new block of the allocator, which may fail.                 *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_kem_recv_contract_gcc13_O2 = new_definition
 `s2n_ks_kem_recv_contract_gcc13_O2
    (pc:num) (n:num) (regions:(int64#num)list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (fm:int64) (ff:int64) (tga:int64) (msf:int64)
    (mmf:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num) <=>
  !stuffer kem_params kem pklen bdata bsize rc wc x h cont p h1
   returnaddress stackpointer.
     aligned 16 stackpointer /\
     alloc h (val pklen) = (p,h1) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word n),n]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(stuffer = word 0) /\ ~(kem_params = word 0)
      ==> ALL (nonoverlapping (kem_params,32)) regions /\
          ALL (nonoverlapping (kem_params,32))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size;
            word_sub stackpointer (word n),n] /\
          (~(kem = word 0)
           ==> val rc <= val wc /\ val wc <= val bsize /\
               val bdata + val bsize <= 2 EXP 64 /\
               ALL (nonoverlapping
                     (word_add kem (word s2n_kem__public_key_length),2))
                regions /\
               ALL (nonoverlapping
                     (word_add kem (word s2n_kem__public_key_length),2))
                [word_add kem_params (word 8),24; tlsb,libs2n_tls_size;
                 word_sub stackpointer (word n),n] /\
               ALL (nonoverlapping (stuffer,40)) regions /\
               ALL (nonoverlapping (stuffer,40))
                [word pc,libs2n_size;
                 word(pc + libs2n_data),libs2n_data_size; ea,el;
                 tlsb,libs2n_tls_size;
                 word_sub stackpointer (word n),n;
                 kem_params,32; bdata,val bsize] /\
               ALL (nonoverlapping (bdata,val bsize)) regions /\
               ALL (nonoverlapping (bdata,val bsize))
                [tlsb,libs2n_tls_size;
                 word_sub stackpointer (word n),n;
                 kem_params,32]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kem_recv_public_key) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = kem_params /\
               (~(kem_params = word 0)
                ==> read (memory :> bytes64 kem_params) s = kem) /\
               (~(kem = word 0)
                ==> read (memory :> bytes16(word_add kem
                           (word s2n_kem__public_key_length))) s = pklen) /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes(word_add bdata (word(val rc)),val pklen))
                    s = x /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if stuffer = word 0 \/ kem_params = word 0 \/ kem = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s
                else if pklen = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s /\
                  read (memory :> bytes(word_add kem_params (word 8),24)) s = 0
                else if p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  heap_repr h1 s /\ live h1 = live h /\
                  read (memory :> bytes64(word_add kem_params (word 8))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add kem_params (word 16))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add kem_params (word 20))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add kem_params (word 24))) s =
                  word 0
                else
                  heap_repr h1 s /\ live h1 = CONS (p,val pklen) (live h) /\
                  read (memory :> bytes64(word_add kem_params (word 8))) s =
                  p /\
                  read (memory :> bytes32(word_add kem_params (word 16))) s =
                  word_zx pklen /\
                  read (memory :> bytes32(word_add kem_params (word 20))) s =
                  word_zx pklen /\
                  bit 0 (read (memory :> bytes8(word_add kem_params (word 24)))
                              s) /\
                  (if val wc < val rc + val pklen then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_STUFFER_OUT_OF_DATA
                   else
                     read (memory :> bytes32(word_add stuffer (word 24))) s =
                     word(val rc + val pklen) /\
                     (if bdata = word 0 then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_NULL
                      else
                        read X0 s = word 0 /\
                        read (memory :> bytes(p,val pklen)) s = x))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if stuffer = word 0 \/ kem_params = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word n),n)]
            else MAYCHANGE [memory :> bytes(word_add kem_params (word 8),24);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word n),n)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* s2n_kem_group_free(params): the theorem of s2n_kem_group_free_spec.ml for *)
(* free at ff, memset at msf and EVP_PKEY_free at pff, with n bytes of       *)
(* stack, for blobs as s2n-tls makes them and a key that is NULL or a key.   *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_kem_free_contract_gcc13_O2 = new_definition
 `s2n_ks_kem_free_contract_gcc13_O2
    (pc:num) (n:num) (regions:(int64#num)list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) (ff:int64)
    (tga:int64) (msf:int64) (pff:int64) (tlsb:int64) (ea:int64) (el:num)
    (ev:num) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
    (ko:num->K) <=>
  !params b1 b2 b3 pkey bl m h cont returnaddress stackpointer.
     aligned 16 stackpointer /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word n),n]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (!x. MEM x bl ==> MEM x (live h)) /\
     (~(params = word 0)
      ==> ALL (nonoverlapping (params,s2n_kem_group_params_size)) regions /\
          ALL (nonoverlapping (params,s2n_kem_group_params_size))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size; ka,kl;
            word_sub stackpointer (word n),n] /\
          ALL (s2n_blob_freeable (live h)) [b1; b2; b3] /\
          s2n_blobs_distinct [b1; b2; b3] /\
          ALL (\x. ~MEM (FST x) (MAP s2n_blobv_data [b1; b2; b3])) bl /\
          (pkey = word 0 \/ ?v. kv m pkey = SOME(Kex_pkey v)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kem_group_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\
               (~(params = word 0)
                ==> read (memory :> bytes(word_add params
                           (word s2n_kgp_pub),24)) s = b1 /\
                    read (memory :> bytes(word_add params
                           (word s2n_kgp_priv),24)) s = b2 /\
                    read (memory :> bytes(word_add params
                           (word s2n_kgp_ss),24)) s = b3 /\
                    read (memory :> bytes64(word_add params
                           (word s2n_kgp_pkey))) s = pkey) /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl /\
               (if params = word 0 then
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s
                else
                  read (memory :> bytes(word_add params
                         (word s2n_kgp_pub),24)) s =
                  (if s2n_blobv_data b1 = word 0 then b1 else 0) /\
                  read (memory :> bytes(word_add params
                         (word s2n_kgp_priv),24)) s =
                  (if s2n_blobv_data b2 = word 0 then b2 else 0) /\
                  read (memory :> bytes(word_add params
                         (word s2n_kgp_ss),24)) s =
                  (if s2n_blobv_data b3 = word 0 then b3 else 0) /\
                  read (memory :> bytes64(word_add params
                         (word s2n_kgp_pkey))) s = word 0 /\
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        evp_kex_frame kv ko m pkey m' /\
                        (~(pkey = word 0) ==> kv m' pkey = NONE) /\
                        (pkey = word 0 ==> m' = m)) /\
                  ?h'. heap_repr h' s /\
                       live h' =
                       FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                                [b1; b2; b3]))
                              (live h)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if params = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word n),n)]
            else MAYCHANGE [memory :> bytes(word_add params
                                             (word s2n_kgp_pub),24);
                            memory :> bytes(word_add params
                                             (word s2n_kgp_priv),24);
                            memory :> bytes(word_add params
                                             (word s2n_kgp_ss),24);
                            memory :> bytes(word_add params
                                             (word s2n_kgp_pkey),8);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word n),n)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;
