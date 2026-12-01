(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_x509_validator_init(validator, trust_store, check_ocsp) in the image: *)
(* for the struct s2n_x509_validator at validator (56 bytes, the layout      *)
(* below), if the trust store pointer trust_store is NULL the error          *)
(* S2N_ERR_NULL is reported and the result is -1 (the code does not test     *)
(* validator). Otherwise the validator's trust store becomes trust_store,    *)
(* its store context NULL, skip_cert_validation 0, check_stapled_ocsp the    *)
(* byte check_ocsp and max_chain_depth 7; then, if the AWS-LC store xs of    *)
(* the trust store (the X509_STORE pointer at its offset 0) is not NULL, a   *)
(* new store context c from X509_STORE_CTX_new becomes the validator's store *)
(* context, and if it is NULL the error S2N_ERR_NULL is reported and the     *)
(* result is -1. Otherwise the certificate chain from the wire becomes a new *)
(* empty stack r from OPENSSL_sk_new_null (which may be NULL: the code does  *)
(* not test it), the state 1, the CRL lookup list NULL, the validation info  *)
(* 0 and cert_validation_cb_invoked 0, and the result is 0. The 36 bytes of  *)
(* the struct from offset 20 have the ghost value vt: on the error path for  *)
(* a NULL context they are kept, and on success the padding bytes (at 20, 36 *)
(* and 53) keep their values. The X.509 objects of AWS-LC other than c and r *)
(* keep their values, and c and r are new. The function uses 32 bytes of     *)
(* stack for its frame, and the AWS-LC functions the sk bytes below it.      *)
(*                                                                           *)
(* This file also has the abstract contracts (in the style of                *)
(* crypto_kex_contracts.ml) of the AWS-LC functions that the validator's     *)
(* functions call: X509_STORE_CTX_new, X509_STORE_CTX_free,                  *)
(* OPENSSL_sk_new_null and OPENSSL_sk_pop_free_ex (the last as the           *)
(* validator calls it, to free a stack of certificates), with the X.509      *)
(* objects given by a decoder xv of the contents of AWS-LC's region (ka,kl)  *)
(* and the other objects by xo; and the layout of struct s2n_x509_validator, *)
(* of the trust store pointer of struct s2n_x509_trust_store (from           *)
(* gen_offsets.py with the structures added) and of the GOT slot that holds  *)
(* the address of X509_free (the R_AARCH64_GLOB_DAT slot of X509_free, which *)
(* layout.ml does not name: got_X509_free is its JUMP_SLOT for the PLT).     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of struct s2n_x509_validator (56 bytes), of the AWS-LC store   *)
(* pointer at offset 0 of struct s2n_x509_trust_store, and the GOT slot of   *)
(* the address of X509_free.                                                 *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_x509_validator_size",56;
  "s2n_x509_validator__trust_store",0;
  "s2n_x509_validator__store_ctx",8;
  "s2n_x509_validator__skip_cert_validation",16;
  "s2n_x509_validator__check_stapled_ocsp",17;
  "s2n_x509_validator__max_chain_depth",18;
  "s2n_x509_validator__cert_chain_from_wire",24;
  "s2n_x509_validator__state",32;
  "s2n_x509_validator__crl_lookup_list",40;
  "s2n_x509_validator__cert_validation_info",48;
  "s2n_x509_validator__cert_validation_cb_invoked",52;
  "s2n_x509_trust_store__trust_store",0;
  "got_globdat_X509_free",0xfff70];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_x509_validator_init"; "got_X509_STORE_CTX_new";
   "got_OPENSSL_sk_new_null"; "sk_X509_call_free_func_2"; "libs2n_data";
   "libs2n_data_size"; "S2N_ERR_NULL"];;

let () = assert
 (layout "s2n_connection__x509_validator_size" = 56 &&
  layout "s2n_connection__x509_validator__cert_validation_cb_invoked" -
  layout "s2n_connection__x509_validator" = 52);;

(* The padding bytes of a validator (at 20, 36 and 53) from the 36 bytes     *)
(* from offset 20                                                            *)

let S2N_X509_VALIDATOR_TAIL_SPLIT = prove
 (`!(a:int64) s vt.
     read (memory :> bytes(word_add a (word 20),36)) s = vt
     ==> read (memory :> bytes32(word_add a (word 20))) s =
         word(vt MOD 2 EXP 32) /\
         read (memory :> bytes32(word_add a (word 36))) s =
         word(vt DIV 2 EXP 128 MOD 2 EXP 32) /\
         read (memory :> bytes(word_add a (word 53),3)) s = vt DIV 2 EXP 264`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes32; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`;
              ARITH_RULE `2 EXP 128 = 2 EXP (8 * 16)`;
              ARITH_RULE `2 EXP 264 = 2 EXP (8 * 33)`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The X.509 objects of AWS-LC that the validator's functions use, as        *)
(* values of the decoder xv: xv m p is the object at the address p in the    *)
(* contents m of the region (ka,kl), or NONE (the address 0 is never one):   *)
(*                                                                           *)
(*  - X509_store_ctx: a store context (X509_STORE_CTX), as                   *)
(*    X509_STORE_CTX_new makes it;                                           *)
(*  - X509_cert_stack n: a stack (STACK_OF(X509)) of n certificates, which   *)
(*    it owns (the certificates are not objects of their own here).          *)
(*                                                                           *)
(* A call changes xv only at the objects it creates, frees or works on       *)
(* (x509_frame, with the list of their addresses), on failure as well as on  *)
(* success, and keeps the values xo m of all other objects of AWS-LC (of an  *)
(* arbitrary type, e.g. the keys of crypto_kex_contracts.ml); a new object   *)
(* is at an address where xv was NONE. The decoder can be a function of the  *)
(* contents (principle 6 of CRYPTO_CONTRACTS.md): a stack records its        *)
(* number of elements, and a context is told apart from the other objects by *)
(* its memory.                                                               *)
(* ------------------------------------------------------------------------- *)

let x509_obj_INDUCT,x509_obj_RECURSION = define_type
 "x509_obj = X509_store_ctx
           | X509_cert_stack num";;

let X509_OBJ_DISTINCT = distinctness "x509_obj";;

let X509_OBJ_INJ = injectivity "x509_obj";;

let x509_frame = new_definition
 `x509_frame (xv:num->int64->x509_obj option) (xo:num->K) (m:num)
             (ps:int64 list) (m':num) <=>
    (!q. ~(q = word 0) /\ ~MEM q ps ==> xv m' q = xv m q) /\ xo m' = xo m`;;

let X509_FRAME_REFL = prove
 (`!(xv:num->int64->x509_obj option) (xo:num->K) m ps.
        x509_frame xv xo m ps m`,
  REWRITE_TAC[x509_frame]);;

let X509_FRAME_TRANS = prove
 (`!(xv:num->int64->x509_obj option) (xo:num->K) m1 m2 m3 ps qs.
        x509_frame xv xo m1 ps m2 /\ x509_frame xv xo m2 qs m3
        ==> x509_frame xv xo m1 (APPEND ps qs) m3`,
  REWRITE_TAC[x509_frame; MEM_APPEND; DE_MORGAN_THM] THEN MESON_TAC[]);;

let X509_FRAME_MONO = prove
 (`!(xv:num->int64->x509_obj option) (xo:num->K) m ps qs m'.
        x509_frame xv xo m ps m' /\
        (!q. MEM q ps ==> q = word 0 \/ MEM q qs)
        ==> x509_frame xv xo m qs m'`,
  REWRITE_TAC[x509_frame] THEN MESON_TAC[]);;

let X509_FRAME_OTHER = prove
 (`!(xv:num->int64->x509_obj option) (xo:num->K) m ps m' q.
        x509_frame xv xo m ps m' /\ ~(q = word 0) /\ ~MEM q ps
        ==> xv m' q = xv m q`,
  REWRITE_TAC[x509_frame] THEN MESON_TAC[]);;

(*** A NULL address in the list does not count ***)

let X509_FRAME_CONS0 = prove
 (`!(xv:num->int64->x509_obj option) (xo:num->K) m ps m'.
        x509_frame xv xo m (CONS (word 0) ps) m' <=>
        x509_frame xv xo m ps m'`,
  REWRITE_TAC[x509_frame; MEM] THEN MESON_TAC[]);;

(*** Two new objects (or NULL), made one after the other ***)

let X509_FRAME_NEW2 = prove
 (`!(xv:num->int64->x509_obj option) (xo:num->K) m m1 m2 c r v w.
     x509_frame xv xo m [c] m1 /\
     (~(c = word 0) ==> xv m c = NONE /\ xv m1 c = SOME v) /\
     x509_frame xv xo m1 [r] m2 /\
     (~(r = word 0) ==> xv m1 r = NONE /\ xv m2 r = SOME w)
     ==> x509_frame xv xo m [c; r] m2 /\
         (~(c = word 0) ==> xv m c = NONE /\ xv m2 c = SOME v) /\
         (~(r = word 0) ==> xv m r = NONE /\ xv m2 r = SOME w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x509_frame; MEM] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    DISCH_TAC THEN ASM_CASES_TAC `c:int64 = word 0` THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(r:int64 = c)` ASSUME_TAC THENL
     [ASM_MESON_TAC[option_DISTINCT]; ASM_MESON_TAC[]];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* X509_STORE_CTX_new(): a new store context, or NULL.                       *)
(* ------------------------------------------------------------------------- *)

let x509_store_ctx_new_contract = new_definition
 `x509_store_ctx_new_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (xv:num->int64->x509_obj option)
     (xo:num->K) <=>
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
                         x509_frame xv xo m [r] m' /\
                         (~(r = word 0)
                          ==> xv m r = NONE /\
                              xv m' r = SOME X509_store_ctx))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* X509_STORE_CTX_free(ctx), for a store context or NULL: it is gone.        *)
(* ------------------------------------------------------------------------- *)

let x509_store_ctx_free_contract = new_definition
 `x509_store_ctx_free_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (xv:num->int64->x509_obj option)
     (xo:num->K) <=>
    !ctx m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (ctx = word 0 \/ xv m ctx = SOME X509_store_ctx)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = ctx /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       x509_frame xv xo m [ctx] m' /\
                       (~(ctx = word 0) ==> xv m' ctx = NONE))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* OPENSSL_sk_new_null(): a new empty stack, or NULL.                        *)
(* ------------------------------------------------------------------------- *)

let openssl_sk_new_null_contract = new_definition
 `openssl_sk_new_null_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (xv:num->int64->x509_obj option)
     (xo:num->K) <=>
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
                         x509_frame xv xo m [r] m' /\
                         (~(r = word 0)
                          ==> xv m r = NONE /\
                              xv m' r = SOME(X509_cert_stack 0)))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* OPENSSL_sk_pop_free_ex(sk, call_free_func, free_func), as the validator   *)
(* calls it (sk_X509_pop_free(sk, X509_free)) for a stack of certificates or *)
(* NULL: call_free_func is the image's sk_X509_call_free_func_2 (whose code  *)
(* calls its first argument with the second) and free_func the address xff   *)
(* of AWS-LC's X509_free; the stack and its certificates are gone. Since     *)
(* AWS-LC calls back into the image, the image is loaded at pc and apart     *)
(* from the region and the stack window.                                     *)
(* ------------------------------------------------------------------------- *)

let openssl_sk_pop_free_ex_contract = new_definition
 `openssl_sk_pop_free_ex_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (xv:num->int64->x509_obj option)
     (xo:num->K) (pc:num) (xff:int64) <=>
    !p m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk)
                       (word pc,libs2n_size) /\
        nonoverlapping (ka,kl) (word pc,libs2n_size) /\
        (p = word 0 \/ ?n. xv m p = SOME(X509_cert_stack n))
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    s2n_tls_libs2n_gcc13_O2_mc /\
                  read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = p /\
                  read X1 s = word(pc + sk_X509_call_free_func_2) /\
                  read X2 s = xff /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       x509_frame xv xo m [p] m' /\
                       (~(p = word 0) ==> xv m' p = NONE))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_X509_VALIDATOR_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!validator trust_store ocsp xs vt m pc returnaddress stackpointer cnf snf
   sk ka kl (xv:num->int64->x509_obj option) (xo:num->K) tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     x509_store_ctx_new_contract cnf ea el ev sk ka kl xv xo /\
     openssl_sk_new_null_contract snf ea el ev sk ka kl xv xo /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (validator,s2n_x509_validator_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 32)),sk + 32;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     (~(trust_store = word 0)
      ==> nonoverlapping (trust_store,8) (validator,s2n_x509_validator_size) /\
          nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32)
                         (trust_store,8))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_x509_validator_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = validator /\ read X1 s = trust_store /\
               read (W2 :> bottom_16 :> bottom_8) s = ocsp /\
               (~(trust_store = word 0)
                ==> read (memory :> bytes64(word_add trust_store
                           (word s2n_x509_trust_store__trust_store))) s =
                    xs) /\
               read (memory :> bytes(word_add validator (word 20),36)) s =
               vt /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_new))) s =
               cnf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_new_null))) s =
               snf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if trust_store = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  ?c r m'.
                    read (memory :> bytes64(word_add validator
                           (word s2n_x509_validator__trust_store))) s =
                    trust_store /\
                    read (memory :> bytes64(word_add validator
                           (word s2n_x509_validator__store_ctx))) s = c /\
                    read (memory :> bytes8(word_add validator
                           (word s2n_x509_validator__skip_cert_validation)))
                         s = word 0 /\
                    read (memory :> bytes8(word_add validator
                           (word s2n_x509_validator__check_stapled_ocsp))) s =
                    ocsp /\
                    read (memory :> bytes16(word_add validator
                           (word s2n_x509_validator__max_chain_depth))) s =
                    word 7 /\
                    read (memory :> bytes(ka,kl)) s = m' /\
                    (xs = word 0 ==> c = word 0) /\
                    (~(c = word 0)
                     ==> xv m c = NONE /\ xv m' c = SOME X509_store_ctx) /\
                    (if ~(xs = word 0) /\ c = word 0 then
                       read X0 s = word 0xffffffff /\
                       read (memory :> bytes32
                              (word_add tlsb (word tls_s2n_errno))) s =
                       word S2N_ERR_NULL /\
                       read (memory :> bytes(word_add validator (word 20),36))
                            s = vt /\
                       x509_frame xv xo m [] m'
                     else
                       read X0 s = word 0 /\
                       read (memory :> bytes64(word_add validator
                         (word s2n_x509_validator__cert_chain_from_wire))) s =
                       r /\
                       read (memory :> bytes32(word_add validator
                         (word s2n_x509_validator__state))) s = word 1 /\
                       read (memory :> bytes64(word_add validator
                         (word s2n_x509_validator__crl_lookup_list))) s =
                       word 0 /\
                       read (memory :> bytes32(word_add validator
                         (word s2n_x509_validator__cert_validation_info))) s =
                       word 0 /\
                       read (memory :> bytes8(word_add validator
                        (word s2n_x509_validator__cert_validation_cb_invoked)))
                         s = word 0 /\
                       read (memory :> bytes32(word_add validator (word 20)))
                            s = word(vt MOD 2 EXP 32) /\
                       read (memory :> bytes32(word_add validator (word 36)))
                            s = word(vt DIV 2 EXP 128 MOD 2 EXP 32) /\
                       read (memory :> bytes(word_add validator (word 53),3))
                            s = vt DIV 2 EXP 264 /\
                       x509_frame xv xo m [c; r] m' /\
                       (~(r = word 0)
                        ==> xv m r = NONE /\
                            xv m' r = SOME(X509_cert_stack 0)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if trust_store = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(validator,s2n_x509_validator_size);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 32)),sk + 32);
                            memory :> bytes(ka,kl)]))`;;

let S2N_X509_VALIDATOR_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_X509_VALIDATOR_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
