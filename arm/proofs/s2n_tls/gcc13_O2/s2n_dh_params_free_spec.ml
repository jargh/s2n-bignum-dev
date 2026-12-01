(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_dh_params_free(dh_params) in the image: for a NULL dh_params the      *)
(* error S2N_ERR_NULL is reported and the result is -1. Otherwise the AWS-LC *)
(* key dh of the struct s2n_dh_params at dh_params (the pointer at           *)
(* s2n_dh_params__dh, offset 0) is freed with DH_free (called through the    *)
(* PLT also for a NULL dh, which DH_free accepts), the pointer becomes NULL  *)
(* and the result is 0. The key is NULL or a DH key of AWS-LC's region       *)
(* (ka,kl); it is gone afterwards, and the other objects of AWS-LC keep      *)
(* their values. The function uses 32 bytes of stack for its frame, and      *)
(* DH_free the sk bytes below it.                                            *)
(*                                                                           *)
(* This file also has the abstract contract of DH_free, in the style of      *)
(* crypto_kex_contracts.ml: the DH keys are given by a decoder dhv of the    *)
(* contents of the region (dhv m p: there is a DH key at p; the address 0 is *)
(* never one), and the other objects of AWS-LC by dho; and the layout of     *)
(* struct s2n_dh_params (from gen_offsets.py with the structure added).      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

install_layout [
  "s2n_dh_params_size",8;
  "s2n_dh_params__dh",0];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_dh_params_free"; "got_DH_free"; "libs2n_data"; "libs2n_data_size";
   "S2N_ERR_NULL"];;

let () = assert
 (layout "s2n_connection__kex_params__server_dh_params_size" = 8 &&
  layout "s2n_connection__kex_params__server_dh_params__dh" =
  layout "s2n_connection__kex_params__server_dh_params");;

(* ------------------------------------------------------------------------- *)
(* The change of the region from m to m' by a call that frees the DH key at  *)
(* p: the decoder is unchanged at all other nonzero addresses, and the other *)
(* objects are unchanged. With p = word 0 nothing changes.                   *)
(* ------------------------------------------------------------------------- *)

let dh_frame = new_definition
 `dh_frame (dhv:num->int64->bool) (dho:num->K) (m:num) (p:int64) (m':num) <=>
    (!q. ~(q = word 0) /\ ~(q = p) ==> (dhv m' q <=> dhv m q)) /\
    dho m' = dho m`;;

let DH_FRAME_REFL = prove
 (`!(dhv:num->int64->bool) (dho:num->K) m p. dh_frame dhv dho m p m`,
  REWRITE_TAC[dh_frame]);;

(* ------------------------------------------------------------------------- *)
(* DH_free(dh), for a DH key or NULL: the key is gone.                       *)
(* ------------------------------------------------------------------------- *)

let dh_free_contract = new_definition
 `dh_free_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (dhv:num->int64->bool) (dho:num->K) <=>
    !dh m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        (dh = word 0 \/ dhv m dh)
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  read X0 s = dh /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       dh_frame dhv dho m dh m' /\
                       (~(dh = word 0) ==> ~dhv m' dh))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_DH_PARAMS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!dhp dh m pc returnaddress stackpointer dff sk ka kl
   (dhv:num->int64->bool) (dho:num->K) tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     dh_free_contract dff ea el ev sk ka kl dhv dho /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(dhp = word 0)
      ==> ALL (nonoverlapping (dhp,s2n_dh_params_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 32)),sk + 32;
            tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          (dh = word 0 \/ dhv m dh))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_dh_params_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = dhp /\
               (~(dhp = word 0)
                ==> read (memory :> bytes64(word_add dhp
                           (word s2n_dh_params__dh))) s = dh) /\
               read (memory :> bytes64(word(pc + got_DH_free))) s = dff /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if dhp = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64(word_add dhp
                         (word s2n_dh_params__dh))) s = word 0 /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       dh_frame dhv dho m dh m' /\
                       (~(dh = word 0) ==> ~dhv m' dh)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if dhp = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(dhp,s2n_dh_params_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 32)),sk + 32);
                            memory :> bytes(ka,kl)]))`;;

let S2N_DH_PARAMS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_DH_PARAMS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
