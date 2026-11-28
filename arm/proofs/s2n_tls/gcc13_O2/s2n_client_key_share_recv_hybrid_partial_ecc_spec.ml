(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_key_share_recv_hybrid_partial_ecc(key_share, kem_group_params) *)
(* in the image: the decoding of the elliptic-curve part of the share of a   *)
(* hybrid group (a curve and a KEM) from the struct s2n_stuffer at key_share *)
(* into the struct s2n_kem_group_params at kem_group_params (104 bytes: the  *)
(* group kem_group at 0, the KEM parameters at 8 and the struct              *)
(* s2n_ecc_evp_params of the curve at 88).                                   *)
(*                                                                           *)
(* If kem_group, or its curve (the pointer at s2n_kem_group__curve), is      *)
(* NULL, the error S2N_ERR_NULL is reported and the result is -1. Otherwise  *)
(* the function calls s2n_client_key_share_parse_ecc(key_share, curve,       *)
(* kem_group_params + 88) (see its statement: with cs the share size of the  *)
(* curve and b the cs bytes at the read cursor, the read cursor advances by  *)
(* cs and the negotiated_curve of the parameters becomes curve if the        *)
(* library accepts the point, pv curve b, and NULL otherwise); the result is *)
(* then 0 if the point is accepted, and otherwise the error S2N_ERR_NULL is  *)
(* reported (for the NULL negotiated_curve) and the result is -1.            *)
(*                                                                           *)
(* The callees that use the cryptographic library are given by the contracts *)
(* of s2n_client_key_share_parse_ecc_spec.ml. The statement assumes, as for  *)
(* s2n_client_key_share_parse_ecc, that key_share and kem_group_params are   *)
(* not NULL, that the key of the curve's parameters is NULL on entry, that   *)
(* cs bytes are left in the stuffer and its data pointer is not NULL, and    *)
(* that the stack and the parameters do not wrap around the end of the       *)
(* address space. It uses 32 bytes of stack for its frame and 2128 more for  *)
(* its callee.                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_parse_ecc_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_key_share_recv_hybrid_partial_ecc"; "s2n_kem_group__curve"];;

let S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!key_share kem_group_params kem_group curve data rc wc cs b pv pc
   returnaddress stackpointer tga tlsb ea el ev lr ll.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 2160 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_client_key_share_read_point_contract_gcc13_O2 pc tga tlsb ea el ev /\
     s2n_client_key_share_parse_point_contract_gcc13_O2 pc 2048 tga tlsb
      ea el ev lr ll pv /\
     s2n_client_key_share_params_free_contract_gcc13_O2 pc 2048 tga tlsb
      ea el ev lr ll /\
     ~(key_share = word 0) /\ ~(kem_group_params = word 0) /\
     val kem_group_params + 104 <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 2160),2160))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; lr,ll; key_share,40;
          kem_group_params,104] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; lr,ll; key_share,40; kem_group_params,104] /\
     ALL (nonoverlapping (lr,ll))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; key_share,40; kem_group_params,104] /\
     ALL (nonoverlapping (key_share,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; kem_group_params,104] /\
     ALL (nonoverlapping (kem_group_params,104))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(kem_group = word 0)
      ==> nonoverlapping (word_add kem_group (word s2n_kem_group__curve),8)
                         (word_sub stackpointer (word 2160),2160) /\
          (~(curve = word 0)
           ==> val rc + val cs <= val wc /\ ~(data = word 0) /\
               nonoverlapping (word_add curve (word 16),1)
                              (word_sub stackpointer (word 2160),2160) /\
               ALL (nonoverlapping (word_add data (word(val rc)),val cs))
                [word_sub stackpointer (word 2160),2160;
                 tlsb,libs2n_tls_size; lr,ll; key_share,40;
                 kem_group_params,104]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_client_key_share_recv_hybrid_partial_ecc) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = key_share /\ read X1 s = kem_group_params /\
               read (memory :> bytes64 kem_group_params) s = kem_group /\
               (~(kem_group = word 0)
                ==> read (memory :> bytes64(word_add kem_group
                           (word s2n_kem_group__curve))) s = curve /\
                    (~(curve = word 0)
                     ==> read (memory :> bytes8(word_add curve (word 16))) s =
                         cs)) /\
               read (memory :> bytes64 key_share) s = data /\
               read (memory :> bytes32(word_add key_share (word 24))) s = rc /\
               read (memory :> bytes32(word_add key_share (word 28))) s = wc /\
               read (memory :> bytelist(word_add data (word(val rc)),val cs))
                    s = b /\
               read (memory :> bytes64(word_add kem_group_params (word 96)))
                    s = word 0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if kem_group = word 0 \/ curve = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read (memory :> bytes32(word_add key_share (word 24))) s =
                  word(val rc + val cs) /\
                  (if pv curve b then
                     read X0 s = word 0 /\
                     read (memory :> bytes64
                            (word_add kem_group_params (word 88))) s = curve
                   else
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes64
                            (word_add kem_group_params (word 88))) s =
                     word 0 /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 2160),2160);
                      memory :> bytes(word_add key_share (word 24),4);
                      memory :> bytes(word_add key_share (word 36),1);
                      memory :> bytes(word_add kem_group_params (word 88),16);
                      memory :> bytes(lr,ll);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
