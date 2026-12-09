(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract s2n_iow_writev_contract3_aead_gcc13_O2 of                    *)
(* s2n_iow_writev_alloc_aead_spec.ml (the contract of s2n_iow_writev_alloc_  *)
(* spec.ml with the clause aeadv m' actx = aeadv m actx in the AWS-LC part   *)
(* of the success outcome) from the theorem                                  *)
(* S2N_IOW_WRITEV_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT of that file, with *)
(* the proof of s2n_contracts_discharged_iow.ml and its tactics: the         *)
(* witness of the AWS-LC part there is the region m itself (the theorem has  *)
(* read (memory :> bytes(ka,kl)) s = m for the null cipher), for which the   *)
(* new clause is trivial. The hypothesis of the lemma is the context ctx2,   *)
(* as in that file.                                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_writev_alloc_aead_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_iow.ml";;

let S2N_IOWA_DISCHARGE_STMT =
 `!pc tga mmf msf slf tlsb ea el ev ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   fm ff sk
   conn ct cfg ovr mfl htype mode spv ip cp spp p cs ra c flg cty fiv riv
   tag ivp ivb keyp actx encf a k cv1 mx
   (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
   sa sl.
     s2n_record_write_writev_ctx2_gcc13_O2 pc tga slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL ct ovr mfl htype mode spv ip cp spp p cs ra c
      flg cty fiv riv tag ivp ivb keyp encf a k mx rcd nxt sa sl
     ==> s2n_iow_writev_contract3_aead_gcc13_O2
          (word(pc + s2n_record_writev)) pc tga mmf msf slf tlsb ea el ev ka
          kl aeadv blkv cipv ko SEAL regions align heap_repr live alloc free
          fm ff sk conn ct cfg ovr mfl htype mode spv ip cp spp p cs ra c flg
          cty fiv riv tag ivp ivb keyp actx encf a k cv1 mx rcd nxt sa sl`;;

let S2N_IOW_WRITEV_CONTRACT3_AEAD_DISCHARGED = prove
 (S2N_IOWA_DISCHARGE_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_iow_writev_contract3_aead_gcc13_O2] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [s2n_rwd_fields_tac; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`iov:int64`; `idata:int64`; `x:byte list`; `offs:num`; `len:num`;
    `cfl:int32`; `ohwm:int32`; `sv:num`; `m:num`; `h:H`;
    `cont:int64#num->num`; `ob:int64`; `h1:H`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  s2n_rwd_unfold_tac THEN s2n_iowd_start_tac THEN s2n_iowd_post_tac);;
