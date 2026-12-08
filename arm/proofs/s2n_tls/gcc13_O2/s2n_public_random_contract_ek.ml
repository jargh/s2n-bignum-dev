(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The EK form (errno kept, s2n_ek.ml) of the contract                       *)
(* s2n_public_random_contract_gcc13_O2 of s2n_public_random(bound, out)      *)
(* (s2n_connection_apply_error_blinding_callees_spec.ml: read its header     *)
(* for the function and for why the contract is an environment hypothesis,   *)
(* not a theorem). The parameters, the antecedents, the precondition and     *)
(* the frame are those of the committed contract, with one more ghost e0     *)
(* (the last of the quantified variables), the precondition conjunct that    *)
(* the 32-bit word at tlsb + tls_s2n_errno (the error code s2n_errno) is     *)
(* e0, and two more conjuncts of the postcondition:                          *)
(*                                                                           *)
(*  - a success (result 0) leaves the code at e0;                            *)
(*  - a failure (result -1) leaves a code that the error blinding does not   *)
(*    ignore (s2n_blinding_ignored_gcc13_O2: its type, the code shifted      *)
(*    right by 26 bits, is neither OK nor BLOCKED).                          *)
(*                                                                           *)
(* The error blinding needs both: after the call that succeeded the code is  *)
(* the one of the error that is being blinded, and after the call that       *)
(* failed it is a code that the blinding itself reports (the committed       *)
(* contract says nothing of the code but for a bound that is not positive).  *)
(*                                                                           *)
(* What the contract assumes of the function in the image (the disassembly   *)
(* of s2n_public_random, 64 instructions, and of its two callees): the       *)
(* function writes the thread-local block only on its own error report, for *)
(* a bound that is not positive as a signed 64-bit number (the code          *)
(* S2N_ERR_SAFETY, of type 6, internal); otherwise it makes a blob of 8      *)
(* bytes on its stack with s2n_blob_init, which cannot fail for a stack      *)
(* address, and draws numbers with s2n_get_public_random_data until one is   *)
(* below the largest multiple of the bound. On a success the code is the     *)
(* one at the call: the success paths of s2n_blob_init (it stores the three  *)
(* fields of the blob) and of s2n_get_public_random_data (it returns 0 after *)
(* the generator returned 1) do not touch the block, and the generator       *)
(* (AWS-LC, the contract rand_public_bytes_contract) changes only the        *)
(* buffer, its own region (ka,kl) and the stack. On a failure the result is  *)
(* -1 because the generator failed, and the code is that of                  *)
(* s2n_get_public_random_data, S2N_ERR_RANDOM, also of type 6 (the blob      *)
(* initialisation cannot report S2N_ERR_NULL or S2N_ERR_SAFETY here: its     *)
(* blob and its data pointer are not NULL); a code of the blocked type or    *)
(* of the type OK is never reported, which is all that the contract says.    *)
(* The lemma S2N_PUBLIC_RANDOM_CONTRACT_EK_IMP at the end shows that the     *)
(* EK contract implies the committed one: it is a strengthening of the       *)
(* same environment hypothesis, with the same liveness assumption on the     *)
(* generator (the rejection loop ends).                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let s2n_public_random_contract_ek_gcc13_O2 = new_definition
 `s2n_public_random_contract_ek_gcc13_O2
    (f:int64) (pc:num) (tga:int64) (rpf:int64) (sk:num) (ka:int64) (kl:num)
    (ko:num->K) (tlsb:int64) (ea:int64) (el:num) (ev:num) <=>
  !bound out m returnaddress stackpointer e0.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     rand_public_bytes_contract rpf ea el ev sk ka kl ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; out,8] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; out,8] /\
     ALL (nonoverlapping (out,8))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl]
     ==> ensures arm
          (\s. (aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
                read PC s = f /\
                read X30 s = returnaddress /\
                read SP s = stackpointer /\
                read X0 s = bound /\ read X1 s = out /\
                read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                tga /\
                read (memory :> bytes64(word(pc + got_RAND_public_bytes)))
                     s = rpf /\
                read (memory :> bytes8
                       (word(pc + data_s_s2n_stack_traces_enabled))) s =
                word 0 /\
                read (memory :> bytes(ea,el)) s = ev /\
                read (memory :> bytes(ka,kl)) s = m) /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = e0)
          (\s. (read PC s = returnaddress /\
                (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      ko m' = ko m) /\
                (if ival bound <= &0 then
                   read X0 s = word 0xffffffff /\
                   read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s = word S2N_ERR_SAFETY
                 else
                   read X0 s = word 0xffffffff \/
                   read X0 s = word 0 /\
                   ?r. val r < val bound /\
                       read (memory :> bytes64 out) s = r)) /\
               (read X0 s = word 0
                ==> read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s = e0) /\
               (read X0 s = word 0xffffffff
                ==> ~(s2n_blinding_ignored_gcc13_O2
                        (read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112);
                      memory :> bytes(out,8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The EK contract implies the committed one (for the same parameters): the  *)
(* committed contract is the EK one for the ghost e0 = the code at the call. *)
(* ------------------------------------------------------------------------- *)

let S2N_PUBLIC_RANDOM_CONTRACT_EK_IMP = prove
 (`!f pc tga rpf sk ka kl (ko:num->K) tlsb ea el ev.
     s2n_public_random_contract_ek_gcc13_O2 f pc tga rpf sk ka kl ko tlsb
       ea el ev
     ==> s2n_public_random_contract_gcc13_O2 f pc tga rpf sk ka kl ko tlsb
           ea el ev`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_public_random_contract_ek_gcc13_O2;
              s2n_public_random_contract_gcc13_O2] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  W(fun (asl,w) ->
    let args = snd(strip_comb w) in
    let rr =
     `\(e:int32) (s:armstate).
        (read X0 s = word 0
         ==> read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
             e) /\
        (read X0 s = word 0xffffffff
         ==> ~(s2n_blinding_ignored_gcc13_O2
                (read (memory :> bytes32(word_add tlsb
                  (word tls_s2n_errno))) s)))`
    and gg =
     `\s:armstate. read (memory :> bytes32(word_add tlsb
                           (word tls_s2n_errno))) s` in
    MATCH_MP_TAC(ISPECL [el 0 args; el 1 args; el 2 args; rr; el 3 args; gg]
                        EK_ENSURES_GHOST)) THEN
  X_GEN_TAC `e0:int32` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`bound:int64`; `out:int64`; `m:num`;
    `returnaddress:int64`; `stackpointer:int64`; `e0:int32`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC (el 2 (snd(strip_comb(concl th)))) THEN
    CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN CONV_TAC TAUT;
                    ACCEPT_TAC th]));;
