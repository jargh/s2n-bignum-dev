(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The FAIR random generator: the contract rand_public_bytes_fair_contract   *)
(* of AWS-LC's RAND_public_bytes (that of s2n_get_public_random_data_spec.ml,*)
(* rand_public_bytes_contract, with one more clause) and the theorem of      *)
(* s2n_get_public_random_data for it, the callee of the fair variant of the  *)
(* theorem of s2n_server_hello_send (s2n_hssh_sh_fair_spec.ml).              *)
(*                                                                           *)
(* AUDIT NOTE (for CONTRACT_AUDIT.md). What is assumed of AWS-LC: a call of  *)
(* RAND_public_bytes with len = 32 that returns 1 does not write the one     *)
(* 32-byte value tls_hello_retry_request_random (the "random" of RFC 8446,   *)
(* 4.1.3 that marks a HelloRetryRequest) into the buffer. A real generator   *)
(* returns that value with probability 2^-256 per call; the clause is an     *)
(* assumption of the negligible-event kind, like the termination of the     *)
(* generator. It is used for the random of the ServerHello only (the other   *)
(* callers of s2n_get_public_random_data do not need it): without it the     *)
(* message in flight after s2n_server_hello_send is not a legal ServerHello  *)
(* (tls_srv_sh_ok asks the random to differ from that value, the receiver    *)
(* would read an HelloRetryRequest). The clause says nothing for other      *)
(* lengths and does not constrain a failing call.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_public_random_data_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The fair contract.                                                        *)
(* ------------------------------------------------------------------------- *)

let rand_public_bytes_fair_contract = new_definition
 `rand_public_bytes_fair_contract (f:int64) (ea:int64) (el:num) (ev:num)
     (sk:num) (ka:int64) (kl:num) (ko:num->K) <=>
    !buf len m stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        ALL (nonoverlapping (buf,val len))
            [word_sub stackpointer (word sk),sk; ka,kl; ea,el]
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [buf; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r m'. read X0 s = r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         ko m' = ko m /\
                         (word_zx r:int32 = word 1
                          ==> ?rnd. LENGTH rnd = val len /\
                                    (val len = 32
                                     ==> ~(rnd =
                                           tls_hello_retry_request_random)) /\
                                    read (memory :> bytelist(buf,val len)) s =
                                    rnd))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl);
                         memory :> bytes(buf,val len)])`;;

(* The fair contract is a contract of the generator: it implies the one of  *)
(* s2n_get_public_random_data_spec.ml (the extra clause is dropped).         *)

let RAND_PUBLIC_BYTES_FAIR_CONTRACT = prove
 (`!f ea el ev sk ka kl (ko:num->K).
     rand_public_bytes_fair_contract f ea el ev sk ka kl ko
     ==> rand_public_bytes_contract f ea el ev sk ka kl ko`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rand_public_bytes_fair_contract; rand_public_bytes_contract] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th0 ->
    FIRST_X_ASSUM(MP_TAC o SPECL [`buf:int64`; `len:int64`; `m:num`;
      `stackpointer:int64`; `returnaddress:int64`]) THEN
    ANTS_TAC THENL [ACCEPT_TAC th0; ALL_TAC]) THEN
  DISCH_THEN(fun th ->
    let q = el 2 (snd(strip_comb(concl th))) in
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC q THEN
    CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC th]) THEN
  GEN_TAC THEN BETA_TAC THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HSSH_GPRD_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!blob data size m pc returnaddress stackpointer tga rpf sk ka kl
   (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     rand_public_bytes_fair_contract rpf ea el ev sk ka kl ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 16)),sk + 16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(blob = word 0)
      ==> nonoverlapping (blob,12)
           (word_sub stackpointer (word(sk + 16)),sk + 16) /\
          (~(data = word 0)
           ==> ALL (nonoverlapping (data,val size))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 word_sub stackpointer (word(sk + 16)),sk + 16; ea,el;
                 ka,kl]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_get_public_random_data) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = blob /\
               (~(blob = word 0)
                ==> read (memory :> bytes64 blob) s = data /\
                    read (memory :> bytes32(word_add blob (word 8))) s =
                    size) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_RAND_public_bytes))) s =
               rpf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if blob = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes(ka,kl)) s = m
                else if data = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       ko m' = ko m /\
                       (if read X0 s = word 0
                        then ?rnd. LENGTH rnd = val size /\
                                   (val size = 32
                                    ==> ~(rnd =
                                          tls_hello_retry_request_random)) /\
                                   read (memory :> bytelist(data,val size))
                                        s = rnd
                        else read X0 s = word 0xffffffff /\
                             read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                             word S2N_ERR_RANDOM)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 16)),
                                      sk + 16);
                      memory :> bytes(data,val size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HSSH_GPRD_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HSSH_GPRD_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
