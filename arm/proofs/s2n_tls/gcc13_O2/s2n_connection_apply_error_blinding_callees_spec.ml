(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The callees of s2n_connection_apply_error_blinding that have no proof:    *)
(*                                                                           *)
(*  - nanosleep (the C library), as a contract in the style of contracts.ml: *)
(*    called through its PLT stub with a valid time, it returns 0 (the       *)
(*    sleep completes: a call that is interrupted, which the code of the     *)
(*    error blinding repeats with the time that is left, is not modelled),   *)
(*    changing only the remaining-time structure and its own stack;          *)
(*  - s2n_public_random(bound, out) of the image, as a contract of a fixed   *)
(*    form (s2n_public_random_contract_gcc13_O2 below, taking the address f  *)
(*    of the function first, as the other contracts of the image do), which  *)
(*    the callers take as an antecedent of their statements: for a bound     *)
(*    that is not positive (as a signed 64-bit number) it reports            *)
(*    S2N_ERR_SAFETY and returns -1; otherwise it draws 64-bit numbers of    *)
(*    random bytes (s2n_get_public_random_data, i.e. RAND_public_bytes of    *)
(*    AWS-LC with the contract of s2n_get_public_random_data_spec.ml, in a   *)
(*    blob on its stack) until one is below the largest multiple of bound    *)
(*    that fits in 64 bits (the rejection that keeps the result uniform),    *)
(*    and stores that number modulo bound at out and returns 0; if the       *)
(*    generator fails it returns -1. The contract says that the result is    *)
(*    -1 or 0 with a number below the bound at out, and that AWS-LC's region *)
(*    (ka,kl) may change but its objects keep their abstract values (a       *)
(*    decoder ko of the region, as in s2n_get_public_random_data_spec.ml).   *)
(*    THIS CONTRACT CANNOT BE DISCHARGED (it has no discharge lemma, and     *)
(*    contract_report lists it as such): the contract of RAND_public_bytes   *)
(*    lets the generator choose its bytes at each call (CRYPTO_CONTRACTS.md, *)
(*    principle 5), and a contract says that the function returns, which     *)
(*    the rejection loop does only if the generator does not go on for ever  *)
(*    returning numbers that are rejected (which has probability 0 for a     *)
(*    real generator): termination is not provable from that contract. A     *)
(*    final claim that rests on it (through the contract of s2n_connection_  *)
(*    apply_error_blinding, s2n_blinding_contract_gcc13_O2) therefore needs  *)
(*    the hypothesis that the generator does not return rejected numbers for *)
(*    ever. The function uses 96 bytes of stack for its frame and, below it, *)
(*    the 16 bytes of s2n_get_public_random_data and the sk bytes that the   *)
(*    generator may use.                                                     *)
(*                                                                           *)
(* The other callees of the function are proved: s2n_error_get_type,         *)
(* s2n_stuffer_wipe, s2n_atomic_flag_set, s2n_connection_calculate_blinding  *)
(* (s2n_connection_calculate_blinding_spec.ml), s2n_timer_start and          *)
(* s2n_calculate_stacktrace.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_public_random_data_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_public_random"; "got_nanosleep"; "got_RAND_public_bytes";
   "libs2n_data"; "libs2n_data_size"; "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* nanosleep(req, rmn) at f, with the region (ea,el) of contents ev as the   *)
(* contracts of contracts.ml, and sk bytes of stack: for a valid request     *)
(* (the 64-bit seconds at req not above 2^63 - 1 and the 64-bit nanoseconds  *)
(* at req + 8 below 10^9), the result is 0, and only the 16 bytes at rmn     *)
(* (which may be those at req: the remaining time) and the stack change.     *)
(* ------------------------------------------------------------------------- *)

let nanosleep_contract = new_definition
 `nanosleep_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num) <=>
    !req rmn sec nsec returnaddress stackpointer.
        aligned 16 stackpointer /\
        val sec < 2 EXP 63 /\ val nsec < 1000000000 /\
        ALL (nonoverlapping (word_sub stackpointer (word sk),sk))
            [ea,el; req,16; rmn,16] /\
        ALL (nonoverlapping (req,16)) [ea,el] /\
        ALL (nonoverlapping (rmn,16)) [ea,el]
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [req; rmn] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes64 req) s = sec /\
                  read (memory :> bytes64(word_add req (word 8))) s = nsec)
             (\s. read PC s = returnaddress /\ read X0 s = word 0)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(rmn,16);
                         memory :> bytes(word_sub stackpointer (word sk),
                                         sk)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_public_random(bound, out) at f, for the environment   *)
(* of the image at pc (the GOT slots tga of __tls_get_addr and rpf of        *)
(* RAND_public_bytes, the thread-local block at tlsb, the region (ea,el) of  *)
(* contents ev, AWS-LC's region (ka,kl) with the decoder ko), with the       *)
(* contracts of the library functions that it relies on as hypotheses and    *)
(* sk bytes of stack for the generator: see the header comment (it is NOT    *)
(* provable, and is an antecedent of the statements of its callers).         *)
(* ------------------------------------------------------------------------- *)

let s2n_public_random_contract_gcc13_O2 = new_definition
 `s2n_public_random_contract_gcc13_O2
    (f:int64) (pc:num) (tga:int64) (rpf:int64) (sk:num) (ka:int64) (kl:num)
    (ko:num->K) (tlsb:int64) (ea:int64) (el:num) (ev:num) <=>
  !bound out m returnaddress stackpointer.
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
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = bound /\ read X1 s = out /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_RAND_public_bytes))) s =
               rpf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\ ko m' = ko m) /\
               (if ival bound <= &0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = word 0xffffffff \/
                  read X0 s = word 0 /\
                  ?r. val r < val bound /\
                      read (memory :> bytes64 out) s = r))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112);
                      memory :> bytes(out,8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;
