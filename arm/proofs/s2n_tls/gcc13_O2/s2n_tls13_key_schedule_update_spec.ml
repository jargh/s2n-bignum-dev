(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_key_schedule_update(conn) in the image runs the TLS 1.3 key     *)
(* schedule of the struct s2n_connection at conn:                            *)
(*                                                                           *)
(*  - if conn is NULL, the error S2N_ERR_NULL is reported and the result is  *)
(*    -1;                                                                    *)
(*  - otherwise, if the protocol version of the connection, as               *)
(*    s2n_connection_get_protocol_version(conn) computes it (see its spec    *)
(*    file for the fields), is at most TLS 1.2 (33), the result is 0;        *)
(*  - otherwise the key schedule of the mode of the connection (the 32-bit   *)
(*    mode at s2n_connection__mode, 0 for the server and 1 for the client,   *)
(*    which the statement assumes it is) is called with conn, through the    *)
(*    entry of that index of the table key_schedules of function pointers in *)
(*    the writable data; the loader's relocations set the two entries to     *)
(*    s2n_server_key_schedule and s2n_client_key_schedule, which the         *)
(*    precondition states. The result is 0 if the key schedule returned 0    *)
(*    (in w0) and -1 otherwise. The code reports S2N_ERR_NULL for a NULL     *)
(*    entry, which the relocated table does not have.                        *)
(*                                                                           *)
(* The key schedules, which are not proved yet, are stated as the hypothesis *)
(* s2n_key_schedule_contract_gcc13_O2 below, of a fixed form whose behaviour *)
(* is a parameter: the precondition P, the postcondition Q on the result and *)
(* the state, the regions ws of memory that may change, the size n of the    *)
(* stack window and the regions nl that the window must avoid. A theorem of  *)
(* a key schedule would give an instance, with ws the union of the regions   *)
(* of its frame. The statement assumes that P and every Q r are kept by      *)
(* changes of the registers and of the 32 bytes of the frame of the function *)
(* (s2n_key_schedule_update_kept_gcc13_O2), as conjunctions of facts about   *)
(* memory apart from that frame are (the lemmas KEPT_CONJ and KEPT_BYTES     *)
(* below). The postcondition is then Q r for the result r of the key         *)
(* schedule.                                                                 *)
(*                                                                           *)
(* The frame is conditional: for a NULL conn the 32 bytes of the frame of    *)
(* the function and the thread-local block are written, for a version up to  *)
(* TLS 1.2 only the frame, and for TLS 1.3 the frame, the n bytes of the     *)
(* window of the key schedule below it and the regions ws.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_version_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_key_schedule_update"; "s2n_server_key_schedule";
   "s2n_client_key_schedule"; "data_key_schedules"; "s2n_connection__mode";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The contract of a key schedule at f for the connection conn: for any      *)
(* 16-byte aligned stack pointer whose window of n bytes below it is apart   *)
(* from the regions nl, called with conn in x0 in a state with P, it returns *)
(* with Q r for its result r in w0, having changed only the registers that   *)
(* the ABI allows, x18, x30, the window and the regions ws.                  *)
(* ------------------------------------------------------------------------- *)

let s2n_key_schedule_contract_gcc13_O2 = new_definition
 `s2n_key_schedule_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (conn:int64) (nl:(int64#num)list)
    (ws:(int64#num)list) (P:armstate->bool) (Q:int32->armstate->bool) <=>
  !returnaddress stackpointer.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n)) nl
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               P s)
          (\s. read PC s = returnaddress /\ Q (read W0 s) s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) ws))`;;

(* ------------------------------------------------------------------------- *)
(* A predicate J on states is kept by the changes that the function makes    *)
(* around the call of the key schedule: of the registers (the ones that the  *)
(* ABI lets a callee change, the stack pointer, x19, x29 and x30) and of the *)
(* 32 bytes of its frame below the stack pointer sp of its entry.            *)
(* ------------------------------------------------------------------------- *)

let s2n_key_schedule_update_kept_gcc13_O2 = new_definition
 `s2n_key_schedule_update_kept_gcc13_O2 (sp:int64) (J:armstate->bool) <=>
  !s s'. J s /\
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [SP; X19; X29; X30] ,,
          MAYCHANGE [memory :> bytes(word_sub sp (word 32),32)]) s s'
         ==> J s'`;;

(* ------------------------------------------------------------------------- *)
(* For callers: conjunctions of kept predicates are kept (CONJ), and so is   *)
(* any predicate of the bytes of a region apart from the frame (BYTES).      *)
(* ------------------------------------------------------------------------- *)

let S2N_KEY_SCHEDULE_UPDATE_KEPT_CONJ = prove
 (`!sp (J1:armstate->bool) J2.
     s2n_key_schedule_update_kept_gcc13_O2 sp J1 /\
     s2n_key_schedule_update_kept_gcc13_O2 sp J2
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp (\s. J1 s /\ J2 s)`,
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN MESON_TAC[]);;

let S2N_KEY_SCHEDULE_UPDATE_KEPT_BYTES = prove
 (`!sp a l (f:num->bool).
     nonoverlapping (a,l) (word_sub sp (word 32),32)
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp
           (\s. f(read (memory :> bytes(a,l)) s))`,
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,num)component) R1 R2.
         (!s s'. R1 s s' ==> read c s' = read c s) /\
         (!s s'. R2 s s' ==> read c s' = read c s)
         ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
      REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  MATCH_MP_TAC(MESON[]
   `((R:armstate->armstate->bool) s s' ==>
     read (c:(armstate,num)component) s' = read c s)
    ==> ((f:num->bool)(read c s) /\ R s s' ==> f(read c s'))`) THEN
  SPEC_TAC(`s':armstate`,`s':armstate`) THEN
  SPEC_TAC(`s:armstate`,`s:armstate`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn actual mode cv sv n nl ws P Q pc returnaddress stackpointer tga
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 32),32)) /\
     (~(conn = word 0) /\
      33 < val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
      ==> val mode <= 1 /\
          (mode = word 0
           ==> s2n_key_schedule_contract_gcc13_O2
                 (word(pc + s2n_server_key_schedule)) n pc conn nl ws P Q) /\
          (mode = word 1
           ==> s2n_key_schedule_contract_gcc13_O2
                 (word(pc + s2n_client_key_schedule)) n pc conn nl ws P Q) /\
          s2n_key_schedule_update_kept_gcc13_O2 stackpointer P /\
          (!r. s2n_key_schedule_update_kept_gcc13_O2 stackpointer (Q r)) /\
          nonoverlapping (word_sub stackpointer (word(n + 32)),n + 32)
                         (word pc,libs2n_size) /\
          ALL (nonoverlapping (word_sub stackpointer (word(n + 32)),n + 32))
              nl /\
          ALL (nonoverlapping (word_sub stackpointer (word(n + 32)),n + 32))
              ws /\
          ALL (nonoverlapping (word pc,libs2n_size)) ws)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_key_schedule_update) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    actual /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__server_protocol_version))) s =
                    sv) /\
               read (memory :> bytes64(word(pc + data_key_schedules))) s =
               word(pc + s2n_server_key_schedule) /\
               read (memory :> bytes64(word(pc + data_key_schedules + 8))) s =
               word(pc + s2n_client_key_schedule) /\
               P s /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if 33 < val(s2n_connection_protocol_version_gcc13_O2
                                  actual mode cv sv) then
                  ?r. Q r s /\
                      read X0 s = (if r = word 0 then word 0
                                   else word 0xffffffff)
                else read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word 32),32);
                   memory :> bytes(tlsb,libs2n_tls_size)]
            else if 33 < val(s2n_connection_protocol_version_gcc13_O2
                              actual mode cv sv)
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word(n + 32)),n + 32)] ,,
                 MAYCHANGE (MAP (\r. memory :> bytes r) ws)
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32)]))`;;

let S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
