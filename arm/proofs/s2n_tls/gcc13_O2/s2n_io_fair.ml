(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The fair and the weak contracts of the receive and send callbacks of a    *)
(* connection, as SINGLE ensures statements, and the selectors by a flag.    *)
(*                                                                           *)
(* The committed contract of the receive callback                            *)
(* (s2n_connection_recv_stuffer_recv_contract_gcc13_O2) has two defects for  *)
(* the handshake driver. It lets a call fail with EAGAIN (errno 11, which    *)
(* the library reports as S2N_ERR_IO_BLOCKED) while the callback still has   *)
(* input: it only says that a failure leaves the input unchanged. A callback *)
(* is FAIR when a call with a positive length and some input left delivers   *)
(* at least one byte or fails with an errno other than EAGAIN: then a call   *)
(* that is blocked has nothing more to deliver. And it says nothing of the   *)
(* OTHER decoder of the region of the callback (io,iol): after a receive the *)
(* bytes sent, outp of the region, are unconstrained, whereas the driver     *)
(* needs them unchanged (the receive callback reads, it does not send). The  *)
(* committed contract of the send callback                                   *)
(* (s2n_connection_send_stuffer_send_contract_gcc13_O2) has the same two     *)
(* defects: it lets the callback fail with EAGAIN at any call (a send        *)
(* callback is FAIR when a call with a positive length sends at least one    *)
(* byte or fails with an errno other than EAGAIN), and it does not say that  *)
(* the bytes read, inp of the region, are unchanged.                         *)
(*                                                                           *)
(* The contracts take both decoders of the region, inp (the input still to   *)
(* be delivered) and outp (the output received so far), and the measure      *)
(* intr, in this order for the receive and for the send contract:            *)
(*   s2n_recv_weak_contract1 f n pc tga tlsb ea el ev eloc ctx io iol inp    *)
(*     outp intr: the committed contract with the clause that the call       *)
(*     leaves outp (the region) as it was;                                   *)
(*   s2n_recv_fair_contract1 (the same arguments): the weak contract with    *)
(*     the fair clause (a single ensures: a proof that calls the callback    *)
(*     needs both facts about the same return, and two ensures statements    *)
(*     about one run cannot be conjoined);                                   *)
(*   s2n_recv_contract_of1 fair f n pc tga tlsb ea el ev eloc ctx io iol inp *)
(*     outp intr: the weak contract if fair is false, the fair one if it is  *)
(*     true;                                                                 *)
(* and s2n_send_weak_contract1, s2n_send_fair_contract1 and                  *)
(* s2n_send_contract_of1 with the same arguments for the send callback       *)
(* (the committed contract with the clause that the call leaves inp as it    *)
(* was, and the fair clause). Each implies the committed contract            *)
(* (S2N_RECV_FAIR_CONTRACT1_PLAIN, S2N_RECV_WEAK_CONTRACT1_PLAIN,            *)
(* S2N_RECV_CONTRACT_OF1_PLAIN and the three of the send contract), the     *)
(* fair one the weak one (S2N_RECV_FAIR_CONTRACT1_WEAK,                      *)
(* S2N_SEND_FAIR_CONTRACT1_WEAK).                                            *)
(*                                                                           *)
(* The fair variants of the statements of the receive chain                  *)
(* (s2n_connection_recv_stuffer_fair_spec.ml, s2n_read_in_bytes_fair_spec.ml,*)
(* s2n_recv_buffer_in_fair_spec.ml) are made by fair_variant of this file:   *)
(* the committed statement with two more variables outp:num->byte list and   *)
(* fair:bool (in this order, after the variables of the committed            *)
(* statement), the hypothesis that the committed contract of the callback    *)
(* holds replaced by s2n_recv_contract_of1 fair .. inp outp intr, the        *)
(* conjunct outp(read (memory :> bytes(io,iol)) s) = outp st added at the    *)
(* end of the postcondition, and the postcondition changed by the export of  *)
(* the statement (what a blocked receive leaves of the input of a fair       *)
(* callback). They are not weaker than the committed statements (their       *)
(* hypothesis is stronger and their postcondition too).                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_send_stuffer_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The weak receive callback: the committed contract, and the call leaves    *)
(* the bytes sent (outp of the region) as they were.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_recv_weak_contract1 = new_definition
 `s2n_recv_weak_contract1
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (eloc:int64) (ctx:int64) (io:int64) (iol:num)
    (inp:num->byte list) (outp:num->byte list) (intr:num->num) <=>
  !buf len st returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol; buf,val len] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          eloc,4; io,iol; buf,val len] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          io,iol; buf,val len] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          buf,val len] /\
     ALL (nonoverlapping (buf,val len))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ctx /\ read X1 s = buf /\ read W2 s = len /\
               read (memory :> bytes32 eloc) s = word 0 /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               ((?k. k <= val len /\ k <= LENGTH(inp st) /\ k < 2 EXP 31 /\
                     read W0 s = word k /\
                     read (memory :> bytelist(buf,k)) s =
                     SUB_LIST(0,k) (inp st) /\
                     inp(read (memory :> bytes(io,iol)) s) =
                     SUB_LIST(k,LENGTH(inp st) - k) (inp st)) \/
                (bit 31 (read W0 s) /\
                 inp(read (memory :> bytes(io,iol)) s) = inp st /\
                 (read (memory :> bytes32 eloc) s = word 4
                  ==> intr(read (memory :> bytes(io,iol)) s) < intr st))) /\
               outp(read (memory :> bytes(io,iol)) s) = outp st)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(buf,val len);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The fair receive callback: when it is asked for something (val len is not *)
(* 0) and has input (inp st is not empty) it delivers at least a byte or     *)
(* fails with an errno other than EAGAIN.                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_recv_fair_contract1 = new_definition
 `s2n_recv_fair_contract1
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (eloc:int64) (ctx:int64) (io:int64) (iol:num)
    (inp:num->byte list) (outp:num->byte list) (intr:num->num) <=>
  !buf len st returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol; buf,val len] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          eloc,4; io,iol; buf,val len] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          io,iol; buf,val len] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          buf,val len] /\
     ALL (nonoverlapping (buf,val len))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ctx /\ read X1 s = buf /\ read W2 s = len /\
               read (memory :> bytes32 eloc) s = word 0 /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               ((?k. k <= val len /\ k <= LENGTH(inp st) /\ k < 2 EXP 31 /\
                     read W0 s = word k /\
                     read (memory :> bytelist(buf,k)) s =
                     SUB_LIST(0,k) (inp st) /\
                     inp(read (memory :> bytes(io,iol)) s) =
                     SUB_LIST(k,LENGTH(inp st) - k) (inp st)) \/
                (bit 31 (read W0 s) /\
                 inp(read (memory :> bytes(io,iol)) s) = inp st /\
                 (read (memory :> bytes32 eloc) s = word 4
                  ==> intr(read (memory :> bytes(io,iol)) s) < intr st))) /\
               outp(read (memory :> bytes(io,iol)) s) = outp st /\
               (~(val len = 0) /\ ~(inp st = [])
                ==> (?k. 1 <= k /\ k <= val len /\ k < 2 EXP 31 /\
                           read W0 s = word k) \/
                    (bit 31 (read W0 s) /\
                     ~(read (memory :> bytes32 eloc) s = word 11))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(buf,val len);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The weak send callback: the committed contract, and the call leaves the   *)
(* bytes read (inp of the region) as they were.                              *)
(* ------------------------------------------------------------------------- *)

let s2n_send_weak_contract1 = new_definition
 `s2n_send_weak_contract1
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (eloc:int64) (ctx:int64) (io:int64) (iol:num)
    (inp:num->byte list) (outp:num->byte list) (intr:num->num) <=>
  !buf len data st returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     LENGTH data = val len /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol; buf,val len] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          eloc,4; io,iol; buf,val len] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          io,iol; buf,val len] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          buf,val len]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ctx /\ read X1 s = buf /\ read W2 s = len /\
               read (memory :> bytelist(buf,val len)) s = data /\
               read (memory :> bytes32 eloc) s = word 0 /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               ((?k. k <= val len /\ k < 2 EXP 31 /\
                     (~(len = word 0) ==> ~(k = 0)) /\
                     read W0 s = word k /\
                     outp(read (memory :> bytes(io,iol)) s) =
                     APPEND (outp st) (SUB_LIST(0,k) data)) \/
                (bit 31 (read W0 s) /\
                 outp(read (memory :> bytes(io,iol)) s) = outp st /\
                 (read (memory :> bytes32 eloc) s = word 4
                  ==> intr(read (memory :> bytes(io,iol)) s) < intr st))) /\
               inp(read (memory :> bytes(io,iol)) s) = inp st)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The fair send callback: when it is asked for something (val len is not 0) *)
(* it sends at least a byte or fails with an errno other than EAGAIN.        *)
(* ------------------------------------------------------------------------- *)

let s2n_send_fair_contract1 = new_definition
 `s2n_send_fair_contract1
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (eloc:int64) (ctx:int64) (io:int64) (iol:num)
    (inp:num->byte list) (outp:num->byte list) (intr:num->num) <=>
  !buf len data st returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     LENGTH data = val len /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol; buf,val len] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          eloc,4; io,iol; buf,val len] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          io,iol; buf,val len] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          buf,val len]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ctx /\ read X1 s = buf /\ read W2 s = len /\
               read (memory :> bytelist(buf,val len)) s = data /\
               read (memory :> bytes32 eloc) s = word 0 /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               ((?k. k <= val len /\ k < 2 EXP 31 /\
                     (~(len = word 0) ==> ~(k = 0)) /\
                     read W0 s = word k /\
                     outp(read (memory :> bytes(io,iol)) s) =
                     APPEND (outp st) (SUB_LIST(0,k) data)) \/
                (bit 31 (read W0 s) /\
                 outp(read (memory :> bytes(io,iol)) s) = outp st /\
                 (read (memory :> bytes32 eloc) s = word 4
                  ==> intr(read (memory :> bytes(io,iol)) s) < intr st))) /\
               inp(read (memory :> bytes(io,iol)) s) = inp st /\
               (~(val len = 0)
                ==> (?k. 1 <= k /\ k <= val len /\ k < 2 EXP 31 /\
                           read W0 s = word k) \/
                    (bit 31 (read W0 s) /\
                     ~(read (memory :> bytes32 eloc) s = word 11))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The selectors: the weak contract, or the fair one if the flag holds.      *)
(* ------------------------------------------------------------------------- *)

let s2n_recv_contract_of1 = new_definition
 `s2n_recv_contract_of1 (fair:bool)
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (eloc:int64) (ctx:int64) (io:int64) (iol:num)
    (inp:num->byte list) (outp:num->byte list) (intr:num->num) <=>
    if fair then s2n_recv_fair_contract1 f n pc tga tlsb ea el ev eloc ctx io
                   iol inp outp intr
    else s2n_recv_weak_contract1 f n pc tga tlsb ea el ev eloc ctx io iol
           inp outp intr`;;

let s2n_send_contract_of1 = new_definition
 `s2n_send_contract_of1 (fair:bool)
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (eloc:int64) (ctx:int64) (io:int64) (iol:num)
    (inp:num->byte list) (outp:num->byte list) (intr:num->num) <=>
    if fair then s2n_send_fair_contract1 f n pc tga tlsb ea el ev eloc ctx io
                   iol inp outp intr
    else s2n_send_weak_contract1 f n pc tga tlsb ea el ev eloc ctx io iol
           inp outp intr`;;

(* ------------------------------------------------------------------------- *)
(* Each contract implies the committed one, and the fair one the weak one.   *)
(* ------------------------------------------------------------------------- *)

let s2n_io_weakening_tac =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC_ALL o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC (el 2 (snd(strip_comb(concl th)))) THEN
    CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN CONV_TAC TAUT;
                    ACCEPT_TAC th]);;

let S2N_RECV_FAIR_CONTRACT1_PLAIN = prove
 (`!f n pc tga tlsb ea el ev eloc ctx io iol inp outp intr.
     s2n_recv_fair_contract1 f n pc tga tlsb ea el ev eloc ctx io iol inp
       outp intr
     ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 f n pc tga tlsb
           ea el ev eloc ctx io iol inp intr`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_recv_fair_contract1;
              s2n_connection_recv_stuffer_recv_contract_gcc13_O2] THEN
  s2n_io_weakening_tac);;

let S2N_RECV_WEAK_CONTRACT1_PLAIN = prove
 (`!f n pc tga tlsb ea el ev eloc ctx io iol inp outp intr.
     s2n_recv_weak_contract1 f n pc tga tlsb ea el ev eloc ctx io iol inp
       outp intr
     ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 f n pc tga tlsb
           ea el ev eloc ctx io iol inp intr`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_recv_weak_contract1;
              s2n_connection_recv_stuffer_recv_contract_gcc13_O2] THEN
  s2n_io_weakening_tac);;

let S2N_RECV_FAIR_CONTRACT1_WEAK = prove
 (`!f n pc tga tlsb ea el ev eloc ctx io iol inp outp intr.
     s2n_recv_fair_contract1 f n pc tga tlsb ea el ev eloc ctx io iol inp
       outp intr
     ==> s2n_recv_weak_contract1 f n pc tga tlsb ea el ev eloc ctx io iol inp
           outp intr`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_recv_fair_contract1; s2n_recv_weak_contract1] THEN
  s2n_io_weakening_tac);;

let S2N_SEND_FAIR_CONTRACT1_PLAIN = prove
 (`!f n pc tga tlsb ea el ev eloc ctx io iol inp outp intr.
     s2n_send_fair_contract1 f n pc tga tlsb ea el ev eloc ctx io iol inp
       outp intr
     ==> s2n_connection_send_stuffer_send_contract_gcc13_O2 f n pc tga tlsb
           ea el ev eloc ctx io iol outp intr`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_send_fair_contract1;
              s2n_connection_send_stuffer_send_contract_gcc13_O2] THEN
  s2n_io_weakening_tac);;

let S2N_SEND_WEAK_CONTRACT1_PLAIN = prove
 (`!f n pc tga tlsb ea el ev eloc ctx io iol inp outp intr.
     s2n_send_weak_contract1 f n pc tga tlsb ea el ev eloc ctx io iol inp
       outp intr
     ==> s2n_connection_send_stuffer_send_contract_gcc13_O2 f n pc tga tlsb
           ea el ev eloc ctx io iol outp intr`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_send_weak_contract1;
              s2n_connection_send_stuffer_send_contract_gcc13_O2] THEN
  s2n_io_weakening_tac);;

let S2N_SEND_FAIR_CONTRACT1_WEAK = prove
 (`!f n pc tga tlsb ea el ev eloc ctx io iol inp outp intr.
     s2n_send_fair_contract1 f n pc tga tlsb ea el ev eloc ctx io iol inp
       outp intr
     ==> s2n_send_weak_contract1 f n pc tga tlsb ea el ev eloc ctx io iol inp
           outp intr`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_send_fair_contract1; s2n_send_weak_contract1] THEN
  s2n_io_weakening_tac);;

let S2N_RECV_CONTRACT_OF1_PLAIN = prove
 (`!fair f n pc tga tlsb ea el ev eloc ctx io iol inp outp intr.
     s2n_recv_contract_of1 fair f n pc tga tlsb ea el ev eloc ctx io iol inp
       outp intr
     ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 f n pc tga tlsb
           ea el ev eloc ctx io iol inp intr`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_recv_contract_of1] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[S2N_RECV_FAIR_CONTRACT1_PLAIN; S2N_RECV_WEAK_CONTRACT1_PLAIN]);;

let S2N_SEND_CONTRACT_OF1_PLAIN = prove
 (`!fair f n pc tga tlsb ea el ev eloc ctx io iol inp outp intr.
     s2n_send_contract_of1 fair f n pc tga tlsb ea el ev eloc ctx io iol inp
       outp intr
     ==> s2n_connection_send_stuffer_send_contract_gcc13_O2 f n pc tga tlsb
           ea el ev eloc ctx io iol outp intr`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_send_contract_of1] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[S2N_SEND_FAIR_CONTRACT1_PLAIN; S2N_SEND_WEAK_CONTRACT1_PLAIN]);;

(* ------------------------------------------------------------------------- *)
(* The fair variants of the statements of the receive chain: fair_variant    *)
(* export stmt is the statement with two more variables outp:num->byte list  *)
(* and fair:bool (in this order, the last), the hypothesis that the          *)
(* committed contract of the receive callback holds replaced by              *)
(* s2n_recv_contract_of1 fair (with inp, outp and intr), the conjunct that   *)
(* the call leaves outp of the region (io,iol) as it was (outp st, st the    *)
(* variable of the contents of the region) at the end of the postcondition,  *)
(* and the postcondition changed by export fair outp post (a function of the *)
(* variables fair and outp and of the body of the postcondition, which adds  *)
(* the conjunct that the statement gives about the input of a callback that  *)
(* was blocked). fair_append_conj t c appends the conjunct c to the end of   *)
(* the chain of conjuncts t; fair_replace p f t replaces the first           *)
(* (outermost) subterm of t that satisfies p by f of it.                     *)
(* ------------------------------------------------------------------------- *)

let fair_hyp (fair:term) (outp:term) (tm:term) : term =
  let plain = `s2n_connection_recv_stuffer_recv_contract_gcc13_O2` in
  let sel = mk_comb(`s2n_recv_contract_of1`,fair) in
  let rec go t =
    match t with
      Comb(l,r) ->
        let h,args = strip_comb t in
        if h = plain && length args = 14 then
          list_mk_comb(sel,butlast args @ [outp; last args])
        else mk_comb(go l,go r)
    | Abs(v,b) -> mk_abs(v,go b)
    | _ -> t in
  go tm;;

let rec fair_append_conj (t:term) (c:term) : term =
  if is_conj t then mk_conj(lhand t,fair_append_conj (rand t) c)
  else mk_conj(t,c);;

let rec fair_replace (p:term->bool) (f:term->term) (t:term) : term =
  if p t then f t else
  match t with
    Comb(l,r) -> mk_comb(fair_replace p f l,fair_replace p f r)
  | Abs(v,b) -> mk_abs(v,fair_replace p f b)
  | _ -> t;;

let fair_variant (export:term->term->term->term) (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let outp = variant (vs @ variables stmt) `outp:num->byte list` in
  let fair = variant (outp :: vs @ variables stmt) `fair:bool` in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  if length args <> 4 || not(is_const c && fst(dest_const c) = "ensures")
  then failwith "fair_variant: not an ensures statement" else
  let sq,qb = dest_abs(el 2 args) in
  let kept = vsubst [sq,`s:armstate`; outp,`outp:num->byte list`]
   `(outp:num->byte list)(read (memory :> bytes(io:int64,iol:num)) s) =
    outp(st:num)` in
  list_mk_forall(vs @ [outp; fair],
    mk_imp(fair_hyp fair outp hyp,
           list_mk_comb(c,[el 0 args; el 1 args;
                           mk_abs(sq,mk_conj(export fair outp qb,kept));
                           el 3 args])));;
