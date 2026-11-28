(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_create_wildcard_hostname(hostname, wildcard) in the image: the        *)
(* wildcard name that matches a host name in certificates, for the structs   *)
(* s2n_stuffer at hostname and wildcard (as in s2n_stuffer_init_spec.ml).    *)
(* With l the bytes of the host name left to read in hostname (from its     *)
(* read cursor hrc to its write cursor hwc), s2n_stuffer_skip_to_char moves  *)
(* the read cursor of hostname to the first "." (byte 46) of l. If l has no *)
(* ".", the result is 0 and wildcard is unchanged. Otherwise "*" (byte 42)   *)
(* is written to wildcard with s2n_stuffer_write_uint8, and then the rest of *)
(* l from its first "." with s2n_stuffer_copy: the bytes written at the old  *)
(* write cursor wwc of wildcard are s2n_cwh_wildcard_gcc13_O2 l below, the   *)
(* first label of the name (the bytes before its first dot) replaced by "*", *)
(* and the result is 0 (the sign of the result of s2n_stuffer_copy). In both *)
(* cases the read cursor of hostname ends at hwc, and the read cursor of     *)
(* wildcard does not change. It uses 32 bytes of stack for its frame and 160 *)
(* more for its callees.                                                     *)
(*                                                                           *)
(* The function is static, and its caller s2n_conn_find_name_matching_certs  *)
(* gives it stuffers that are not NULL, whose data pointers are not NULL,    *)
(* with room in wildcard for "*" and all of l; the statement assumes this    *)
(* (so the writers do not fail), and the invariants of valid stuffers that   *)
(* the callees need.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_to_char_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_create_wildcard_hostname"; "got_memmove"];;

(* The wildcard name for the host name l: "*" and the bytes of l from its    *)
(* first ".", when l has one                                                 *)

let s2n_cwh_wildcard_gcc13_O2 = new_definition
 `s2n_cwh_wildcard_gcc13_O2 (l:byte list) =
    CONS (word 42)
     (SUB_LIST(s2n_stc_index (word 46) l,
               LENGTH l - s2n_stc_index (word 46) l) l)`;;

let S2N_CREATE_WILDCARD_HOSTNAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!h w hdata hrc hwc l wdata wsize wwc whwm wfl pc returnaddress
   stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(h = word 0) /\ ~(w = word 0) /\ ~(hdata = word 0) /\
     ~(wdata = word 0) /\
     val hrc <= val hwc /\ val hdata + val hwc <= 2 EXP 64 /\
     val wwc + 1 + (val hwc - val hrc) <= val wsize /\
     val wdata + val wsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 192),192))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALLPAIRS nonoverlapping [h,40; w,40]
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size; ea,el] /\
     nonoverlapping (h,40) (w,40) /\
     ALL (nonoverlapping (word_add hdata (word(val hrc)),val hwc - val hrc))
      [word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size;
       h,40; w,40] /\
     ALL (nonoverlapping (wdata,val wsize))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size; ea,el;
       h,40; w,40; word_add hdata (word(val hrc)),val hwc - val hrc]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_create_wildcard_hostname) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = h /\ read X1 s = w /\
               read (memory :> bytes64 h) s = hdata /\
               read (memory :> bytes32(word_add h (word 24))) s = hrc /\
               read (memory :> bytes32(word_add h (word 28))) s = hwc /\
               read (memory :> bytelist(word_add hdata (word(val hrc)),
                                        val hwc - val hrc)) s = l /\
               read (memory :> bytes64 w) s = wdata /\
               read (memory :> bytes32(word_add w (word 8))) s = wsize /\
               read (memory :> bytes32(word_add w (word 28))) s = wwc /\
               read (memory :> bytes32(word_add w (word 32))) s = whwm /\
               read (memory :> bytes8(word_add w (word 36))) s = wfl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add h (word 24))) s = hwc /\
               (if s2n_stc_index (word 46) l = LENGTH l
                then read (memory :> bytes32(word_add w (word 28))) s = wwc
                else
                  read (memory :> bytes32(word_add w (word 28))) s =
                  word(val wwc + LENGTH(s2n_cwh_wildcard_gcc13_O2 l)) /\
                  read (memory :> bytelist(word_add wdata (word(val wwc)),
                         LENGTH(s2n_cwh_wildcard_gcc13_O2 l))) s =
                  s2n_cwh_wildcard_gcc13_O2 l))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add h (word 24),4);
                      memory :> bytes(word_add w (word 28),8);
                      memory :> bytes(word_add wdata (word(val wwc)),
                                      1 + (val hwc - val hrc));
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 192),
                                      192)])`;;

let S2N_CREATE_WILDCARD_HOSTNAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CREATE_WILDCARD_HOSTNAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
