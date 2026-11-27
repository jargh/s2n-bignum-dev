(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_is_missing(ext, conn) in the image: what happens when an    *)
(* extension of the extension type at ext (the struct s2n_extension_type of  *)
(* s2n_extension_send_spec.ml) was not received for the struct               *)
(* s2n_connection at conn.                                                   *)
(*                                                                           *)
(* If ext, its if_missing pointer or conn is NULL, the error S2N_ERR_NULL is *)
(* reported and the result is -1. The internal id of the extension is        *)
(* computed as s2n_extension_supported_iana_value_to_id does it (inlined, as *)
(* in s2n_extension_send); for an unsupported type the error                 *)
(* S2N_ERR_UNRECOGNIZED_EXTENSION is reported and the result is -1. Nothing  *)
(* is done and the result is 0 for a response (bit 0 of the byte at          *)
(* s2n_extension_type__is_response) whose request was not sent (the bit of   *)
(* its id clear in the 21-bit bitmap of the requests sent, the 3 bytes at    *)
(* s2n_connection__extension_requests_sent) and if the actual protocol       *)
(* version of the connection is below the minimum version of the type.       *)
(* Otherwise the if_missing callback is called with conn, and the result is  *)
(* 0 if it succeeds and -1 if it fails (a negative result, with s2n_errno as *)
(* the callback set it).                                                     *)
(*                                                                           *)
(* The callback is called through the pointer of the extension type, so the  *)
(* statement is generic in it: its behaviour is given by the contract below, *)
(* of the same form as that of the recv callbacks of                         *)
(* s2n_extension_recv_spec.ml without the stuffer: from the bytes cc of the  *)
(* connection and the contents cw of a region (wa,wl) that it may write, it  *)
(* succeeds or not as the boolean b says, leaves the contents cw' in the     *)
(* region, and on failure sets s2n_errno to err. It uses 16 bytes of stack   *)
(* for its frame and 256 more for the callback.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;

let () = ignore(layout "s2n_extension_type__if_missing");;
let () = ignore(layout "s2n_connection__extension_requests_sent");;

(* ------------------------------------------------------------------------- *)
(* The contract of an if_missing callback at f, for the struct              *)
(* s2n_connection at conn whose bytes are cc and the region (wa,wl) whose    *)
(* contents are cw: called with conn in x0, it returns a negative value (bit *)
(* 31 of w0) exactly if b is false, with s2n_errno set to err in that case,  *)
(* and leaves the contents cw' in the region; it may change only the region, *)
(* s2n-tls's thread-local variables and n bytes of stack. It may rely on the *)
(* environment of the error reports and of memmove and memset.               *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_is_missing_if_missing_contract_gcc13_O2 = new_definition
 `s2n_extension_is_missing_if_missing_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (conn:int64) (cc:num)
    (wa:int64) (wl:num) (cw:num) (b:bool) (cw':num) (err:num) <=>
  !returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size; wa,wl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size; wa,wl] /\
     ALL (nonoverlapping (wa,wl))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes(wa,wl)) s = cw /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (bit 31 (read W0 s) <=> ~b) /\
               (~b
                ==> read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word err) /\
               read (memory :> bytes(wa,wl)) s = cw')
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(wa,wl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ext conn iana resp minv mfn cc av snt wa wl cw b cw' err
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(mfn = word 0)
      ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2 mfn 256 pc
           tga mmf msf tlsb ea el ev conn cc wa wl cw b cw' err) /\
     ALL (nonoverlapping (word_sub stackpointer (word 272),272))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(ext = word 0)
      ==> ALL (nonoverlapping (ext,40))
           [word_sub stackpointer (word 272),272; tlsb,libs2n_tls_size]) /\
     (~(ext = word 0) /\ ~(mfn = word 0) /\ ~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 272),272; tlsb,libs2n_tls_size;
            ea,el] /\
          ALL (nonoverlapping (wa,wl))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 272),272; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_is_missing) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ext /\ read X1 s = conn /\
               read (memory :> bytes16 ext) s = iana /\
               read (memory :> bytes8(word_add ext
                      (word s2n_extension_type__is_response))) s = resp /\
               read (memory :> bytes16(word_add ext
                      (word s2n_extension_type__minimum_version))) s = minv /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__if_missing))) s = mfn /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes(wa,wl)) s = cw /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ext = word 0 \/ mfn = word 0 \/ conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~MEM iana s2n_supported_extensions_gcc13_O2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNRECOGNIZED_EXTENSION
                else if bit 0 resp /\
                        ~ODD(snt DIV 2 EXP s2n_extension_id_gcc13_O2 iana) \/
                        val av < val minv then
                  read X0 s = word 0
                else if ~b then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word err /\
                  read (memory :> bytes(wa,wl)) s = cw'
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(wa,wl)) s = cw'))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 272),272)] ,,
           (if ext = word 0 \/ mfn = word 0 \/ conn = word 0 \/
               ~MEM iana s2n_supported_extensions_gcc13_O2
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if bit 0 resp /\
                    ~ODD(snt DIV 2 EXP s2n_extension_id_gcc13_O2 iana) \/
                    val av < val minv
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 272),
                                            272)]
            else MAYCHANGE [memory :> bytes(wa,wl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_EXTENSION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTENSION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
