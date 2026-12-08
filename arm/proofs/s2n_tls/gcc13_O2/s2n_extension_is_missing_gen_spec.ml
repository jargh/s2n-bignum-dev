(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_is_missing(ext, conn) in the image, with the generalized    *)
(* contract of the if_missing callbacks (s2n_extension_is_missing_           *)
(* gcontract_spec.ml) in place of the narrow one of s2n_extension_is_        *)
(* missing_spec.ml.                                                          *)
(*                                                                           *)
(* The function does what the statement of s2n_extension_is_missing_spec.ml  *)
(* says: for ext, its if_missing pointer or conn NULL it reports the error   *)
(* S2N_ERR_NULL and returns -1; it computes the internal id of the type (an  *)
(* unsupported type is reported with S2N_ERR_UNRECOGNIZED_EXTENSION, and the *)
(* result is -1); nothing is done, and the result is 0, for a response       *)
(* whose request was not sent and when the actual protocol version of the    *)
(* connection is below the minimum version of the type; otherwise the        *)
(* if_missing callback is called with conn, and the result is 0 if it        *)
(* succeeds and -1 if it fails (s2n_errno as the callback set it).           *)
(*                                                                           *)
(* The callback has the contract of s2n_extension_is_missing_gcontract_      *)
(* spec.ml: besides the bytes cc of the connection and cw of the region      *)
(* (wa,wl) that it may write, its result, its writes and its error may       *)
(* depend on the contents xv of a second region (xa,xl), which the callback  *)
(* only reads (the configuration of the connection, for the callback of the  *)
(* extension quic_transport_parameters), and on the contents dv of the       *)
(* writable data of the library (its data segment). The statement gives      *)
(* these, and the apartness of the regions that the contract asks for (the   *)
(* data segment, (xa,xl), the thread-local block and the connection from the *)
(* stack of the callback; the stack avoids the address 0), in place of the   *)
(* individual global offset table slots of the narrow statement: the slots,  *)
(* the flag of the stack traces and the table of the ids are inside the      *)
(* data segment. The function uses 16 bytes of stack for its frame and 256   *)
(* more for the callback, and the frame is that of the narrow statement.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_gcontract_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_extension_is_missing"; "libs2n_data"; "libs2n_data_size";
   "data_s2n_extension_ianas_to_ids"; "s2n_connection_size"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_IS_MISSING_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ext conn iana resp minv mfn cc av snt wa wl cw b cw' err
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev xa xl xv dv.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(mfn = word 0)
      ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2 mfn 256 pc
           tga mmf msf tlsb ea el ev xa xl xv dv conn cc wa wl cw b cw'
           err) /\
     ALL (nonoverlapping (word_sub stackpointer (word 272),272))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl] /\
     (~(ext = word 0)
      ==> ALL (nonoverlapping (ext,40))
           [word_sub stackpointer (word 272),272; tlsb,libs2n_tls_size]) /\
     (~(ext = word 0) /\ ~(mfn = word 0) /\ ~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 272),272; tlsb,libs2n_tls_size;
            ea,el; xa,xl] /\
          ALL (nonoverlapping (wa,wl))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 272),272; tlsb,libs2n_tls_size;
            ea,el; xa,xl])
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
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv)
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

let S2N_EXTENSION_IS_MISSING_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    S2N_EXTENSION_IS_MISSING_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
