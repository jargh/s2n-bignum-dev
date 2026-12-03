(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_signature_algorithms_recv(conn, extension) in the image: the   *)
(* receipt by a server of the signature_algorithms extension of a            *)
(* ClientHello (RFC 8446, 4.2.3), whose data are in the struct s2n_stuffer   *)
(* at extension. It is a tail call of                                        *)
(* s2n_recv_supported_sig_scheme_list(extension, list) for the list of the   *)
(* client's signature schemes in the handshake parameters of the struct      *)
(* s2n_connection at conn (list is conn plus                                 *)
(* s2n_connection__handshake_params__peer_sig_scheme_list), so it decodes    *)
(* the extension as s2n_get_sig_scheme_list_gcc13_O2 of                      *)
(* s2n_recv_supported_sig_scheme_list_spec.ml describes it (which also       *)
(* relates it to the decoder of RFC 8446) and stores the schemes in that     *)
(* list. The statement is that of s2n_recv_supported_sig_scheme_list for     *)
(* this list; the function has no frame of its own.                          *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_supported_sig_scheme_list_spec.ml";;

let S2N_CLIENT_SIGNATURE_ALGORITHMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 = `!conn list stuffer bdata bsize rc wc l lv pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     list = word_add conn
             (word s2n_connection__handshake_params__peer_sig_scheme_list) /\
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 192),192))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0)
      ==> ~(bdata = word 0) /\
          val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; list,257] /\
          ALL (nonoverlapping (list,257))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_signature_algorithms_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = stuffer /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes(list,257)) s = lv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if LENGTH l < 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA /\
                  read (memory :> bytes(list,257)) s = lv
                else if s2n_get_sig_scheme_list_gcc13_O2 l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_TOO_MANY_SIGNATURE_SCHEMES /\
                  read (memory :> bytes(list,257)) s = lv
                else
                  read X0 s = word 0 /\
                  !x r. s2n_get_sig_scheme_list_gcc13_O2 l = SOME(x,r)
                        ==> read (memory :> bytes32
                                   (word_add stuffer (word 24))) s =
                            word(val wc - LENGTH r) /\
                            (x = NONE
                             ==> read (memory :> bytes(list,257)) s = lv) /\
                            (!ss. x = SOME ss
                                  ==> s2n_sig_scheme_list_gcc13_O2
                                       list ss s /\
                                      read (memory :> bytes(list,257)) s =
                                      s2n_sig_scheme_list_bytes_gcc13_O2
                                       lv ss)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 192),192)] ,,
           (if stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(list,257);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CLIENT_SIGNATURE_ALGORITHMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
  S2N_CLIENT_SIGNATURE_ALGORITHMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
