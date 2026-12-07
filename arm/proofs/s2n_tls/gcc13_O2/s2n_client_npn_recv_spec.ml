(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_npn_recv(conn, extension) in the image: the recv callback of   *)
(* the extension type for the next_protocol_negotiation extension (the NPN   *)
(* draft) of a ClientHello received by a server, for the struct              *)
(* s2n_connection at conn. It does not read the data of the extension (the   *)
(* struct s2n_stuffer at extension, which it ignores). The result is always  *)
(* 0 (success). It records that the client offered NPN, by setting the flag  *)
(* npn_negotiated (bit 16) of the 32-bit word w at the start of the          *)
(* connection, exactly if the four conditions below hold, and otherwise it   *)
(* changes nothing:                                                          *)
(*  1. s2n_client_alpn_should_send(conn) (see its statement), which is the   *)
(*     predicate s2n_client_npn_recv_should_gcc13_O2 of the 32-bit size      *)
(*     osize of the list of application protocols of the connection (at      *)
(*     4048), the pointer config of its configuration (s2n_connection__      *)
(*     config, 8), and the data pointer bdata and size bsz of the blob that  *)
(*     holds the list (at 4040 in the connection if osize is not 0, and     *)
(*     otherwise at 56 in the configuration);                                *)
(*  2. bit 14 of the 32-bit word cfgw at the start of the configuration      *)
(*     (read only under 1, and without testing config for NULL);             *)
(*  3. the handshake is not a renegotiation (s2n_handshake_is_renegotiation: *)
(*     the bit 3 of the byte rnb at 2056 of the connection is clear);        *)
(*  4. no application protocol has been selected (s2n_server_alpn_should_    *)
(*     send, whose code is run here: the byte anb at 2384 of the connection  *)
(*     (s2n_connection__application_protocol) is 0).                         *)
(* The statement is for a conn that is not NULL. The function uses 32 bytes  *)
(* of stack for its frame and 48 more for its callees, and assumes that the  *)
(* stack does not contain the address 0 (the range word 0,1 among those      *)
(* disjoint from it); that the blob and the fields that the callees read     *)
(* do not overlap s2n-tls's thread-local variables, which s2n_client_alpn_   *)
(* should_send may write; and that the word at conn is not in the code. It   *)
(* writes no other memory than that, the frame, and the thread-local         *)
(* variables.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_alpn_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_renegotiation_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_npn_recv"; "s2n_server_alpn_should_send";
   "s2n_connection__config"; "s2n_connection__application_protocol";
   "s2n_connection__handshake__renegotiation"];;

(* The word at the start of the connection has the flag npn_negotiated as    *)
(* bit 16.                                                                   *)

let () = assert (8 * layout "s2n_connection__npn_negotiated" +
                 layout "s2n_connection__npn_negotiated_bit" = 16);;

(* The result of s2n_client_alpn_should_send: the blob of the list of        *)
(* application protocols, that of the connection if osize is not 0 and that  *)
(* of the configuration otherwise (for a non-NULL config), is not empty and  *)
(* has a data pointer.                                                       *)

let s2n_client_npn_recv_should_gcc13_O2 = new_definition
 `s2n_client_npn_recv_should_gcc13_O2 (osize:int32) (config:int64)
    (bdata:int64) (bsz:int32) <=>
    if osize = word 0
    then ~(config = word 0) /\ ~(bsz = word 0) /\ ~(bdata = word 0)
    else ~(bdata = word 0)`;;

let S2N_CLIENT_NPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension osize config bdata bsz cfgw rnb anb w pc returnaddress
   stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,4; word_add conn (word 8),8;
          word_add conn (word 2056),1; word_add conn (word 2384),1;
          word_add conn (word 4048),4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; conn,4;
          word_add conn (word 8),8; word_add conn (word 2056),1;
          word_add conn (word 2384),1] /\
     nonoverlapping (conn,4) (word pc,libs2n_size) /\
     (~(osize = word 0)
      ==> ALL (nonoverlapping (word_add conn (word 4040),8))
           [word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size] /\
          nonoverlapping (word_add conn (word 4048),4)
                         (tlsb,libs2n_tls_size)) /\
     (osize = word 0 /\ ~(config = word 0)
      ==> ALL (nonoverlapping (word_add config (word 56),8))
           [word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (word_add config (word 64),4))
           [word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size]) /\
     (s2n_client_npn_recv_should_gcc13_O2 osize config bdata bsz
      ==> ALL (nonoverlapping (config,4))
           [word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_npn_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = extension /\
               read (memory :> bytes32 conn) s = w /\
               read (memory :> bytes32(word_add conn (word 4048))) s =
               osize /\
               read (memory :> bytes64(word_add conn (word 8))) s = config /\
               (~(osize = word 0)
                ==> read (memory :> bytes64(word_add conn (word 4040))) s =
                    bdata) /\
               (osize = word 0 /\ ~(config = word 0)
                ==> read (memory :> bytes64(word_add config (word 56))) s =
                    bdata /\
                    read (memory :> bytes32(word_add config (word 64))) s =
                    bsz) /\
               (s2n_client_npn_recv_should_gcc13_O2 osize config bdata bsz
                ==> read (memory :> bytes32 config) s = cfgw) /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__handshake__renegotiation))) s = rnb /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__application_protocol))) s = anb /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32 conn) s =
               (if s2n_client_npn_recv_should_gcc13_O2
                     osize config bdata bsz /\
                   bit 14 cfgw /\ ~bit 3 rnb /\ anb = word 0
                then word_or w (word 0x10000) else w))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(conn,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 80),80)])`;;

let S2N_CLIENT_NPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CLIENT_NPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
