(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_select_server_preference_protocol(conn, server_list, client_list) in  *)
(* the image: the choice of the application protocol (ALPN, RFC 7301) of the *)
(* struct s2n_connection at conn, from the server's list of protocols, the   *)
(* bytes sv between the read and write cursors of the struct s2n_stuffer at  *)
(* server_list (as in s2n_stuffer_read_bytes_spec.ml), and the client's      *)
(* list, the csize bytes cl at the data cdata of the struct s2n_blob at      *)
(* client_list. Both lists are sequences of ProtocolNames (1-byte length,    *)
(* then the name; see s2n_protocol_preferences_read_spec.ml), without an     *)
(* outer length. For each name p of the server's list in turn, read with     *)
(* s2n_protocol_preferences_read, the function asks                          *)
(* s2n_protocol_preferences_contain whether p is in the client's list, which *)
(* that function reads, name by name with s2n_protocol_preferences_read from *)
(* a stuffer on the client's blob, until it finds p (compared by length and  *)
(* memcmp) or the end of the list. The first p found is copied to the 256    *)
(* bytes at s2n_connection__application_protocol of the connection (by       *)
(* s2n_ensure_memmove_trace), followed by a NUL byte (the bytes after it are *)
(* unchanged: s2n_alpn_protocol_gcc13_O2 below), and the result is 0; if no  *)
(* name of the server's list is in the client's, the result is 0 and the     *)
(* field is unchanged. If a name cannot be read, from either list, the error *)
(* S2N_ERR_BAD_MESSAGE is reported, the field is unchanged and the result is *)
(* -1; the client's list is read only up to the name found, so data after it *)
(* are not checked. The decoder s2n_alpn_select_gcc13_O2 below gives this:   *)
(* NONE for the error, SOME(NONE,r) for no protocol, SOME(SOME p,r) for p    *)
(* chosen, with r the server's bytes left after those read.                  *)
(*                                                                           *)
(* The statement covers non-NULL pointers (for NULL ones the code reports    *)
(* S2N_ERR_NULL) and assumes the invariants of a valid stuffer for the       *)
(* server's list, that the data of both lists are not NULL and do not reach  *)
(* the end of the address space, that the stack does not contain the address *)
(* 0 (the range word 0,1 among those disjoint from it, as in                 *)
(* s2n_client_alpn_recv_spec.ml), so that the blob of a name in the frame of *)
(* s2n_protocol_preferences_contain is not NULL, and the contracts of memcmp *)
(* (as in s2n_cipher_suite_from_iana_spec.ml) and memmove, which its callees *)
(* call through the PLT. The function uses 96 bytes of stack for its frame   *)
(* and 240 more for its callees (s2n_protocol_preferences_contain, 112, and  *)
(* its callees, 128).                                                        *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cipher_suite_from_iana_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_protocol_preferences_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_protocol_preferences_contain_spec.ml";;

let () = ignore(layout "s2n_connection__application_protocol");;
let () = ignore(layout "got_memcmp");;

(* ------------------------------------------------------------------------- *)
(* The search, as decoders: s2n_alpn_contains_gcc13_O2 k cl p reads the      *)
(* names of cl (at most k of them) until p, giving SOME(T,r) if p is found   *)
(* (r the bytes after it), SOME(F,[]) at the end of cl, and NONE if a name   *)
(* cannot be read first; s2n_alpn_select_gcc13_O2 k sv cl does the same for  *)
(* the names of sv, giving the first one that cl contains.                   *)
(* ------------------------------------------------------------------------- *)

let s2n_alpn_contains_gcc13_O2 = new_recursive_definition num_RECURSION
 `(s2n_alpn_contains_gcc13_O2 0 (cl:byte list) (p:byte list) =
     if cl = [] then SOME(F,cl) else NONE) /\
  (s2n_alpn_contains_gcc13_O2 (SUC k) cl p =
     if cl = [] then SOME(F,cl)
     else tls_bind (s2n_ppr_tls_get_protocol_name cl)
           (\q r. if q = p then SOME(T,r)
                  else s2n_alpn_contains_gcc13_O2 k r p))`;;

let s2n_alpn_select_gcc13_O2 = new_recursive_definition num_RECURSION
 `(s2n_alpn_select_gcc13_O2 0 (sv:byte list) (cl:byte list) =
     if sv = [] then SOME(NONE,sv) else NONE) /\
  (s2n_alpn_select_gcc13_O2 (SUC k) sv cl =
     if sv = [] then SOME(NONE,sv)
     else tls_bind (s2n_ppr_tls_get_protocol_name sv)
           (\p r. tls_bind (s2n_alpn_contains_gcc13_O2 (LENGTH cl) cl p)
                   (\found r'. if found then SOME(SOME p,r)
                               else s2n_alpn_select_gcc13_O2 k r cl)))`;;

(* ------------------------------------------------------------------------- *)
(* The 256 bytes of the field application_protocol, whose contents were ap,  *)
(* after the protocol p is copied to it: the bytes of p, a NUL byte, and the *)
(* bytes of ap after them.                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_alpn_protocol_gcc13_O2 = new_definition
 `s2n_alpn_protocol_gcc13_O2 (ap:num) (p:byte list) =
    num_of_bytelist p +
    2 EXP (8 * (LENGTH p + 1)) * (ap DIV 2 EXP (8 * (LENGTH p + 1)))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SELECT_SERVER_PREFERENCE_PROTOCOL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn server client sdata ssize src swc sfl sv cdata csize cl ap
   pc returnaddress stackpointer tga mmf mcf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     ~(conn = word 0) /\ ~(server = word 0) /\ ~(client = word 0) /\
     ~(word_add conn (word s2n_connection__application_protocol) = word 0) /\
     ~(sdata = word 0) /\ ~(cdata = word 0) /\
     val src <= val swc /\ val swc <= val ssize /\
     val sdata + val ssize < 2 EXP 64 /\ val cdata + val csize < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 336),336))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; server,40; client,24;
          sdata,val ssize; cdata,val csize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          server,40; client,24; sdata,val ssize; cdata,val csize] /\
     ALL (nonoverlapping (server,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          client,24; sdata,val ssize; cdata,val csize] /\
     ALL (nonoverlapping
           (word_add conn (word s2n_connection__application_protocol),256))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
          server,40; client,24; sdata,val ssize; cdata,val csize]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_select_server_preference_protocol) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = server /\ read X2 s = client /\
               read (memory :> bytes64 server) s = sdata /\
               read (memory :> bytes32(word_add server (word 8))) s = ssize /\
               read (memory :> bytes32(word_add server (word 24))) s = src /\
               read (memory :> bytes32(word_add server (word 28))) s = swc /\
               read (memory :> bytes8(word_add server (word 36))) s = sfl /\
               read (memory :> bytelist(word_add sdata (word(val src)),
                                        val swc - val src)) s = sv /\
               read (memory :> bytes64 client) s = cdata /\
               read (memory :> bytes32(word_add client (word 8))) s = csize /\
               read (memory :> bytelist(cdata,val csize)) s = cl /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__application_protocol),256)) s =
               ap /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if s2n_alpn_select_gcc13_O2 (LENGTH sv) sv cl = NONE then
                  read W0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__application_protocol),256)) s =
                  ap
                else
                  read W0 s = word 0 /\
                  !x r. s2n_alpn_select_gcc13_O2 (LENGTH sv) sv cl = SOME(x,r)
                        ==> (x = NONE
                             ==> read (memory :> bytes(word_add conn
                                   (word s2n_connection__application_protocol),
                                   256)) s = ap) /\
                            (!p. x = SOME p
                                 ==> read (memory :> bytelist(word_add conn
                                  (word s2n_connection__application_protocol),
                                  LENGTH p)) s = p /\
                                     read (memory :> bytes8(word_add conn
                                  (word(s2n_connection__application_protocol +
                                        LENGTH p)))) s = word 0 /\
                                     read (memory :> bytes(word_add conn
                                  (word s2n_connection__application_protocol),
                                  256)) s = s2n_alpn_protocol_gcc13_O2 ap p)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 336),336);
                      memory :> bytes(word_add server (word 24),4);
                      memory :> bytes(word_add server (word 36),1);
                      memory :> bytes(word_add conn
                        (word s2n_connection__application_protocol),256);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SELECT_SERVER_PREFERENCE_PROTOCOL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SELECT_SERVER_PREFERENCE_PROTOCOL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
