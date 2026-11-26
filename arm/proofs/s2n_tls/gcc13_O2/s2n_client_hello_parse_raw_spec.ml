(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_hello_parse_raw(ch) in the image: the parsing of the raw       *)
(* message of the struct s2n_client_hello at ch, a ClientHello (RFC 8446,    *)
(* 4.1.2) without its handshake header, into the fields of the struct. The   *)
(* message is the blob raw_message at 0, with the data pointer md and the    *)
(* size msz, and its bytes l are decoded by s2n_get_client_hello_gcc13_O2    *)
(* below, in the style of common/tls13.ml. The function puts a stuffer of    *)
(* its own over the message, with all its bytes written                      *)
(* (s2n_stuffer_init_written), and reads from it: the 2 bytes of the         *)
(* legacy_version (s2n_stuffer_read_bytes), of which it stores 10 times the  *)
(* first plus the second (e.g. 33 for 3,3) in the byte at 832; the 32 bytes  *)
(* of the random, which it copies to 24 and overwrites with zeros in the     *)
(* message (s2n_stuffer_erase_and_read_bytes); the legacy_session_id (a      *)
(* length byte, at most 32, and the bytes); the cipher_suites (a 16-bit      *)
(* length, which must be nonzero and even, and the bytes); and the           *)
(* legacy_compression_methods (a length byte and the bytes, possibly none).  *)
(* The lengths are read with s2n_stuffer_read_uint8 and                      *)
(* s2n_stuffer_read_uint16, and the blobs session_id at 784, cipher_suites   *)
(* at 760 and compression_methods at 808 are pointed at the bytes in the     *)
(* message (s2n_stuffer_raw_read and s2n_blob_init). Then                    *)
(* s2n_extension_list_parse parses the rest into the table of the            *)
(* extensions at 56 (with no extensions if fewer than 2 bytes are left).     *)
(* Any bytes after the extensions are ignored.                               *)
(*                                                                           *)
(* The result is 0 if the bytes are decoded, with the fields as              *)
(* s2n_client_hello_fields_gcc13_O2 below describes them and the random      *)
(* erased in the message. Otherwise the result is -1 and the error is        *)
(* S2N_ERR_NULL for a NULL ch and s2n_client_hello_error_gcc13_O2 l below    *)
(* for bytes that are not decoded: S2N_ERR_STUFFER_OUT_OF_DATA if the bytes  *)
(* end before the version, the random or a length,                           *)
(* S2N_ERR_DUPLICATE_EXTENSION if s2n_extension_list_parse reports it and    *)
(* S2N_ERR_BAD_MESSAGE otherwise. It uses 96 bytes of stack for its frame    *)
(* and 256 more for its callees.                                             *)
(*                                                                           *)
(* What the function accepts is compared with tls_decode                     *)
(* tls_get_client_hello of common/tls13.ml in                                *)
(* s2n_client_hello_parse_raw_proof.ml (S2N_CLIENT_HELLO_PARSE_RAW_RFC): it  *)
(* accepts every ClientHello that tls_get_client_hello decodes, with nothing *)
(* left, except those whose extensions repeat a supported type, and it also  *)
(* accepts bytes that tls_get_client_hello rejects: an empty                 *)
(* legacy_compression_methods, extensions of fewer than 8 bytes, one byte    *)
(* after the compression methods, and bytes after the extensions.            *)
(*                                                                           *)
(* The statement assumes that the data of the message are not NULL and end   *)
(* below the end of the address space, that the struct and the stack do not  *)
(* wrap around the end of the address space (the buffer of the version, 48   *)
(* bytes below the stack pointer, is then not NULL), and the table of the    *)
(* ids of the extension types as in s2n_extension_list_parse_spec.ml.        *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_written_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_erase_and_read_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_parse_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The decoder of what the function accepts. It differs from                 *)
(* tls_get_client_hello in the floor 0 instead of 1 of the length of the     *)
(* compression methods and in the extensions: none if fewer than 2 bytes     *)
(* are left, and otherwise as s2n_get_extension_list_gcc13_O2 decodes them   *)
(* (with any length and distinct supported types).                           *)
(* ------------------------------------------------------------------------- *)

let s2n_get_client_hello_gcc13_O2 = new_definition
 `s2n_get_client_hello_gcc13_O2 l0 =
    tls_bind (tls_get_u16 l0) (\v l1.
    tls_bind (tls_get_bytes 32 l1) (\r l2.
    tls_bind (tls_get_vector 1 0 32 l2) (\s l3.
    tls_bind (tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16 l3) (\c l4.
    tls_bind (tls_get_vector 1 0 (2 EXP 8 - 1) l4) (\m l5.
    if LENGTH l5 < 2 then SOME(ClientHello v r s c m NONE,l5)
    else tls_bind (s2n_get_extension_list_gcc13_O2 l5) (\es l6.
         SOME(ClientHello v r s c m (SOME es),l6)))))))`;;

(* ------------------------------------------------------------------------- *)
(* The error for bytes that are not decoded, by the part where the decoding  *)
(* stops (the version and the random are the first 34 bytes and the length   *)
(* of the session id the next byte). s2n_client_hello_on_error_gcc13_O2 p e  *)
(* f is f x r if the decoder result p is SOME(x,r), and e otherwise.         *)
(* ------------------------------------------------------------------------- *)

let s2n_client_hello_on_error_gcc13_O2 = define
 `s2n_client_hello_on_error_gcc13_O2 (NONE:(A#byte list)option) (e:num) f =
    e /\
  s2n_client_hello_on_error_gcc13_O2 (SOME(x,r)) e (f:A->byte list->num) =
    f x r`;;

let s2n_client_hello_error_gcc13_O2 = new_definition
 `s2n_client_hello_error_gcc13_O2 l0 =
    if LENGTH l0 < 35 then S2N_ERR_STUFFER_OUT_OF_DATA
    else s2n_client_hello_on_error_gcc13_O2
          (tls_get_vector 1 0 32 (SUB_LIST(34,LENGTH l0 - 34) l0))
          S2N_ERR_BAD_MESSAGE (\s l3.
         if LENGTH l3 < 2 then S2N_ERR_STUFFER_OUT_OF_DATA
         else s2n_client_hello_on_error_gcc13_O2
               (tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16 l3)
               S2N_ERR_BAD_MESSAGE (\c l4.
              if l4 = [] then S2N_ERR_STUFFER_OUT_OF_DATA
              else s2n_client_hello_on_error_gcc13_O2
                    (tls_get_vector 1 0 (2 EXP 8 - 1) l4)
                    S2N_ERR_BAD_MESSAGE (\m l5.
                   if s2n_extension_list_duplicate_gcc13_O2 l5
                   then S2N_ERR_DUPLICATE_EXTENSION
                   else S2N_ERR_BAD_MESSAGE)))`;;

(* ------------------------------------------------------------------------- *)
(* The fields. s2n_client_hello_blob_gcc13_O2 b data n s: the struct         *)
(* s2n_blob at b has the data pointer data, the size n, the allocated size 0 *)
(* and the growable flag false (as s2n_blob_init makes it).                  *)
(* s2n_client_hello_fields_gcc13_O2 ch md h s: the fields of the struct at   *)
(* ch for the ClientHello h decoded from the message at md: the internal     *)
(* version number from the legacy_version v (of the two bytes of v, 10 times *)
(* the first plus the second, modulo 256), the random, the blobs of the      *)
(* session id, the cipher suites and the compression methods, which point    *)
(* at them in the message, and the table of the extensions (for the block    *)
(* at its place in the message, or empty at the end of the compression       *)
(* methods if there are no extensions).                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_client_hello_blob_gcc13_O2 = new_definition
 `s2n_client_hello_blob_gcc13_O2 (b:int64) (data:int64) n s <=>
    read (memory :> bytes64 b) s = data /\
    read (memory :> bytes32(word_add b (word 8))) s = word n /\
    read (memory :> bytes32(word_add b (word 12))) s = word 0 /\
    ~bit 0 (read (memory :> bytes8(word_add b (word 16))) s)`;;

let s2n_client_hello_fields_gcc13_O2 = define
 `s2n_client_hello_fields_gcc13_O2 (ch:int64) (md:int64)
                                   (ClientHello v r sid cs m e) s <=>
    read (memory :> bytes8(word_add ch (word 832))) s =
    word(10 * (val v DIV 256) + val v MOD 256) /\
    read (memory :> bytelist(word_add ch (word 24),32)) s = r /\
    s2n_client_hello_blob_gcc13_O2 (word_add ch (word 784))
     (word_add md (word 35)) (LENGTH sid) s /\
    s2n_client_hello_blob_gcc13_O2 (word_add ch (word 760))
     (word_add md (word(37 + LENGTH sid))) (2 * LENGTH cs) s /\
    s2n_client_hello_blob_gcc13_O2 (word_add ch (word 808))
     (word_add md (word(38 + LENGTH sid + 2 * LENGTH cs))) (LENGTH m) s /\
    (e = NONE
     ==> s2n_parsed_extensions_list_gcc13_O2 (word_add ch (word 56))
          (word_add md (word(38 + LENGTH sid + 2 * LENGTH cs + LENGTH m)))
          [] s) /\
    (!es. e = SOME es
          ==> s2n_parsed_extensions_list_gcc13_O2 (word_add ch (word 56))
               (word_add md
                 (word(40 + LENGTH sid + 2 * LENGTH cs + LENGTH m)))
               es s)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ch md msz l pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 352 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 352),352))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60; ea,el] /\
     (~(ch = word 0)
      ==> ~(md = word 0) /\ val md + val msz < 2 EXP 64 /\
          val ch + 840 <= 2 EXP 64 /\
          ALL (nonoverlapping (ch,840))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_extension_ianas_to_ids),60;
            word_sub stackpointer (word 352),352; tlsb,libs2n_tls_size;
            ea,el; md,val msz] /\
          ALL (nonoverlapping (md,val msz))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_extension_ianas_to_ids),60;
            word_sub stackpointer (word 352),352; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_hello_parse_raw) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ch /\
               read (memory :> bytes64 ch) s = md /\
               read (memory :> bytes32(word_add ch (word 8))) s = msz /\
               read (memory :> bytelist(md,val msz)) s = l /\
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
               (if ch = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_get_client_hello_gcc13_O2 l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word(s2n_client_hello_error_gcc13_O2 l)
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(word_add md (word 2),32)) s = 0 /\
                  !h rest. s2n_get_client_hello_gcc13_O2 l = SOME(h,rest)
                           ==> s2n_client_hello_fields_gcc13_O2 ch md h s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add ch (word 24),809);
                      memory :> bytes(md,val msz);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE
            [memory :> bytes(word_sub stackpointer (word 352),352)])`;;

let S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
