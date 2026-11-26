(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extensions_client_supported_versions_process(conn, extension,         *)
(* client_protocol_version_out, actual_protocol_version_out) in the image:   *)
(* the decoding of the data of the supported_versions extension of a         *)
(* ClientHello (RFC 8446, 4.2.1) in the struct s2n_stuffer at extension (as  *)
(* in s2n_stuffer_read_bytes_spec.ml), and the choice of the versions for    *)
(* the struct s2n_connection at conn.                                        *)
(*                                                                           *)
(* It first calls s2n_connection_get_minimum_supported_version(conn, m) for  *)
(* a local m (see its statement for the fields of the connection, the        *)
(* configuration and the security policy that it reads) and returns -1 if    *)
(* that fails (S2N_ERR_NULL for a NULL configuration and                     *)
(* S2N_ERR_INVALID_SECURITY_POLICY if no policy is set). Then it reads the   *)
(* length n of the list of versions with s2n_stuffer_read_uint8, which fails *)
(* with S2N_ERR_STUFFER_OUT_OF_DATA if no byte is left, and reports          *)
(* S2N_ERR_BAD_MESSAGE unless n is the number of bytes left after it and     *)
(* even. It then reads the n / 2 versions, two bytes each, with              *)
(* s2n_stuffer_read_bytes. So the bytes l of the stuffer between its read    *)
(* and write cursors are accepted if they are tls_supported_versions_client  *)
(* vs (common/tls13.ml) for a list vs of at most 127 versions, i.e. if       *)
(* s2n_get_supported_versions_gcc13_O2 below decodes all of them, which is   *)
(* the RFC's decoder tls_get_supported_versions_client except that the empty *)
(* list is accepted                                                          *)
(* (s2n_extensions_client_supported_versions_process_proof.ml proves this).  *)
(*                                                                           *)
(* Each version v is a 16-bit code, whose first byte is the major version    *)
(* and second the minor one; s2n-tls numbers 3.m as 30 + m for m at most 4   *)
(* (SSLv3 to TLS 1.3, which is 34) and ignores the other codes (number 0).   *)
(* The function stores at client_protocol_version_out the highest version    *)
(* that the client offers, and at actual_protocol_version_out the highest    *)
(* one that is at least the minimum version and at most the server protocol  *)
(* version of the connection (the byte at                                    *)
(* s2n_connection__server_protocol_version), 0 if there is none (0 is        *)
(* s2n-tls's S2N_UNKNOWN_PROTOCOL_VERSION, which the code reads from the     *)
(* variable s2n_unknown_protocol_version, in the library's writable data,    *)
(* through its GOT slot), and returns 0.                                     *)
(*                                                                           *)
(* It uses 112 bytes of stack for its frame and 80 more for its callees. The *)
(* code reads the connection without a test, so the statement assumes that   *)
(* conn is not NULL, and also that extension is not NULL (its caller tests   *)
(* it), the invariants of a valid stuffer that s2n_stuffer_read_bytes needs  *)
(* and that the data pointer of the blob is not NULL unless its size is 0    *)
(* (which removes the impossible error S2N_ERR_NULL of the callees).         *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_bytes_spec.ml";;
needs
 "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_minimum_supported_version_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The GOT slot that holds the address of s2n_unknown_protocol_version (the  *)
(* dynamic relocation R_AARCH64_RELATIVE at 0xfff18 with the addend          *)
(* data_s2n_unknown_protocol_version; layout.ml names only the slots of      *)
(* external symbols).                                                        *)
(* ------------------------------------------------------------------------- *)

install_layout ["got_s2n_unknown_protocol_version",0xfff18];;

(* ------------------------------------------------------------------------- *)
(* What the function accepts, as a decoder in the style of common/tls13.ml:  *)
(* a vector with a length of one byte of 16-bit versions, as                 *)
(* tls_get_supported_versions_client but with no floor on its length.        *)
(* ------------------------------------------------------------------------- *)

let s2n_get_supported_versions_gcc13_O2 = new_definition
 `s2n_get_supported_versions_gcc13_O2 =
    tls_get_vector_of 1 0 254 tls_get_u16`;;

(* ------------------------------------------------------------------------- *)
(* The s2n-tls number of a version, and the choices of the versions: the     *)
(* highest number of the versions vs, and the highest one from lo to hi, or  *)
(* 0 if there is none.                                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_version_number_gcc13_O2 = new_definition
 `s2n_version_number_gcc13_O2 (v:int16) =
    if val v DIV 256 = 3 /\ val v MOD 256 <= 4 then 30 + val v MOD 256
    else 0`;;

let s2n_client_version_gcc13_O2 = new_definition
 `s2n_client_version_gcc13_O2 (vs:int16 list) =
    ITLIST (\v m. MAX (s2n_version_number_gcc13_O2 v) m) vs 0`;;

let s2n_selected_version_gcc13_O2 = new_definition
 `s2n_selected_version_gcc13_O2 lo hi (vs:int16 list) =
    ITLIST (\v m. if lo <= s2n_version_number_gcc13_O2 v /\
                     s2n_version_number_gcc13_O2 v <= hi
                  then MAX (s2n_version_number_gcc13_O2 v) m else m) vs 0`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSIONS_CLIENT_SUPPORTED_VERSIONS_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension cvout avout sv config override cpolicy pmin cflags fflags
   bdata bsize rc wc l pc returnaddress stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 192),192))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + got_s2n_unknown_protocol_version),8;
          word(pc + data_s2n_unknown_protocol_version),1;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + got_s2n_unknown_protocol_version),8;
          word(pc + data_s2n_unknown_protocol_version),1;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(conn = word 0) /\ ~(extension = word 0) /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size] /\
     (~(config = word 0)
      ==> ALL (nonoverlapping (config,s2n_config_size))
           [word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size] /\
          (~(override = word 0 /\ cpolicy = word 0)
           ==> ALL (nonoverlapping
                     ((if override = word 0 then cpolicy else override),
                      s2n_security_policy_size))
                [word_sub stackpointer (word 192),192;
                 tlsb,libs2n_tls_size])) /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\ (bdata = word 0 ==> val bsize = 0) /\
     ALL (nonoverlapping (extension,40))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s2n_unknown_protocol_version),1;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size; ea,el;
       bdata,val bsize; cvout,1; avout,1] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (cvout,1))
      [word pc,libs2n_size; word_sub stackpointer (word 192),192; avout,1] /\
     ALL (nonoverlapping (avout,1))
      [word pc,libs2n_size; word_sub stackpointer (word 192),192]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_extensions_client_supported_versions_process) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [conn; extension; cvout; avout] s /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               sv /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__security_policy_override))) s =
               override /\
               read (memory :> bytes8 conn) s = cflags /\
               (~(config = word 0)
                ==> read (memory :> bytes64(word_add config
                           (word s2n_config__security_policy))) s =
                    cpolicy /\
                    read (memory :> bytes8 config) s = fflags /\
                    (~(override = word 0 /\ cpolicy = word 0)
                     ==> read (memory :> bytes8
                                (if override = word 0 then cpolicy
                                 else override)) s = pmin)) /\
               read (memory :> bytes64 extension) s = bdata /\
               read (memory :> bytes32(word_add extension (word 8))) s =
               bsize /\
               read (memory :> bytes32(word_add extension (word 24))) s = rc /\
               read (memory :> bytes32(word_add extension (word 28))) s = wc /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes64
                      (word(pc + got_s2n_unknown_protocol_version))) s =
               word(pc + data_s2n_unknown_protocol_version) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_unknown_protocol_version))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if config = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if override = word 0 /\ cpolicy = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_SECURITY_POLICY
                else if l = [] then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else if tls_decode s2n_get_supported_versions_gcc13_O2 l =
                        NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else
                  read X0 s = word 0 /\
                  !vs. tls_decode s2n_get_supported_versions_gcc13_O2 l =
                       SOME vs
                       ==> read (memory :> bytes32
                                  (word_add extension (word 24))) s = wc /\
                           read (memory :> bytes8 cvout) s =
                           word(s2n_client_version_gcc13_O2 vs) /\
                           read (memory :> bytes8 avout) s =
                           word(s2n_selected_version_gcc13_O2
                                 (if bit 2 cflags \/ bit 1 fflags
                                  then MAX (val pmin) 34 else val pmin)
                                 (val sv) vs)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(cvout,1); memory :> bytes(avout,1);
                      memory :> bytes(word_add extension (word 24),4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 192),
                                      192)])`;;

let S2N_EXTENSIONS_CLIENT_SUPPORTED_VERSIONS_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTENSIONS_CLIENT_SUPPORTED_VERSIONS_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
