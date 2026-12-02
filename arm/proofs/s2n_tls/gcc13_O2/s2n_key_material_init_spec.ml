(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_key_material_init(key_material, conn) in the image: the division of   *)
(* the 160 bytes of the key block (s2n_key_material__key_block) of the       *)
(* struct s2n_key_material at km into the MAC keys, the cipher keys and the  *)
(* implicit IVs of the client and the server, for the struct s2n_connection  *)
(* at conn. The code follows the pointers to the secure crypto parameters    *)
(* sec of conn (at s2n_connection__secure), their cipher suite cs (at offset *)
(* 0), its record algorithm ra (at s2n_cipher_suite__record_alg) and the     *)
(* cipher ciph of that (at offset 0). If km, conn, sec, cs, ra or ciph is    *)
(* NULL the error S2N_ERR_NULL is reported and the result is -1. Otherwise,  *)
(* with the 32-bit type ctype of the cipher (S2N_STREAM 0, S2N_CBC 1,        *)
(* S2N_AEAD 2 or S2N_COMPOSITE 3), the sizes are:                            *)
(*   - the MAC key size mac: for a composite cipher the byte mks at          *)
(*     s2n_cipher__io__comp__mac_key_size, and otherwise the length of the   *)
(*     digests of the 32-bit HMAC algorithm halg of ra (at                   *)
(*     s2n_record_algorithm__hmac_alg), from s2n_hmac_digest_size (see its   *)
(*     spec file; for halg above 8 its error S2N_ERR_HMAC_INVALID_ALGORITHM  *)
(*     is reported and the result is -1);                                    *)
(*   - the cipher key size kms, the byte at s2n_cipher__key_material_size;   *)
(*   - the implicit IV size iv: the byte ivb at offset 8 of the cipher       *)
(*     (s2n_cipher__io__cbc__block_size: the block size of a CBC or          *)
(*     composite cipher, the fixed IV size of an AEAD one) for an AEAD       *)
(*     cipher, and for a CBC or composite cipher if the protocol version ver *)
(*     of the connection (the byte at                                        *)
(*     s2n_connection__actual_protocol_version) is at most TLS 1.0 (31); 0   *)
(*     otherwise                                                             *)
(* (the definitions s2n_key_material_mac_size_gcc13_O2 and                   *)
(* s2n_key_material_iv_size_gcc13_O2 below). The key block is read through a *)
(* stuffer in the frame over a blob over it (s2n_blob_init and               *)
(* s2n_stuffer_init_written), and the blobs client_mac, server_mac,          *)
(* client_key, server_key, client_iv and server_iv of km are set up          *)
(* (s2n_stuffer_raw_read and s2n_blob_init) over the next mac, mac, kms,     *)
(* kms, iv and iv bytes of the key block in turn: the data pointer of each   *)
(* is the address of its bytes, its size their number, its allocated size 0, *)
(* and it is not growable. If they do not fit in the 160 bytes, the first    *)
(* read beyond the end fails (S2N_ERR_STUFFER_OUT_OF_DATA), the error        *)
(* S2N_ERR_NULL is reported and the result is -1, the blobs before it being  *)
(* set up; otherwise the result is 0. The key block itself is not written.   *)
(*                                                                           *)
(* The statement assumes that the stack and the key material do not contain  *)
(* the address 0 (so that no blob and no pointer into the key block is       *)
(* NULL), and the fields read apart from the stack; mac and iv are the       *)
(* values of the definitions (hypotheses). The frame is conditional (for the *)
(* NULL errors and the error of the HMAC algorithm only the stack and the    *)
(* thread-local block are written). The function uses 144 bytes of stack for *)
(* its frame and its callees 128 below it.                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_written_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls_record_overhead_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_get_keying_material_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of the struct s2n_key_material, two fields of the union of the *)
(* struct s2n_cipher and the types of ciphers, which offsets.ml does not     *)
(* have (from gen_offsets.py with the structures, unions and enumeration     *)
(* added; the other fields of s2n_cipher and s2n_record_algorithm are        *)
(* installed by the spec files needed above).                                *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_key_material_size",304;
  "s2n_key_material__key_block",0;
  "s2n_key_material__key_block_size",160;
  "s2n_key_material__client_mac",160;
  "s2n_key_material__client_mac__size",168;
  "s2n_key_material__client_mac__allocated",172;
  "s2n_key_material__client_mac__growable",176;
  "s2n_key_material__server_mac",184;
  "s2n_key_material__server_mac__size",192;
  "s2n_key_material__server_mac__allocated",196;
  "s2n_key_material__server_mac__growable",200;
  "s2n_key_material__client_key",208;
  "s2n_key_material__client_key__size",216;
  "s2n_key_material__client_key__allocated",220;
  "s2n_key_material__client_key__growable",224;
  "s2n_key_material__server_key",232;
  "s2n_key_material__server_key__size",240;
  "s2n_key_material__server_key__allocated",244;
  "s2n_key_material__server_key__growable",248;
  "s2n_key_material__client_iv",256;
  "s2n_key_material__client_iv__size",264;
  "s2n_key_material__client_iv__allocated",268;
  "s2n_key_material__client_iv__growable",272;
  "s2n_key_material__server_iv",280;
  "s2n_key_material__server_iv__size",288;
  "s2n_key_material__server_iv__allocated",292;
  "s2n_key_material__server_iv__growable",296;
  "s2n_cipher__io__cbc__block_size",8;
  "s2n_cipher__io__cbc__block_size_size",1;
  "s2n_cipher__io__comp__mac_key_size",10;
  "s2n_cipher__io__comp__mac_key_size_size",1;
  "S2N_STREAM",0;
  "S2N_CBC",1;
  "S2N_AEAD",2;
  "S2N_COMPOSITE",3];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_key_material_init"; "s2n_blob_init"; "s2n_hmac_digest_size_fn";
   "s2n_stuffer_init_written"; "s2n_stuffer_raw_read";
   "s2n_connection__secure"; "s2n_connection__actual_protocol_version";
   "s2n_crypto_parameters__cipher_suite"; "s2n_cipher_suite__record_alg";
   "s2n_record_algorithm__cipher"; "s2n_record_algorithm__hmac_alg";
   "s2n_cipher__type"; "s2n_cipher__key_material_size";
   "s2n_connection_size"; "s2n_crypto_parameters_size";
   "s2n_cipher_suite_size"; "s2n_record_algorithm_size"; "s2n_cipher_size";
   "S2N_TLS10"; "S2N_ERR_NULL"; "S2N_ERR_HMAC_INVALID_ALGORITHM"];;

let () = assert (layout "s2n_crypto_parameters__cipher_suite" = 0 &&
                 layout "s2n_record_algorithm__cipher" = 0 &&
                 layout "s2n_cipher__type" = 0 &&
                 layout "s2n_key_material__key_block" = 0);;

(* ------------------------------------------------------------------------- *)
(* The MAC key size and the implicit IV size (see the header).               *)
(* ------------------------------------------------------------------------- *)

let s2n_key_material_mac_size_gcc13_O2 = new_definition
 `s2n_key_material_mac_size_gcc13_O2 (ctype:int32) (mks:byte) (halg:int32) =
    if val ctype = S2N_COMPOSITE then val mks
    else EL (val halg) s2n_hmac_digest_sizes_gcc13_O2`;;

let s2n_key_material_iv_size_gcc13_O2 = new_definition
 `s2n_key_material_iv_size_gcc13_O2 (ctype:int32) (ver:byte) (ivb:byte) =
    if val ctype = S2N_AEAD \/
       val ver <= S2N_TLS10 /\
       (val ctype = S2N_CBC \/ val ctype = S2N_COMPOSITE)
    then val ivb else 0`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_KEY_MATERIAL_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!km conn sec cs ra ciph ver halg ctype ivb mks kms mac iv pc returnaddress
   stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_key_material_mac_size_gcc13_O2 ctype mks halg = mac /\
     s2n_key_material_iv_size_gcc13_O2 ctype ver ivb = iv /\
     ALL (nonoverlapping (word_sub stackpointer (word 272),272))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(km = word 0)
      ==> ALL (nonoverlapping (km,s2n_key_material_size))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word 272),272; tlsb,libs2n_tls_size;
             ea,el; word 0,1]) /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 272),272) /\
          (~(sec = word 0)
           ==> nonoverlapping (sec,s2n_crypto_parameters_size)
                              (word_sub stackpointer (word 272),272) /\
               (~(cs = word 0)
                ==> nonoverlapping (cs,s2n_cipher_suite_size)
                                   (word_sub stackpointer (word 272),272) /\
                    (~(ra = word 0)
                     ==> nonoverlapping (ra,s2n_record_algorithm_size)
                           (word_sub stackpointer (word 272),272) /\
                         (~(ciph = word 0)
                          ==> nonoverlapping (ciph,s2n_cipher_size)
                                (word_sub stackpointer (word 272),272))))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_key_material_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = km /\ read X1 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec /\
                    read (memory :> bytes8(word_add conn
                       (word s2n_connection__actual_protocol_version))) s =
                    ver /\
                    (~(sec = word 0)
                     ==> read (memory :> bytes64 sec) s = cs /\
                         (~(cs = word 0)
                          ==> read (memory :> bytes64(word_add cs
                                     (word s2n_cipher_suite__record_alg))) s =
                              ra /\
                              (~(ra = word 0)
                               ==> read (memory :> bytes64 ra) s = ciph /\
                                   read (memory :> bytes32(word_add ra
                                     (word s2n_record_algorithm__hmac_alg)))
                                        s = halg /\
                                   (~(ciph = word 0)
                                    ==> read (memory :> bytes32 ciph) s =
                                        ctype /\
                                        read (memory :> bytes8(word_add ciph
                                          (word
                                           s2n_cipher__io__cbc__block_size)))
                                             s = ivb /\
                                        read (memory :> bytes8(word_add ciph
                                          (word
                                         s2n_cipher__io__comp__mac_key_size)))
                                             s = mks /\
                                        read (memory :> bytes8(word_add ciph
                                          (word
                                           s2n_cipher__key_material_size)))
                                             s = kms))))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if km = word 0 \/ conn = word 0 \/ sec = word 0 \/
                   cs = word 0 \/ ra = word 0 \/ ciph = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(val ctype = S2N_COMPOSITE) /\ 8 < val halg then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HMAC_INVALID_ALGORITHM
                else if s2n_key_material__key_block_size <
                        2 * mac + 2 * val kms + 2 * iv
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64(word_add km
                         (word s2n_key_material__client_mac))) s = km /\
                  read (memory :> bytes32(word_add km
                         (word s2n_key_material__client_mac__size))) s =
                  word mac /\
                  read (memory :> bytes32(word_add km
                         (word s2n_key_material__client_mac__allocated))) s =
                  word 0 /\
                  ~bit 0
                   (read (memory :> bytes8(word_add km
                      (word s2n_key_material__client_mac__growable))) s) /\
                  read (memory :> bytes64(word_add km
                         (word s2n_key_material__server_mac))) s =
                  word_add km (word mac) /\
                  read (memory :> bytes32(word_add km
                         (word s2n_key_material__server_mac__size))) s =
                  word mac /\
                  read (memory :> bytes32(word_add km
                         (word s2n_key_material__server_mac__allocated))) s =
                  word 0 /\
                  ~bit 0
                   (read (memory :> bytes8(word_add km
                      (word s2n_key_material__server_mac__growable))) s) /\
                  read (memory :> bytes64(word_add km
                         (word s2n_key_material__client_key))) s =
                  word_add km (word(2 * mac)) /\
                  read (memory :> bytes32(word_add km
                         (word s2n_key_material__client_key__size))) s =
                  word_zx kms /\
                  read (memory :> bytes32(word_add km
                         (word s2n_key_material__client_key__allocated))) s =
                  word 0 /\
                  ~bit 0
                   (read (memory :> bytes8(word_add km
                      (word s2n_key_material__client_key__growable))) s) /\
                  read (memory :> bytes64(word_add km
                         (word s2n_key_material__server_key))) s =
                  word_add km (word(2 * mac + val kms)) /\
                  read (memory :> bytes32(word_add km
                         (word s2n_key_material__server_key__size))) s =
                  word_zx kms /\
                  read (memory :> bytes32(word_add km
                         (word s2n_key_material__server_key__allocated))) s =
                  word 0 /\
                  ~bit 0
                   (read (memory :> bytes8(word_add km
                      (word s2n_key_material__server_key__growable))) s) /\
                  read (memory :> bytes64(word_add km
                         (word s2n_key_material__client_iv))) s =
                  word_add km (word(2 * mac + 2 * val kms)) /\
                  read (memory :> bytes32(word_add km
                         (word s2n_key_material__client_iv__size))) s =
                  word iv /\
                  read (memory :> bytes32(word_add km
                         (word s2n_key_material__client_iv__allocated))) s =
                  word 0 /\
                  ~bit 0
                   (read (memory :> bytes8(word_add km
                      (word s2n_key_material__client_iv__growable))) s) /\
                  read (memory :> bytes64(word_add km
                         (word s2n_key_material__server_iv))) s =
                  word_add km (word(2 * mac + 2 * val kms + iv)) /\
                  read (memory :> bytes32(word_add km
                         (word s2n_key_material__server_iv__size))) s =
                  word iv /\
                  read (memory :> bytes32(word_add km
                         (word s2n_key_material__server_iv__allocated))) s =
                  word 0 /\
                  ~bit 0
                   (read (memory :> bytes8(word_add km
                      (word s2n_key_material__server_iv__growable))) s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 272),272)] ,,
           (if km = word 0 \/ conn = word 0 \/ sec = word 0 \/
               cs = word 0 \/ ra = word 0 \/ ciph = word 0 \/
               ~(val ctype = S2N_COMPOSITE) /\ 8 < val halg
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add km
                              (word s2n_key_material__client_mac),144);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_KEY_MATERIAL_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_KEY_MATERIAL_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
