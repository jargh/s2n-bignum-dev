(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_aead_aad_init(header, ad) in the image writes the additional    *)
(* data of the AEAD of a TLS 1.3 record (RFC 8446, 5.2) into the struct      *)
(* s2n_blob at ad (the data pointer adata at offset 0 and the 32-bit size    *)
(* asize at offset 8), from the struct s2n_record_header at header (6 bytes: *)
(* the content type t in the byte at s2n_record_header__content_type, offset *)
(* 0, the version v in the 16-bit word at s2n_record_header__version, offset *)
(* 2, and the length len in the one at s2n_record_header__length, offset 4,  *)
(* both in the byte order of the machine):                                   *)
(*                                                                           *)
(*  - if header or ad is NULL the error S2N_ERR_NULL is reported and the     *)
(*    result is -1;                                                          *)
(*  - if asize is at most 4 the error S2N_ERR_SAFETY is reported and the     *)
(*    result is -1;                                                          *)
(*  - if adata is NULL the result is -1 with no error report (s2n_errno is   *)
(*    unchanged);                                                            *)
(*  - if t is not 23 (application_data) or v is not 0x0303 the error         *)
(*    S2N_ERR_BAD_MESSAGE is reported and the result is -1 (for a wrong v,   *)
(*    after the first byte of the data is written);                          *)
(*  - if len is above 2^14 + 256 the error S2N_ERR_RECORD_LIMIT is reported  *)
(*    and the result is -1 (after three bytes are written);                  *)
(*  - otherwise the 5 bytes at adata become CONS t (APPEND (tls_u16 v)       *)
(*    (tls_u16 len)) (tls_u16 of common/tls13.ml, two bytes in network byte  *)
(*    order) and the result is 0. (The code then reads asize again and would *)
(*    report S2N_ERR_SAFETY for a size of at most 4, which cannot happen     *)
(*    here, as the blob is disjoint from its data.)                          *)
(*                                                                           *)
(* Relation with RFC 8446, 5.2: the additional data of a record is           *)
(* opaque_type || legacy_record_version || length of its TLSCiphertext, i.e. *)
(* its first 5 bytes; S2N_TLS13_AEAD_AAD_INIT_TLS_RECORD below shows that    *)
(* the bytes written are those of the record tls_record (t,v,f) of           *)
(* common/tls13.ml up to its encrypted_record f, of length len, and          *)
(* S2N_TLS13_AEAD_AAD_INIT_CIPHERTEXT_WF that the bound on len is the RFC's  *)
(* bound 2^14 + 256 on the length of f (tls_ciphertext_wf). The type 23 and  *)
(* the version 0x0303 are those that the RFC requires of the TLSCiphertext   *)
(* records of TLS 1.3. The function uses 16 bytes of stack for its frame; it *)
(* writes s2n-tls's thread-local block only on the error paths, and the data *)
(* only if the header, the blob and its data are not NULL and asize is above *)
(* 4.                                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of struct s2n_record_header (from gen_offsets.py with the      *)
(* structure added), which offsets.ml does not have.                         *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_record_header_size",6;
  "s2n_record_header__content_type",0;
  "s2n_record_header__content_type_size",1;
  "s2n_record_header__version",2;
  "s2n_record_header__version_size",2;
  "s2n_record_header__length",4;
  "s2n_record_header__length_size",2];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_aead_aad_init"; "s2n_blob__data"; "s2n_blob__size";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"; "S2N_ERR_BAD_MESSAGE";
   "S2N_ERR_RECORD_LIMIT"];;

let () = assert (layout "s2n_record_header__content_type" = 0 &&
                 layout "s2n_record_header__version" = 2 &&
                 layout "s2n_record_header__length" = 4 &&
                 layout "s2n_blob__data" = 0 && layout "s2n_blob__size" = 8);;

(* ------------------------------------------------------------------------- *)
(* The relation with the records of common/tls13.ml (RFC 8446, 5.2).         *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_AEAD_AAD_INIT_TLS_RECORD = prove
 (`!t v f.
     LENGTH f < 2 EXP 16
     ==> tls_record (t,v,f) =
         APPEND (CONS t (APPEND (tls_u16 v) (tls_u16 (word(LENGTH f))))) f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_record; tls_vector; tls_u16; APPEND; GSYM APPEND_ASSOC] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_16; MOD_LT]);;

let S2N_TLS13_AEAD_AAD_INIT_CIPHERTEXT_WF = prove
 (`!t v f. tls_ciphertext_wf (t,v,f) <=> LENGTH f <= 0x4100`,
  REWRITE_TAC[tls_ciphertext_wf; tls_bounded; LE_0] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_AEAD_AAD_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!header ad t v len adata asize e0 pc returnaddress stackpointer tga tlsb
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(header = word 0) /\ ~(ad = word 0)
      ==> nonoverlapping (header,6) (word_sub stackpointer (word 16),16) /\
          nonoverlapping (ad,24) (word_sub stackpointer (word 16),16)) /\
     (~(header = word 0) /\ ~(ad = word 0) /\ ~(adata = word 0)
      ==> ALL (nonoverlapping (adata,5))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size;
               ea,el; header,6; ad,24])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_aead_aad_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = header /\ read X1 s = ad /\
               read (memory :> bytes8 header) s = t /\
               read (memory :> bytes16(word_add header (word 2))) s = v /\
               read (memory :> bytes16(word_add header (word 4))) s = len /\
               read (memory :> bytes64 ad) s = adata /\
               read (memory :> bytes32(word_add ad (word 8))) s = asize /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
               e0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if header = word 0 \/ ad = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val asize <= 4 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if adata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = e0
                else if ~(t = word 23) \/ ~(v = word 0x303) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else if 0x4100 < val len then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_RECORD_LIMIT
                else
                  read X0 s = word 0 /\
                  read (memory :> bytelist(adata,5)) s =
                  CONS t (APPEND (tls_u16 v) (tls_u16 len))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if header = word 0 \/ ad = word 0 \/ val asize <= 4 \/
               adata = word 0
            then MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word 16),16);
                   memory :> bytes(tlsb,libs2n_tls_size)]
            else if ~(t = word 23) \/ ~(v = word 0x303) \/ 0x4100 < val len
            then MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word 16),16);
                   memory :> bytes(adata,5);
                   memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word 16),16);
                   memory :> bytes(adata,5)]))`;;

let S2N_TLS13_AEAD_AAD_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_TLS13_AEAD_AAD_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
