(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_write_signature(conn, signature) in the image, the callback     *)
(* with which s2n_tls13_write_cert_verify_signature receives the signature   *)
(* of the CertificateVerify message: for the struct s2n_connection at conn   *)
(* and the struct s2n_blob at signature (its data sd and its 32-bit size     *)
(* ssz, with the ssz bytes sg at sd), it writes the low 16 bits of ssz with  *)
(* s2n_stuffer_write_uint16 and then the ssz bytes at sd with                *)
(* s2n_stuffer_write_bytes to the stuffer handshake.io of the connection (at *)
(* s2n_connection__handshake__io; its fields bdata, bsize, wc, hwm and fl as *)
(* in s2n_stuffer_write_bytes_spec.ml), and returns 0 if both succeed and -1 *)
(* otherwise. So, if the bytes fit, the 2 + ssz bytes at the write cursor    *)
(* are tls_vector 2 sg of common/tls13.ml (the signature as an opaque vector *)
(* with a length of two bytes, as in the CertificateVerify structure of RFC  *)
(* 8446, 4.4.3), the write cursor advances over them and the high water mark *)
(* becomes the larger of itself and the new write cursor. The errors are     *)
(* those of the writers: S2N_ERR_STUFFER_IS_FULL if the length does not fit, *)
(* S2N_ERR_NULL if the data of the stuffer is NULL, S2N_ERR_SAFETY for a     *)
(* NULL sd with a size, and S2N_ERR_STUFFER_IS_FULL if the signature does    *)
(* not fit after the length.                                                 *)
(*                                                                           *)
(* The statement covers the cases where the bytes fit or the stuffer is not  *)
(* growable (as the writers), assumes the invariants of a valid stuffer that *)
(* they need, that conn and signature are not NULL (the code reads them      *)
(* without a test) and that the connection does not wrap around the address  *)
(* space. It uses 32 bytes of stack for its frame and 176 more for its       *)
(* callees.                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_write_signature"; "s2n_stuffer_write_uint16";
   "s2n_stuffer_write_bytes"; "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__handshake__io__growable"; "s2n_connection_size";
   "S2N_ERR_STUFFER_IS_FULL"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY"];;

let S2N_TLS13_WRITE_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sig sd ssz sg bdata bsize wc hwm fl pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(sig = word 0) /\ LENGTH sg = val ssz /\
     val wc <= val bsize /\
     (val bsize < val wc + 2 + val ssz ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_add conn (word s2n_connection__handshake__io),
                          40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size; ea,el;
          bdata,val bsize; sig,12; sd,val ssz] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size; ea,el;
          sig,12] /\
     ALL (nonoverlapping (sig,12))
         [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (sd,val ssz))
         [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
          bdata,val bsize]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_write_signature) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = sig /\
               read (memory :> bytes64 sig) s = sd /\
               read (memory :> bytes32(word_add sig (word 8))) s = ssz /\
               read (memory :> bytelist(sd,val ssz)) s = sg /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               wc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__high_water_mark)))
                    s = hwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__growable))) s =
               fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val bsize < val wc + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if bdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(ssz = word 0) /\ sd = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if val bsize < val wc + 2 + val ssz then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__write_cursor)))
                       s = word(val wc + 2 + val ssz) /\
                  read (memory :> bytes32(word_add conn (word
                         s2n_connection__handshake__io__high_water_mark)))
                       s = word(MAX (val hwm) (val wc + 2 + val ssz)) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                                           2 + val ssz)) s =
                  tls_vector 2 sg))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208);
                      memory :> bytes(word_add conn (word
                        s2n_connection__handshake__io__write_cursor),8);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if val bsize < val wc + 2
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val bsize - val wc)]))`;;

let S2N_TLS13_WRITE_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_TLS13_WRITE_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
