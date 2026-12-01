(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_secrets_get(conn, secret_type, mode, secret) in the image: the  *)
(* copy of a traffic secret of TLS 1.3 of the struct s2n_connection at conn  *)
(* into the struct s2n_blob at secret, for the 32-bit secret type stype (an  *)
(* s2n_extract_secret_type_t: 1 early, 2 handshake, 3 master) and the 32-bit *)
(* mode (S2N_SERVER 0 or S2N_CLIENT 1). If the extract secret type est of    *)
(* the connection is below stype, the secret is not available yet: the error *)
(* S2N_ERR_SAFETY is reported, except for the master secrets (stype 3) once  *)
(* the handshake is complete (s2n_handshake_is_complete, see its spec: the   *)
(* current message is APPLICATION_DATA, or the connection is deserialized),  *)
(* when the secrets stay available. The types 0 and above 3 are errors       *)
(* (S2N_ERR_SAFETY). The secret is then that of                              *)
(* s2n_tls13_secret_slot_gcc13_O2 below (client_early for the client's early *)
(* secret, client_hs or server_hs, client_app or server_app), of which there *)
(* is none for the server's early secret (S2N_ERR_NULL). Its hl bytes, hl    *)
(* the length of the digests of the PRF alg of the cipher suite              *)
(* (s2n_hmac_digest_size), are copied to the data of the blob                *)
(* (s2n_ensure_memmove_trace), whose size becomes hl, and the result is 0.   *)
(*                                                                           *)
(* The statement is for the PRFs of TLS 1.3, alg 4 or 5, and the modes 0 and *)
(* 1 (the code indexes a table of the slots with 2 * stype + mode without    *)
(* testing mode), and assumes that conn, secret, sec, cs and the data of the *)
(* blob are not NULL (the code tests the first four), and the memory read    *)
(* apart from the memory written; the facts about the handshake that         *)
(* s2n_handshake_is_complete reads, and its assumptions (the indices of the  *)
(* table of handshakes in range, and an entry that is a message type for TLS *)
(* 1.2), are needed only when est is below stype. The function uses 144      *)
(* bytes of stack for its frame, and its callees 32 below it.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_without_context_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_secrets_get"; "s2n_hmac_digest_size_fn";
   "s2n_ensure_memmove_trace"; "s2n_handshake_is_complete";
   "s2n_connection__secrets__extract_secret_type";
   "s2n_tls13_secret_client_early"; "s2n_tls13_secret_client_hs";
   "s2n_tls13_secret_server_hs"; "s2n_tls13_secret_client_app";
   "s2n_tls13_secret_server_app"; "data_tls13_state_machine";
   "data_state_machine"; "APPLICATION_DATA"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* The offset in the connection of the secret of a type and a mode (0 for    *)
(* the server's early secret, which does not exist).                         *)
(* ------------------------------------------------------------------------- *)

let s2n_tls13_secret_slot_gcc13_O2 = new_definition
 `s2n_tls13_secret_slot_gcc13_O2 stype mode =
    if stype = 1 then (if mode = 1 then s2n_tls13_secret_client_early else 0)
    else if stype = 2 then (if mode = 1 then s2n_tls13_secret_client_hs
                            else s2n_tls13_secret_server_hs)
    else if mode = 1 then s2n_tls13_secret_client_app
    else s2n_tls13_secret_server_app`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_SECRETS_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn stype mode secret sec cs alg est sb sdata osize fl sm htype mn hs12
   sm12 pc returnaddress stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     (val alg = 4 \/ val alg = 5) /\ val mode <= 1 /\
     ~(conn = word 0) /\ ~(secret = word 0) /\ ~(sec = word 0) /\
     ~(cs = word 0) /\ ~(sdata = word 0) /\
     (val est < val stype
      ==> val htype < 256 /\ val mn < 32 /\
          (~(sm = word 2)
           ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
                 (val mn) <= APPLICATION_DATA)) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word 176),176))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; word 0,1;
          conn,s2n_connection_size; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4; secret,12;
          sdata,48] /\
     ALL (nonoverlapping (sdata,48))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; secret,12;
          conn,s2n_connection_size] /\
     ALL (nonoverlapping (secret,12))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; tlsb,libs2n_tls_size; ea,el; word 0,1;
          secret,12]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_secrets_get) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = stype /\ read W2 s = mode /\
               read X3 s = secret /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__secrets__extract_secret_type))) s =
               est /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = alg /\
               read (memory :> bytelist(word_add conn
                      (word(s2n_tls13_secret_slot_gcc13_O2 (val stype)
                              (val mode))),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s = sb /\
               read (memory :> bytes64 secret) s = sdata /\
               read (memory :> bytes32(word_add secret (word 8))) s = osize /\
               (val est < val stype
                ==> read (memory :> bytes32 conn) s = fl /\
                    read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
                    sm /\
                    read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
                    htype /\
                    read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
                    mn /\
                    read (memory :> bytes(word(pc + data_tls13_handshakes),
                                          32768)) s =
                    num_of_wordlist tls13_handshakes_gcc13_O2 /\
                    read (memory :> bytes(word(pc + data_tls13_state_machine),
                                          504)) s =
                    num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
                    read (memory :> bytes(word(pc + data_handshakes),32768))
                         s = hs12 /\
                    read (memory :> bytes(word(pc + data_state_machine),504))
                         s = sm12) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val est < val stype /\
                   ~(val stype = 3 /\
                     (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12
                        (val htype) (val mn) \/
                      bit 20 fl)) \/
                   val stype = 0 \/ 3 < val stype
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if val stype = 1 /\ val mode = 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add secret (word 8))) s =
                  word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                  read (memory :> bytelist
                         (sdata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                       s = sb))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176);
                      memory :> bytes(word_add secret (word 8),4);
                      memory :> bytes(sdata,48);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_TLS13_SECRETS_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_TLS13_SECRETS_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
