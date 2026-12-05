(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_set_cipher_as_tls_server(conn, wire, count) in the image: the server  *)
(* side choice of the cipher suite of the struct s2n_connection at conn from *)
(* the list that the client sent at wire, count entries of 2 bytes each (the *)
(* list of a TLS client hello, whose entries are the IANA values of cipher   *)
(* suites). It is s2n_set_cipher_as_server(conn, wire, count, 2) with the    *)
(* 16-bit count (the low 16 bits of w2, which the code zero extends) and the *)
(* entry length 2, a tail call, so that the result, the errors and the       *)
(* changes of the memory are those of s2n_set_cipher_as_server_spec.ml, to   *)
(* which this specification refers for them (the fallback and renegotiation  *)
(* signalling values, the preferences of the security policy, the boosting   *)
(* of chacha20, the callbacks of the key exchange methods, whose contracts   *)
(* are the ones of that file).                                               *)
(*                                                                           *)
(* For the list of 2-byte entries the last two bytes of the entry k are the  *)
(* entry itself, at wire + 2 * k, so that the list is the array of the       *)
(* 16-bit IANA values e k (as tls_u16 writes them), and the first entry is   *)
(* at wire. The function does not change the stack of its caller, and uses   *)
(* the same stack window as the function that it calls (176 bytes for its    *)
(* frame, 16 for s2n_kex_supported and s2n_configure_kex and 512 for their   *)
(* callbacks).                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_cipher_as_server_spec.ml";;

let () = ignore(layout "s2n_set_cipher_as_tls_server");;

(* ------------------------------------------------------------------------- *)
(* The statement: that of s2n_set_cipher_as_server with the count the 16-bit *)
(* value cnt (zero extended) and the entry length 2.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!(conn:int64) (wire:int64) (cnt:int16) (flg:int32)
   (cv:byte) (sv:byte) (av:byte) (sec:int64) (psk:int64) (rf:byte)
   (config:int64) (override:int64) (cpolicy:int64) (pol:int64) (cp:int64)
   (ncs:int16) (suites:int64) (boost:byte) (v:int16) (e:num->int16)
   (cs:num->int64) (csv:num->num) (svv:num->num) (r:num->int32)
   (b:num->byte) (cr:num->int32) (fs:num->int64) (fc:num->int64)
   (ciph:num->int64) (rafn:num->int64) (cifn:num->int64) (hm:int32)
   (ex:byte) (wcf:byte) (em:num->int64) (wm:num->int64) (dc:num->int64)
   (c1:num) (c2:num) (xa:int64) (xl:num) (xv:num)
   pc returnaddress stackpointer tga mcf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     (~(cnt = word 0) ==> ~(wire = word 0)) /\
     (~(wire = word 0)
      ==> val wire + (val cnt + 1) * 2 <= 2 EXP 64) /\
     pol = (if override = word 0 then cpolicy else override) /\
     (~(conn = word 0) /\ ~(sec = word 0)
      ==> ~(config = word 0) /\ ~(override = word 0 /\ cpolicy = word 0) /\
          ~(cp = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 704),704))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word_sub stackpointer (word 704),704; tlsb,libs2n_tls_size;
            word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; xa,xl]) /\
     (~(conn = word 0) /\ ~(sec = word 0)
      ==> ALL (nonoverlapping (sec,8))
           [word_sub stackpointer (word 704),704; tlsb,libs2n_tls_size;
            word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; xa,xl; conn,s2n_connection_size]) /\
     (~(conn = word 0) /\ ~(sec = word 0)
      ==> ALL (nonoverlapping (config,s2n_config_size))
           [word_sub stackpointer (word 704),704; tlsb,libs2n_tls_size;
            conn,s2n_connection_size]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0)
      ==> ALL (nonoverlapping (wire,(val cnt + 1) * 2))
           [word_sub stackpointer (word 704),704; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; sec,8]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0)
      ==> ALL (nonoverlapping (word_add psk (word s2n_psk__hmac_alg),4))
           [word_sub stackpointer (word 704),704; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; sec,8]) /\
     (~(conn = word 0) /\ ~(sec = word 0)
      ==> contained
           (word_add pol (word s2n_security_policy__cipher_preferences),8)
           (word(pc + libs2n_data),libs2n_data_size) /\
          contained (cp,s2n_cipher_preferences_size)
                    (word(pc + libs2n_data),libs2n_data_size) /\
          contained (suites,8 * val ncs)
                    (word(pc + libs2n_data),libs2n_data_size) /\
          (!i. i < val ncs
               ==> ~(cs i = word 0) /\
                   ~(s2n_sca_eff_gcc13_O2 av cs csv i = word 0) /\
                   contained (cs i,s2n_cipher_suite_size)
                             (word(pc + libs2n_data),libs2n_data_size) /\
                   contained (s2n_sca_eff_gcc13_O2 av cs csv i,
                              s2n_cipher_suite_size)
                             (word(pc + libs2n_data),libs2n_data_size) /\
                   (~(s2n_sca_kex_gcc13_O2
                       (s2n_sca_effv_gcc13_O2 av csv svv i) = word 0)
                    ==> contained
                         (word_add (s2n_sca_kex_gcc13_O2
                            (s2n_sca_effv_gcc13_O2 av csv svv i))
                            (word s2n_kex__connection_supported),16)
                         (word(pc + libs2n_data),libs2n_data_size)) /\
                   (~(s2n_sca_ra_gcc13_O2
                       (s2n_sca_effv_gcc13_O2 av csv svv i) = word 0)
                    ==> contained
                         (s2n_sca_ra_gcc13_O2
                           (s2n_sca_effv_gcc13_O2 av csv svv i),8)
                         (word(pc + libs2n_data),libs2n_data_size))) /\
          (!i. i < 36 /\ ~(rafn i = word 0)
               ==> contained (rafn i,8)
                             (word(pc + libs2n_data),libs2n_data_size))) /\
     (~(conn = word 0) /\ ~(sec = word 0)
      ==> !i. i < val ncs
              ==> (~(s2n_sca_kex_gcc13_O2
                      (s2n_sca_effv_gcc13_O2 av csv svv i) = word 0) /\
                   ~(fs i = word 0)
                   ==> s2n_kex_supported_callback_contract_gcc13_O2 (fs i)
                        512 pc tga tlsb ea el ev
                        (s2n_sca_eff_gcc13_O2 av cs csv i)
                        (s2n_sca_effv_gcc13_O2 av csv svv i) conn c1 c2
                        xa xl xv (r i) (b i)) /\
                  (~(s2n_sca_kex_gcc13_O2
                      (s2n_sca_effv_gcc13_O2 av csv svv i) = word 0) /\
                   ~(fc i = word 0)
                   ==> s2n_kex_configure_callback_contract_gcc13_O2 (fc i)
                        512 pc tga tlsb ea el ev
                        (s2n_sca_eff_gcc13_O2 av cs csv i)
                        (s2n_sca_effv_gcc13_O2 av csv svv i) conn c1 c2
                        xa xl xv (cr i)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_set_cipher_as_tls_server) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = wire /\
               read (W2 :> bottom_16) s = cnt /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes64
                      (word(pc + got_s2n_chacha20_poly1305))) s =
               word(pc + data_s2n_chacha20_poly1305) /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec) /\
               (~(conn = word 0) /\ ~(sec = word 0)
                ==> read (memory :> bytes32 conn) s = flg /\
                    read (memory :> bytes8(word_add conn
                      (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
                    sv /\
                    read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
                    av /\
                    read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__renegotiation))) s =
                    rf /\
                    read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
                    read (memory :> bytes64(word_add conn
                      (word s2n_connection__security_policy_override))) s =
                    override /\
                    read (memory :> bytes64(word_add config
                      (word s2n_config__security_policy))) s = cpolicy /\
                    read (memory :> bytes64(word_add conn
                      (word s2n_connection__psk_params__chosen_psk))) s =
                    psk /\
                    s2n_sca_wire_gcc13_O2 wire (word_zx cnt) (word 2) e s /\
                    (~(wire = word 0)
                     ==> read (memory :> bytelist(wire,2)) s = tls_u16 v)) /\
               (~(conn = word 0) /\ ~(sec = word 0)
                ==> read (memory :> bytes64(word_add pol
                      (word s2n_security_policy__cipher_preferences))) s =
                    cp /\
                    read (memory :> bytes16 cp) s = ncs /\
                    read (memory :> bytes64(word_add cp
                      (word s2n_cipher_preferences__suites))) s = suites /\
                    read (memory :> bytes8(word_add cp
                      (word s2n_cipher_preferences__allow_chacha20_boosting)))
                         s = boost /\
                    (~(psk = word 0)
                     ==> read (memory :> bytes32(word_add psk
                           (word s2n_psk__hmac_alg))) s = hm)) /\
               (~(conn = word 0) /\ ~(sec = word 0)
                ==> read (memory :> bytes(word_add conn (word 4),900)) s =
                    c1 /\
                    read (memory :> bytes(word_add conn (word 912),3368)) s =
                    c2 /\
                    read (memory :> bytes(xa,xl)) s = xv /\
                    read (memory :> bytes8(word_add conn (word
                      s2n_connection__handshake_params__exact_sni_match_exists
                      ))) s = ex /\
                    read (memory :> bytes8(word_add conn (word
                      s2n_connection__handshake_params__wc_sni_match_exists)))
                         s = wcf /\
                    (!t. t < 3
                         ==> read (memory :> bytes64(word_add conn (word
                          (s2n_connection__handshake_params__exact_sni_matches
                           + 8 * t)))) s = em t /\
                             read (memory :> bytes64(word_add conn (word
                          (s2n_connection__handshake_params__wc_sni_matches
                           + 8 * t)))) s = wm t /\
                             read (memory :> bytes64(word_add config (word
                               (s2n_config__default_certs_by_type + 8 * t))))
                                  s = dc t) /\
                    s2n_sca_data_gcc13_O2 pc (val ncs) suites av cs csv svv
                      fs fc ciph rafn cifn s))
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ sec = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val cv < val sv /\
                        s2n_sca_listed_gcc13_O2 e (val cnt) (word 0x5600)
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_FALLBACK_DETECTED
                else if s2n_sca_listed_gcc13_O2 e (val cnt) (word 0xff) /\
                        bit s2n_connection__handshake__renegotiation_bit rf
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else
                  read (memory :> bytes32 conn) s =
                  (if s2n_sca_listed_gcc13_O2 e (val cnt) (word 0xff)
                   then word_or flg (word 8) else flg) /\
                  s2n_sca_final_gcc13_O2
                   (s2n_sca_loop_gcc13_O2 (val ncs) 0
                     (s2n_sca_g_gcc13_O2 e (val cnt) av psk hm pc ex wcf
                       em wm dc cs csv svv r b cr fs fc ciph)
                     (~s2n_sca_boost_gcc13_O2 pc wire boost v rafn cifn)
                     (word 0) (word 0))
                   sec tlsb s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ sec = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 704),
                                            704)]
            else MAYCHANGE [memory :> bytes(conn,4);
                            memory :> bytes(word_add conn (word 904),8);
                            memory :> bytes(sec,8);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 704),
                                            704)]))`;;

let S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
