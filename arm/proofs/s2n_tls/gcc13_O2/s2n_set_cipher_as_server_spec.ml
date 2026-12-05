(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_set_cipher_as_server(conn, wire, count, len) in the image: the server *)
(* side choice of the cipher suite of the struct s2n_connection at conn from *)
(* the list that the client sent at wire, count entries of len bytes each    *)
(* (2 for TLS, 3 for SSLv2 hellos), whose last two bytes are the IANA value  *)
(* of a cipher suite. The result is 0 and the pointer to the chosen struct   *)
(* s2n_cipher_suite is stored in the first field of the struct               *)
(* s2n_crypto_parameters sec that the pointer at s2n_connection__secure      *)
(* gives, or -1 with an error, as follows.                                   *)
(*                                                                           *)
(*  1. If conn or sec is NULL, the error S2N_ERR_NULL is reported            *)
(*     (s2n_errno and the debug information are set and                      *)
(*     s2n_calculate_stacktrace is called).                                  *)
(*  2. If the client's version (the byte at s2n_connection__client_protocol_ *)
(*     version) is below the server's (s2n_connection__server_protocol_      *)
(*     version) and the list has the signalling value TLS_FALLBACK_SCSV      *)
(*     (0x5600), the error S2N_ERR_FALLBACK_DETECTED is reported.            *)
(*  3. If the list has TLS_EMPTY_RENEGOTIATION_INFO_SCSV (0x00ff), the error *)
(*     S2N_ERR_BAD_MESSAGE is reported when the handshake is a               *)
(*     renegotiation (s2n_handshake_is_renegotiation); otherwise the bit 3   *)
(*     of the word at the start of the connection (s2n_connection__secure_   *)
(*     renegotiation) is set, and stays set if an error is reported later.   *)
(*  4. The security policy of the connection is taken (as                    *)
(*     s2n_connection_get_security_policy does) and its cipher preferences,  *)
(*     a struct s2n_cipher_preferences: the 16-bit count ncs at 0, the       *)
(*     pointer to the array of ncs pointers to cipher suites at 8 and the    *)
(*     flag allow_chacha20_boosting in bit 0 of the byte at 16. The          *)
(*     function is specified for a connection with a configuration, a        *)
(*     security policy and cipher preferences (config, the policy and the    *)
(*     preferences cp are not NULL, as for the connections that s2n-tls      *)
(*     creates); the errors that it reports for a NULL one are not covered.  *)
(*  5. "Boosting" is on if wire is not NULL, the flag is set and the         *)
(*     cipher suite of the table of s2n_cipher_suite_from_iana for the       *)
(*     IANA value at the last two bytes of the first entry of the list uses  *)
(*     the cipher chacha20_poly1305 (the cipher of its record algorithm is   *)
(*     the one at the data s2n_chacha20_poly1305). Whatever the reason that  *)
(*     it is off (and errors are reported for most of them, which do not     *)
(*     stop the function), the choice below uses that it is.                 *)
(*  6. The suites of the preferences are examined in order, each as the      *)
(*     struct s2n_cipher_suite at suites[i], and skipped (nothing happens)   *)
(*     unless: its IANA value (the two bytes at s2n_cipher_suite__iana_value)*)
(*     is in the list; the connection's actual protocol version is above     *)
(*     TLS 1.2 (33) just if the suite's minimum version (the byte at         *)
(*     s2n_cipher_suite__minimum_required_tls_version) is; and the suite     *)
(*     used from here, which is that of the pointer at                       *)
(*     s2n_cipher_suite__sslv3_cipher_suite if the actual version is SSLv3   *)
(*     (30) and the suite itself otherwise, is available (bit 0 of its first *)
(*     byte) and valid for the certificates of the connection (that          *)
(*     s2n_is_cipher_suite_valid_for_auth tells, with an error reported if   *)
(*     not, which does not stop the function). Then the callbacks of its key *)
(*     exchange method are used: connection_supported, through               *)
(*     s2n_kex_supported, whose failure stops the function with result -1    *)
(*     (the error is NULL or the callback's), and, if the method is          *)
(*     supported, configure_connection, through s2n_configure_kex, whose     *)
(*     failure skips the suite. The suite is also skipped if the connection  *)
(*     has a chosen PSK (s2n_connection__psk_params__chosen_psk) whose hmac  *)
(*     algorithm differs from the PRF of the suite. If the actual version    *)
(*     is below the minimum version of the suite, the first such suite is    *)
(*     remembered as the choice of last resort and the suite is skipped.     *)
(*     Otherwise, if boosting is off the suite is chosen, and if it is on    *)
(*     the suite is chosen if it uses chacha20_poly1305, and else the first  *)
(*     such suite is remembered and the search goes on.                      *)
(*  7. After the last suite, the choice is the one remembered first, and     *)
(*     if there is none the one of last resort; if there is none either, the *)
(*     error S2N_ERR_CIPHER_NOT_SUPPORTED is reported.                       *)
(*                                                                           *)
(* The callbacks of the key exchange methods are called through pointers of  *)
(* the data of the library, so the statement is generic in them, through the *)
(* contracts of s2n_kex_supported_spec.ml and s2n_configure_kex_spec.ml, for *)
(* which the results (r, b) and cr of the callbacks of the suite i are       *)
(* ghosts. The security policy and everything that it leads to (the cipher   *)
(* preferences, the suites, their sslv3 variants, key exchange methods and   *)
(* record algorithms) are in the writable data of the library, which no      *)
(* output may overlap. The function uses 176 bytes of stack for its frame,   *)
(* 16 for s2n_kex_supported and s2n_configure_kex and 512 for their          *)
(* callbacks. The function does not change the stack of its caller, and      *)
(* writes the first 4 bytes of the connection, the 8 bytes of the key        *)
(* encapsulation method (the callbacks of configure_connection do), the 8    *)
(* bytes at sec, and s2n-tls's thread-local variables (many of the callees   *)
(* report errors that do not stop it, so that s2n_errno is not known after a *)
(* success).                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_constant_time_equals_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_renegotiation_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_security_policy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cipher_suite_from_iana_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_cipher_suite_valid_for_auth_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kex_supported_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_configure_kex_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_early_secret_for_schedule_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_set_cipher_as_server"; "s2n_connection__secure_renegotiation";
   "s2n_connection__secure_renegotiation_bit";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__actual_protocol_version"; "s2n_connection__secure";
   "s2n_connection__psk_params__chosen_psk"; "s2n_psk__hmac_alg";
   "s2n_connection__handshake__renegotiation";
   "s2n_connection__handshake__renegotiation_bit";
   "s2n_connection__config"; "s2n_connection__security_policy_override";
   "s2n_config__security_policy"; "s2n_config_size";
   "s2n_security_policy__cipher_preferences"; "s2n_cipher_preferences__count";
   "s2n_cipher_preferences__suites";
   "s2n_cipher_preferences__allow_chacha20_boosting";
   "s2n_cipher_suite__available"; "s2n_cipher_suite__iana_value";
   "s2n_cipher_suite__key_exchange_alg"; "s2n_cipher_suite__auth_method";
   "s2n_cipher_suite__record_alg"; "s2n_cipher_suite__sslv3_cipher_suite";
   "s2n_cipher_suite__prf_alg";
   "s2n_cipher_suite__minimum_required_tls_version";
   "s2n_kex__connection_supported"; "s2n_kex__configure_connection";
   "got_s2n_chacha20_poly1305"; "data_s2n_chacha20_poly1305"; "got_memcmp";
   "S2N_ERR_NULL"; "S2N_ERR_FALLBACK_DETECTED"; "S2N_ERR_BAD_MESSAGE";
   "S2N_ERR_INVALID_SECURITY_POLICY"; "S2N_ERR_CIPHER_NOT_SUPPORTED"];;

(* ------------------------------------------------------------------------- *)
(* The bytes of a field of a structure whose bytes (the first byte least     *)
(* significant) are the number x: size sz at offset off.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_sca_field_gcc13_O2 = new_definition
 `s2n_sca_field_gcc13_O2 (x:num) (off:num) (sz:num) =
    (x DIV 2 EXP (8 * off)) MOD 2 EXP (8 * sz)`;;

(* ------------------------------------------------------------------------- *)
(* The suite that the loop uses for the suite i of the preferences: the one  *)
(* itself (with the pointer cs i and the bytes csv i), or, for the actual    *)
(* version SSLv3 (30), the one that the field sslv3_cipher_suite (at 88)     *)
(* points to, whose bytes are svv i.                                         *)
(* ------------------------------------------------------------------------- *)

let s2n_sca_eff_gcc13_O2 = new_definition
 `s2n_sca_eff_gcc13_O2 (av:byte) (cs:num->int64) (csv:num->num) (i:num) =
    (if av = word 30 then word(s2n_sca_field_gcc13_O2 (csv i) 88 8)
     else cs i):int64`;;

let s2n_sca_effv_gcc13_O2 = new_definition
 `s2n_sca_effv_gcc13_O2 (av:byte) (csv:num->num) (svv:num->num) (i:num) =
    (if av = word 30 then svv i else csv i):num`;;

(* The IANA value of a suite from its bytes: the 16-bit number whose bytes,  *)
(* most significant first, are the two bytes at s2n_cipher_suite__iana_value *)
(* (as tls_u16 writes it, and as the entries of the list of the client).     *)

let s2n_sca_iana_gcc13_O2 = new_definition
 `s2n_sca_iana_gcc13_O2 (v:num) =
    (word(256 * s2n_sca_field_gcc13_O2 v 24 1 +
          s2n_sca_field_gcc13_O2 v 25 1)):int16`;;

(* The key exchange method and the record algorithm of a suite from its      *)
(* bytes.                                                                    *)

let s2n_sca_kex_gcc13_O2 = new_definition
 `s2n_sca_kex_gcc13_O2 (v:num) = (word(s2n_sca_field_gcc13_O2 v 32 8)):int64`;;

let s2n_sca_ra_gcc13_O2 = new_definition
 `s2n_sca_ra_gcc13_O2 (v:num) = (word(s2n_sca_field_gcc13_O2 v 48 8)):int64`;;

(* Whether the list of count entries e (the 16-bit values of their last two  *)
(* bytes) has the value t.                                                   *)

let s2n_sca_listed_gcc13_O2 = new_definition
 `s2n_sca_listed_gcc13_O2 (e:num->int16) (count:num) (t:int16) <=>
    ?k. k < count /\ e k = t`;;

(* Boosting: wire is not NULL, the flag is set, and the first entry v of the *)
(* list is the IANA value of a suite of the table of s2n_cipher_suite_from_  *)
(* iana (the i-th of the list s2n_all_cipher_suites_gcc13_O2, whose record   *)
(* algorithm is at rafn i, and that algorithm's cipher at cifn i) whose      *)
(* cipher is s2n_chacha20_poly1305.                                          *)

let s2n_sca_boost_gcc13_O2 = new_definition
 `s2n_sca_boost_gcc13_O2 (pc:num) (wire:int64) (boost:byte) (v:int16)
    (rafn:num->int64) (cifn:num->int64) <=>
    ~(wire = word 0) /\ bit 0 boost /\
    (?i. i < 36 /\ FST(EL i s2n_all_cipher_suites_gcc13_O2) = v /\
         ~(rafn i = word 0) /\
         cifn i = word(pc + data_s2n_chacha20_poly1305))`;;

(* The outcome of one suite of the preferences in the loop: (0,_,_) skipped; *)
(* (1,_,_) the result -1 with S2N_ERR_NULL (s2n_kex_supported found a NULL   *)
(* method or callback); (2,_,_) the result -1 (the callback failed);         *)
(* (3,p,_) the suite p is of last resort (its version is too low); (4,p,h)   *)
(* the suite p is a choice, with h that it uses chacha20_poly1305. The       *)
(* arguments are: the suite is in the list, the versions agree on TLS 1.3,   *)
(* the suite is available and valid for the certificates, the method or      *)
(* callback of connection_supported is NULL, its result r and byte b, the    *)
(* method or callback of configure_connection is NULL, its result cr, the    *)
(* PSK is compatible, the version is too low, the suite p and h.             *)

let s2n_sca_cand_gcc13_O2 = new_definition
 `s2n_sca_cand_gcc13_O2 (listed:bool) (vcl:bool) (avail:bool) (authok:bool)
    (ksnull:bool) (ksr:int32) (ksb:byte) (cfgnull:bool) (cr:int32)
    (pskok:bool) (lowv:bool) (p:int64) (h:bool) =
  (if ~listed \/ ~vcl \/ ~avail \/ ~authok then (0,word 0:int64,F)
   else if ksnull then (1,word 0,F)
   else if ~(ksr = word 0) then (2,word 0,F)
   else if ~bit 0 ksb \/ cfgnull \/ ~(cr = word 0) \/ ~pskok
        then (0,word 0,F)
   else if lowv then (3,p,F)
   else (4,p,h)):num#int64#bool`;;

(* The outcome of the suite i from the data of the memory.                   *)

let s2n_sca_g_gcc13_O2 = new_definition
 `s2n_sca_g_gcc13_O2 (e:num->int16) (count:num) (av:byte) (psk:int64)
    (hm:int32) (pc:num) (ex:byte) (wcf:byte) (em:num->int64) (wm:num->int64)
    (dc:num->int64) (cs:num->int64) (csv:num->num) (svv:num->num)
    (r:num->int32) (b:num->byte) (cr:num->int32) (fs:num->int64)
    (fc:num->int64) (ciph:num->int64) (i:num) =
  s2n_sca_cand_gcc13_O2
   (s2n_sca_listed_gcc13_O2 e count (s2n_sca_iana_gcc13_O2 (csv i)))
   (33 < val av <=> 33 < s2n_sca_field_gcc13_O2 (csv i) 100 1)
   (bit 0 (word(s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv i)
                 0 1):byte))
   (s2n_valid_for_auth_gcc13_O2
     (word(s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv i) 40 4))
     (s2n_compatible_cert_gcc13_O2 ex wcf (em 0) (wm 0) (dc 0))
     (s2n_compatible_cert_gcc13_O2 ex wcf (em 1) (wm 1) (dc 1))
     (s2n_compatible_cert_gcc13_O2 ex wcf (em 2) (wm 2) (dc 2)))
   (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv i) = word 0 \/
    fs i = word 0)
   (r i) (b i)
   (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv i) = word 0 \/
    fc i = word 0)
   (cr i)
   (psk = word 0 \/
    word(s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv i) 96 4) =
    hm)
   (val av < s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv i)
              100 1)
   (s2n_sca_eff_gcc13_O2 av cs csv i)
   (~(s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv i) = word 0) /\
    ciph i = word(pc + data_s2n_chacha20_poly1305))`;;

(* ------------------------------------------------------------------------- *)
(* The loop over the n remaining suites, the first of which is the suite i   *)
(* of the preferences, whose outcomes are g i, g (i + 1), ..., with st that  *)
(* boosting is off, and f and l the suites remembered (first and of last     *)
(* resort, NULL if none): the result is a pair (code, p) with code 0 for the *)
(* choice p, 1 and 2 for the failures of s2n_kex_supported (S2N_ERR_NULL, or *)
(* the error of the callback), and 3 for the error                           *)
(* S2N_ERR_CIPHER_NOT_SUPPORTED.                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_sca_loop_gcc13_O2 = new_recursive_definition num_RECURSION
 `(!i g st f l. s2n_sca_loop_gcc13_O2 0 i g st f l =
    (if ~(f = word 0) then (0,f)
     else if ~(l = word 0) then (0,l)
     else (3,word 0)):num#int64) /\
  (!n i g st f l. s2n_sca_loop_gcc13_O2 (SUC n) i g st f l =
    (if FST(g i) = 0 then s2n_sca_loop_gcc13_O2 n (i + 1) g st f l
     else if FST(g i) = 1 then (1,word 0)
     else if FST(g i) = 2 then (2,word 0)
     else if FST(g i) = 3 then
       s2n_sca_loop_gcc13_O2 n (i + 1) g st f
        (if l = word 0 then FST(SND(g i)) else l)
     else if st \/ SND(SND(g i)) then (0,FST(SND(g i)))
     else s2n_sca_loop_gcc13_O2 n (i + 1) g st
           (if f = word 0 then FST(SND(g i)) else f) l):num#int64)`;;

(* ------------------------------------------------------------------------- *)
(* The state at the end for the result res of the loop, with the pointer sec *)
(* to the crypto parameters.                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_sca_final_gcc13_O2 = new_definition
 `s2n_sca_final_gcc13_O2 (res:num#int64) (sec:int64) (tlsb:int64)
    (s:armstate) <=>
    (if FST res = 0 then
       read X0 s = word 0 /\ read (memory :> bytes64 sec) s = SND res
     else if FST res = 1 then
       read X0 s = word 0xffffffff /\
       read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
       word S2N_ERR_NULL
     else if FST res = 2 then read X0 s = word 0xffffffff
     else
       read X0 s = word 0xffffffff /\
       read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
       word S2N_ERR_CIPHER_NOT_SUPPORTED)`;;

(* ------------------------------------------------------------------------- *)
(* The entries of the list of the client, which the code reads with          *)
(* quantified addresses, at a state s: the 16-bit IANA value e k at the last *)
(* two bytes of the entry k.                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_sca_wire_gcc13_O2 = new_definition
 `s2n_sca_wire_gcc13_O2 (wire:int64) (count:int32) (len:int32)
    (e:num->int16) (s:armstate) <=>
  !k. k < val count
      ==> read (memory :> bytelist(word_add wire
            (word(val len - 2 + k * val len)),2)) s = tls_u16(e k)`;;

(* ------------------------------------------------------------------------- *)
(* The other data that the code reads with quantified addresses, at a state  *)
(* s: the n suites of the cipher preferences (the pointers at suites, the    *)
(* structures cs i with bytes csv i, those used from them with bytes, and    *)
(* what they lead to: the callback pointers fs i and fc i of their key       *)
(* exchange method and the cipher ciph i of their record algorithm), then    *)
(* the table of s2n_cipher_suite_from_iana and the record algorithm rafn i   *)
(* and cipher cifn i of the i-th suite of it.                                *)
(* ------------------------------------------------------------------------- *)

let s2n_sca_data_gcc13_O2 = new_definition
 `s2n_sca_data_gcc13_O2 (pc:num) (n:num) (suites:int64) (av:byte)
    (cs:num->int64) (csv:num->num) (svv:num->num) (fs:num->int64)
    (fc:num->int64) (ciph:num->int64) (rafn:num->int64) (cifn:num->int64)
    (s:armstate) <=>
  (!i. i < n
       ==> read (memory :> bytes64(word_add suites (word(8 * i)))) s =
           cs i /\
           read (memory :> bytes(cs i,s2n_cipher_suite_size)) s = csv i /\
           read (memory :> bytes(s2n_sca_eff_gcc13_O2 av cs csv i,
                                 s2n_cipher_suite_size)) s =
           s2n_sca_effv_gcc13_O2 av csv svv i /\
           (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv i) =
              word 0)
            ==> read (memory :> bytes64(word_add
                  (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv i))
                  (word s2n_kex__connection_supported))) s = fs i /\
                read (memory :> bytes64(word_add
                  (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv i))
                  (word s2n_kex__configure_connection))) s = fc i) /\
           (~(s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv i) =
              word 0)
            ==> read (memory :> bytes64(s2n_sca_ra_gcc13_O2
                  (s2n_sca_effv_gcc13_O2 av csv svv i))) s = ciph i)) /\
  (!i. i < 36
       ==> read (memory :> bytes64
             (word(pc + data_s2n_all_cipher_suites + 8 * i))) s =
           word(pc + SND(EL i s2n_all_cipher_suites_gcc13_O2)) /\
           read (memory :> bytelist
             (word(pc + SND(EL i s2n_all_cipher_suites_gcc13_O2) +
                   s2n_cipher_suite__iana_value),2)) s =
           tls_u16(FST(EL i s2n_all_cipher_suites_gcc13_O2)) /\
           read (memory :> bytes64
             (word(pc + SND(EL i s2n_all_cipher_suites_gcc13_O2) +
                   s2n_cipher_suite__record_alg))) s = rafn i /\
           (~(rafn i = word 0)
            ==> read (memory :> bytes64(rafn i)) s = cifn i))`;;

(* ------------------------------------------------------------------------- *)
(* The statement. The security policy and the structures that it leads to    *)
(* are in the writable data of the library, which the stack, s2n-tls's       *)
(* thread-local variables, the connection and the crypto parameters sec do   *)
(* not overlap; the list of the client, the PSK and the configuration are    *)
(* outside the connection and the crypto parameters, with the stack and the  *)
(* thread-local variables. For a conn or sec that is NULL, and for a policy  *)
(* that is not found or has no cipher preferences, the memory is read only   *)
(* as far as the code reads it.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_SET_CIPHER_AS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!(conn:int64) (wire:int64) (count:int32) (len:int32) (flg:int32)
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
     2 <= val len /\
     (~(count = word 0) ==> ~(wire = word 0)) /\
     (~(wire = word 0)
      ==> val wire + (val count + 1) * val len <= 2 EXP 64) /\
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
      ==> ALL (nonoverlapping (wire,(val count + 1) * val len))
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
               read PC s = word(pc + s2n_set_cipher_as_server) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = wire /\
               read W2 s = count /\ read W3 s = len /\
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
                    s2n_sca_wire_gcc13_O2 wire count len e s /\
                    (~(wire = word 0)
                     ==> read (memory :> bytelist(word_add wire
                           (word(val len - 2)),2)) s = tls_u16 v)) /\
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
                        s2n_sca_listed_gcc13_O2 e (val count) (word 0x5600)
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_FALLBACK_DETECTED
                else if s2n_sca_listed_gcc13_O2 e (val count) (word 0xff) /\
                        bit s2n_connection__handshake__renegotiation_bit rf
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else
                  read (memory :> bytes32 conn) s =
                  (if s2n_sca_listed_gcc13_O2 e (val count) (word 0xff)
                   then word_or flg (word 8) else flg) /\
                  s2n_sca_final_gcc13_O2
                   (s2n_sca_loop_gcc13_O2 (val ncs) 0
                     (s2n_sca_g_gcc13_O2 e (val count) av psk hm pc ex wcf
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

let S2N_SET_CIPHER_AS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SET_CIPHER_AS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
