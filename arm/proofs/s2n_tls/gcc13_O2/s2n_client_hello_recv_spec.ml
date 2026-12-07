(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_hello_recv(conn) in the image: the step of a TLS server (RFC   *)
(* 8446, 4.1.2) after the ClientHello has been received into the struct      *)
(* s2n_connection at conn. The byte fl at                                    *)
(* s2n_connection__client_hello__sslv2 (conn + 3586) holds the state of the  *)
(* processing in its bits: callback_invoked (bit 1), callback_async_blocked  *)
(* (bit 2), parsed (bit 4) and the flag of an SSLv2 format hello (bit 5).    *)
(* The function, in order:                                                   *)
(*                                                                           *)
(*  1. If callback_async_blocked is set, it reports the error                *)
(*     S2N_ERR_ASYNC_BLOCKED and the result is -1.                           *)
(*  2. If parsed is clear, it parses the message (s2n_parse_client_hello,    *)
(*     with result -1 and its error if that fails) and sets parsed. The      *)
(*     statements below are for a hello that has been parsed (bit 4 of fl    *)
(*     set): the parse path is not covered, because the postcondition of     *)
(*     s2n_parse_client_hello does not give what s2n_process_client_hello    *)
(*     needs (the heap blocks of the message, the extensions table and the   *)
(*     flags byte).                                                          *)
(*  3. Unless callback_invoked is set or the handshake is a                  *)
(*     HelloRetryRequest handshake                                           *)
(*     (s2n_handshake_type_check_tls13_flag(conn, 16) is 1: the protocol     *)
(*     version of the connection is above TLS 1.2 and its handshake type has *)
(*     the flag HELLO_RETRY_REQUEST, 16; the callback is not called for the  *)
(*     second ClientHello), it sets callback_invoked (the other bits of the  *)
(*     byte are kept) and looks at the configuration at                      *)
(*     s2n_connection__config: if it is NULL the error                       *)
(*     S2N_ERR_CONFIG_NULL_BEFORE_CH_CALLBACK is reported (result -1); if    *)
(*     the configuration has a ClientHello callback (the pointer at          *)
(*     s2n_config__client_hello_cb) the callback is called, which is not     *)
(*     covered. The first statement is for a configuration without a         *)
(*     callback, where nothing is called; the second one is for a NULL       *)
(*     configuration.                                                        *)
(*  4. It calls s2n_process_client_hello(conn) (see its statement), and the  *)
(*     result is 0 if that result is not negative and -1 otherwise (so its   *)
(*     results 0 and -1 are kept, with the same errors).                     *)
(*                                                                           *)
(* The first statement,                                                      *)
(* S2N_CLIENT_HELLO_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT, is for a    *)
(* parsed hello and a configuration that is not NULL and has no callback.    *)
(* Its postcondition is, in the order of the code: the error                 *)
(* S2N_ERR_ASYNC_BLOCKED (result -1) if callback_async_blocked is set in fl; *)
(* otherwise the postcondition of s2n_process_client_hello, with its cases,  *)
(* for the connection as that function finds it, whose contents c0 are those *)
(* at the entry (c0e) with bit 1 set in the flags byte unless it was set or  *)
(* the handshake is a HelloRetryRequest handshake (the equation of c0 in the *)
(* antecedent, with the fields actual0, mode0, cv0, sv0 and htype0 that the  *)
(* test of the handshake reads). The variables of that statement keep their  *)
(* meaning (the ghosts of its callees and callbacks and of the connection    *)
(* after each step), and the same hypotheses on the callbacks and the        *)
(* contracts. stackpointer is the stack pointer at the entry minus 96: the   *)
(* frame of the function is the 32 bytes at stackpointer + 64, below it are  *)
(* the 64 bytes at stackpointer that s2n_process_client_hello uses for its   *)
(* own frame and, below them, the 4880 bytes of its callees. The function    *)
(* writes only these, the connection, the 8 bytes at sec that the process    *)
(* writes, and the thread-local block of s2n-tls.                            *)
(*                                                                           *)
(* The second statement,                                                     *)
(* S2N_CLIENT_HELLO_RECV_NULL_CONFIG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT, *)
(* is for a parsed hello with callback_invoked and callback_async_blocked    *)
(* clear, a handshake that is not a HelloRetryRequest handshake and a NULL   *)
(* configuration: the byte fl becomes fl or 2, the error                     *)
(* S2N_ERR_CONFIG_NULL_BEFORE_CH_CALLBACK is stored in s2n_errno and the     *)
(* result is -1. It uses 32 bytes for its frame and 32 below them for the    *)
(* call of s2n_handshake_type_check_tls13_flag, and writes only these, the   *)
(* flags byte and the thread-local block.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_check_tls13_flag_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["S2N_ERR_ASYNC_BLOCKED"; "S2N_ERR_BAD_MESSAGE";
   "S2N_ERR_CIPHER_NOT_SUPPORTED"; "S2N_ERR_CONFIG_NULL_BEFORE_CH_CALLBACK";
   "S2N_ERR_FALLBACK_DETECTED"; "S2N_ERR_INVALID_SUPPORTED_GROUP_STATE";
   "S2N_ERR_NULL"; "S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED"; "S2N_ERR_SAFETY";
   "data_extension_lists"; "data_s2n_chacha20_poly1305";
   "data_s2n_ecc_curve_secp256r1"; "data_s2n_ecdsa_sha1"; "data_s2n_evp_hash";
   "data_s2n_evp_mds"; "data_s2n_extension_ianas_to_ids";
   "data_s2n_null_sig_scheme"; "data_s2n_rsa"; "data_s2n_rsa_pkcs1_md5_sha1";
   "data_s2n_rsa_pkcs1_sha1"; "data_s_s2n_stack_traces_enabled";
   "data_security_policy_selection"; "got_EVP_DigestFinalXOF";
   "got_EVP_DigestFinal_ex"; "got_EVP_DigestInit_ex"; "got_EVP_DigestUpdate";
   "got_EVP_MD_CTX_free"; "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_new";
   "got_EVP_MD_CTX_size"; "got_ctype_tolower_loc"; "got_memcmp"; "got_memmove";
   "got_memset"; "got_s2n_chacha20_poly1305"; "got_s2n_ecc_curve_secp256r1";
   "got_s2n_ecdsa_sha1"; "got_s2n_null_sig_scheme"; "got_s2n_rsa";
   "got_s2n_rsa_pkcs1_md5_sha1"; "got_s2n_rsa_pkcs1_sha1"; "got_strlen";
   "got_tls_get_addr"; "libs2n_data"; "libs2n_data_size"; "libs2n_size";
   "libs2n_tls_size"; "s2n_client_hello_recv"; "s2n_config__client_hello_cb";
   "s2n_config_size"; "s2n_connection__actual_protocol_version";
   "s2n_connection__client_hello__sslv2";
   "s2n_connection__client_protocol_version"; "s2n_connection__config";
   "s2n_connection__handshake__handshake_type"; "s2n_connection__mode";
   "s2n_connection__server_protocol_version"; "s2n_connection_size";
   "s2n_evp_hash_digest"; "s2n_evp_hash_free"; "s2n_evp_hash_init";
   "s2n_evp_hash_update"; "tls_s2n_errno"];;

let () = List.iter (fun (n,v) -> assert (layout n = v))
  [("s2n_connection__config",8); ("s2n_connection__mode",92);
   ("s2n_connection__client_protocol_version",161);
   ("s2n_connection__server_protocol_version",162);
   ("s2n_connection__actual_protocol_version",163);
   ("s2n_connection__handshake__handshake_type",2028);
   ("s2n_connection__client_hello__sslv2",3586);
   ("s2n_config__client_hello_cb",120); ("S2N_ERR_ASYNC_BLOCKED",201326593);
   ("S2N_ERR_CONFIG_NULL_BEFORE_CH_CALLBACK",402653270);
   ("s2n_connection_size",4280)];;

(* ========================================================================= *)
(* The first statement. The variables are those of the statement of          *)
(* s2n_process_client_hello (see there for the groups of ghosts: the policy  *)
(* and its tables, the extensions of the list, the callbacks, the state of   *)
(* AWS-LC), with the addresses and the contracts of the library functions    *)
(* that the callees use, and these: stackpointer (the stack pointer at the   *)
(* entry minus 96), x19_init, x20_init and x29_init (the callee-saved        *)
(* registers, which the function restores), c0e (the contents of the         *)
(* connection, s2n_connection_size bytes, at the entry), fle (the flags byte *)
(* at the entry, with the equation that gives it from c0e) and the fields    *)
(* actual0, mode0, cv0, htype0 of c0e that                                   *)
(* s2n_handshake_type_check_tls13_flag reads (sv0, the server protocol       *)
(* version, is read by it as well). c0 is the contents of the connection     *)
(* when s2n_process_client_hello is called, given from c0e by the first      *)
(* equation of the antecedent; cci, ccx and the other abbreviations (wins1   *)
(* to wins14, pol, res_a, res_v, vmin, vact, flg1) are as in that statement. *)
(* The second statement has its own variables: the registers and fields that *)
(* its precondition reads, and fle, actual0, mode0, cv0, sv0 and htype0 as   *)
(* above.                                                                    *)
(* ========================================================================= *)

let S2N_CLIENT_HELLO_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!(conn:int64) (sec:int64) (mode:int32) (a_cur:int64) (a_ptype:int32)
   (config:int64) (override:int64) (cpolicy:int64) (a_prefs:int64)
   (a_count:num) (a_sarr:int64) (a_sch:num->int64) (a_iana:num->int16)
   (a_hash:num->int32) (a_alg:num->int32) (a_minv:num->byte)
   (a_maxv:num->byte) (a_lnid:num->int16) (a_curve:num->int64)
   (a_cnid:num->int32) (fflags:byte) (fex:byte) (fwc:byte) (fem:num->int64)
   (fwm:num->int64) (dc:num->int64) (a_pk:num->int64) (a_ch:num->int64)
   (a_hd:num->int64) (a_hpt:num->int32) (a_hnid:num->int32)
   (a_ss:(int16)list) (pc:num) (returnaddress:int64) (stackpointer:int64)
   (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num) (x29_init:int64)
   (x19_init:int64) (x20_init:int64) (psk:int64) (cv1:byte) (sv1:byte)
   (htype2:int32) (mn:int32) (la:(byte)list) (wire:int64) (flg:int32)
   (rf:byte) (cp:int64) (ncs:int16) (suites:int64) (boost:byte) (v:int16)
   (e:num->int16) (cs:num->int64) (csv:num->num) (svv:num->num)
   (r:num->int32) (b:num->byte) (cr:num->int32) (fs:num->int64)
   (fc:num->int64) (ciph:num->int64) (rafn:num->int64) (cifn:num->int64)
   (hm:int32) (c1:num) (c2:num) (xa:int64) (xv:num) (mcf:int64) (fl8:byte)
   (csz:int32) (eph:num->byte) (mmf:int64) (ocs:int64) (sn:(byte)list)
   (map:int64) (slf:int64) (tlf:int64) (tl:int64) (tt:int64) (ma:int64)
   (ml:num) (mv:num) (mfound:(byte)list->bool) (mdata:(byte)list->int64)
   (mval:(byte)list->(byte)list) (nwf:int64) (dif:int64) (mdf:int64)
   (duf:int64) (szf:int64) (fnf:int64) (xff:int64) (fcf:int64)
   (mds:num->int64) (H:num->(byte)list->(byte)list) (ka:int64) (kl:num)
   (mdr:num->int64->num->(byte)list->bool) (ko:num->K) (m:num) (minb:byte)
   (av0:byte) (sm:int32) (eds:int32) (sc:int64) (skg:int64) (skm:int64)
   (scv:int64) (cc:int64) (ckg:int64) (ckm:int64) (ckc:int64) (gp:int64)
   (cnt:byte) (ids:int64) (idv:num) (p0:int64) (p1:int64) (p2:int64)
   (p3:int64) (d0:int16) (d1:int16) (d2:int16) (d3:int16) (cid:int16)
   (kd:num) (x2:int64) (cci:num) (ccp:num) (n:num) (arr:int64)
   (tys:num->int64) (iana:num->int16) (resp:num->byte) (minv:num->int16)
   (recvf:num->int64) (mfn:num->int64) (wo:num->num) (wl:num->num)
   (ed:num->(byte)list) (eb:num->bool) (cw':num->num) (eerr:num->num)
   (mb:num->bool) (mw':num->num) (merr:num->num) (msf:int64) (eccp:int64)
   (ecnt:byte) (ecurves:int64) (ecv:num->int64) (eids:num->int16) (c0:num)
   (sv0:byte) (ntab:num) (ver:num->int64) (ptab:num->int64) (ftab:num->byte)
   (mrv:num->byte) (c0e:num) (fle:byte) (actual0:byte) (mode0:int32)
   (cv0:byte) (htype0:int32) (wins1:(int64#num)list) (wins2:int64#num)
   (wins3:(int64#num)list) (wins4:(int64#num)list) (wins5:(int64#num)list)
   (wins6:(int64#num)list) (flg1:int32) (wins7:(int64#num)list)
   (res_a:num#int64) (pol:int64) (wins8:(int64#num)list)
   (wins9:(int64#num)list) (wins10:(int64#num)list) (wins11:(int64#num)list)
   (wins12:(int64#num)list) (wins13:(int64#num)list)
   (wins14:(int64#num)list) (vmin:byte) (ccx:num) (vact:byte)
   (res_v:num#int64).
     wins1 = [word pc,libs2n_size; word (pc + got_tls_get_addr),8; word (pc +
       got_s2n_null_sig_scheme),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el;
       conn,s2n_connection_size; config,s2n_config_size] /\
     wins2 = wire,(val ((word_subword csz (1,16):int16)) + 1) * 2 /\
     wins3 = [word_sub stackpointer (word 4880),4880; tlsb,libs2n_tls_size;
       conn,s2n_connection_size] /\
     wins4 = [word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el] /\
     wins5 = [tlsb,libs2n_tls_size; conn,s2n_connection_size; word_sub
       stackpointer (word 4880),4944] /\
     wins6 = [tlsb,libs2n_tls_size; conn,s2n_connection_size; word_add
       stackpointer (word 64),32] /\
     flg1 = (if s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
       (1,16):int16))) (word 255) then word_or flg (word 8) else flg) /\
     wins7 = [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
     res_a = s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1,16):int16))
       ncs av0 psk hm fex fwc fem fwm dc cs csv svv r b cr fs fc ciph boost v
       rafn cifn e /\
     pol = (if override = word 0 then cpolicy else override) /\
     wins8 = [word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       word (pc + got_tls_get_addr),8; word (pc + got_memmove),8; word (pc +
       got_strlen),8; word (pc + got_ctype_tolower_loc),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el; ma,ml;
       ka,kl; conn,s2n_connection_size; config,s2n_config_size] /\
     wins9 = [word_sub stackpointer (word 704),704; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; sec,8] /\
     wins10 = [tlsb,libs2n_tls_size; conn,s2n_connection_size; sec,8; word_sub
       stackpointer (word 4880),4944] /\
     wins11 = [tlsb,libs2n_tls_size; conn,s2n_connection_size; sec,8; word_add
       stackpointer (word 64),32] /\
     wins12 = [word_sub stackpointer (word 16),16; word_add stackpointer (word
       40),2; tlsb,libs2n_tls_size] /\
     wins13 = [tlsb,libs2n_tls_size; word_add stackpointer (word 64),32] /\
     wins14 = [tlsb,libs2n_tls_size; word_sub stackpointer (word 4880),4944] /\
     vmin = (if val sv1 <= val cv1 then sv1 else cv1) /\
     ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,val (if ecnt = word 0
       then word 0 else if exists i. i < val ecnt /\ eids i = word 23 then word
       (pc + data_s2n_ecc_curve_secp256r1) else ecv 0)] /\
     vact = (if val av0 <= 33 then vmin else av0) /\
     res_v = s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1,16):int16))
       ncs vmin psk hm fex fwc fem fwm dc cs csv svv r b cr fs fc ciph boost v
       rafn cifn e /\
     aligned 4096 (word pc:int64) /\
     pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     memset_contract msf ea el ev /\
     (forall i. i < n /\ MEM (iana i) s2n_supported_extensions_gcc13_O2 /\
       s2n_elp_error_gcc13_O2 true iana resp minv recvf mfn wo wl eb cw' eerr
       mb mw' merr ccx (s2n_elp_bytes_gcc13_O2 ccx 2808 704) i = NONE ==>
       (~(recvf i = word 0) ==> s2n_extension_recv_recv_contract_gcc13_O2
       (recvf i) 512 pc tga mmf msf tlsb ea el ev conn (s2n_elp_conn_gcc13_O2
       true iana resp minv wo wl cw' mw' ccx (s2n_elp_bytes_gcc13_O2 ccx 2808
       704) i) (word_add conn (word (wo i))) (wl i) (s2n_elp_bytes_gcc13_O2
       (s2n_elp_conn_gcc13_O2 true iana resp minv wo wl cw' mw' ccx
       (s2n_elp_bytes_gcc13_O2 ccx 2808 704) i) (wo i) (wl i)) (ed i) (eb i)
       (cw' i) (eerr i)) /\ (~(mfn i = word 0) ==>
       s2n_extension_is_missing_if_missing_contract_gcc13_O2 (mfn i) 256 pc tga
       mmf msf tlsb ea el ev conn (s2n_elp_conn_gcc13_O2 true iana resp minv wo
       wl cw' mw' ccx (s2n_elp_bytes_gcc13_O2 ccx 2808 704) i) (word_add conn
       (word (wo i))) (wl i) (s2n_elp_bytes_gcc13_O2 (s2n_elp_conn_gcc13_O2
       true iana resp minv wo wl cw' mw' ccx (s2n_elp_bytes_gcc13_O2 ccx 2808
       704) i) (wo i) (wl i)) (mb i) (mw' i) (merr i))) /\
     ~(conn = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 736),736)) (CONS (word
       0,1) wins4) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word (pc
       + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word pc,libs2n_size; word
       (pc + libs2n_data),libs2n_data_size; word_sub stackpointer (word
       736),736; tlsb,libs2n_tls_size; ea,el] /\
     (~(word_add conn (word 2808) = word 0) ==> val (word_add conn (word 2808))
       + 704 <= 2 EXP 64 /\ ALL (nonoverlapping (word_add conn (word
       2808),704)) [word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; word_sub stackpointer (word 736),736;
       tlsb,libs2n_tls_size; ea,el] /\ ALL (nonoverlapping (arr,8 * n))
       [word_sub stackpointer (word 736),736; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; word_add conn (word 2808),704] /\ (forall j. j
       < n ==> ~(tys j = word 0) /\ ALL (nonoverlapping (tys j,40)) [word_sub
       stackpointer (word 736),736; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; word_add conn (word 2808),704] /\ wo j + wl j
       <= 4280 /\ (wo j + wl j <= 80 \/ 89 <= wo j) /\ (wo j + wl j <= 2808 \/
       3512 <= wo j) /\ (MEM (iana j) s2n_supported_extensions_gcc13_O2 ==>
       (s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
       (s2n_extension_id_gcc13_O2 (iana j)) = word 0 ==> val
       (s2n_elp_psize_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
       (s2n_extension_id_gcc13_O2 (iana j))) = 0) /\ val
       (s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
       (s2n_extension_id_gcc13_O2 (iana j))) + val (s2n_elp_psize_gcc13_O2
       (s2n_elp_bytes_gcc13_O2 ccx 2808 704) (s2n_extension_id_gcc13_O2 (iana
       j))) < 2 EXP 64 /\ ALL (nonoverlapping (s2n_elp_pdata_gcc13_O2
       (s2n_elp_bytes_gcc13_O2 ccx 2808 704) (s2n_extension_id_gcc13_O2 (iana
       j)),val (s2n_elp_psize_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
       (s2n_extension_id_gcc13_O2 (iana j))))) [word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; word_sub stackpointer (word 736),736;
       tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size; word_add conn
       (word 2808),704]))) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     (~((word_subword csz (1,16):int16) = word 0) ==> ~(wire = word 0)) /\
     (~(wire = word 0) ==> val wire + (val ((word_subword csz (1,16):int16)) +
       1) * 2 <= 2 EXP 64) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ~(config = word 0) /\ ~(override
       = word 0 /\ cpolicy = word 0) /\ ~(cp = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 704),704)) [word 0,1;
       word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el; xa,0] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word (pc
       + libs2n_data),libs2n_data_size; ea,el; xa,0] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       [word_sub stackpointer (word 704),704; tlsb,libs2n_tls_size; word
       pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size; ea,el; xa,0])
       /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [word_sub stackpointer (word 704),704; tlsb,libs2n_tls_size; word
       pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size; ea,el; xa,0;
       conn,s2n_connection_size]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping
       (config,s2n_config_size)) [word_sub stackpointer (word 704),704;
       tlsb,libs2n_tls_size; conn,s2n_connection_size]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping wins2) wins9) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) wins9) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> contained (word_add pol (word
       8),8) (word (pc + libs2n_data),libs2n_data_size) /\ contained (cp,24)
       (word (pc + libs2n_data),libs2n_data_size) /\ contained (suites,8 * val
       ncs) (word (pc + libs2n_data),libs2n_data_size) /\ (forall i. i < val
       ncs ==> ~(cs i = word 0) /\ ~(s2n_sca_eff_gcc13_O2 vact cs csv i = word
       0) /\ contained (cs i,104) (word (pc + libs2n_data),libs2n_data_size) /\
       contained (s2n_sca_eff_gcc13_O2 vact cs csv i,104) (word (pc +
       libs2n_data),libs2n_data_size) /\ (~(s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 vact csv svv i) = word 0) ==> contained (word_add
       (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv i)) (word
       24),16) (word (pc + libs2n_data),libs2n_data_size)) /\
       (~(s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv i) = word 0)
       ==> contained (s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv
       i),8) (word (pc + libs2n_data),libs2n_data_size))) /\ (forall i. i < 36
       /\ ~(rafn i = word 0) ==> contained (rafn i,8) (word (pc +
       libs2n_data),libs2n_data_size))) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> (forall i. i < val ncs ==>
       (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv i) = word 0)
       /\ ~(fs i = word 0) ==> s2n_kex_supported_callback_contract_gcc13_O2 (fs
       i) 512 pc tga tlsb ea el ev (s2n_sca_eff_gcc13_O2 vact cs csv i)
       (s2n_sca_effv_gcc13_O2 vact csv svv i) conn (if val av0 <= 33 then
       s2n_prch_splice_gcc13_O2 c1 0 900 [159,1,val vmin] else
       s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,val (if kd = 1 \/ kd = 2 then
       word 0 else if kd = 3 then cc else if kd = 4 then x2 else sc);
       660,16,val (if kd = 1 then ckg else if kd = 3 \/ kd = 4 then word 0 else
       skg) + 2 EXP 64 * val (if kd = 1 then ckm else if kd = 3 then word 0
       else skm); 748,8,val (if kd = 1 then ckc else if kd = 3 then word 0 else
       scv)]) (if val av0 <= 33 then c2 else s2n_prch_splice_gcc13_O2 c2 0 3368
       [1116,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word_or htype2 (word
       16) else htype2); 1148,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word
       2 else sm); 3208,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then if eds =
       word 1 then word 4 else eds else eds)]) xa 0 xv (r i) (b i)) /\
       (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv i) = word 0)
       /\ ~(fc i = word 0) ==> s2n_kex_configure_callback_contract_gcc13_O2 (fc
       i) 512 pc tga tlsb ea el ev (s2n_sca_eff_gcc13_O2 vact cs csv i)
       (s2n_sca_effv_gcc13_O2 vact csv svv i) conn (if val av0 <= 33 then
       s2n_prch_splice_gcc13_O2 c1 0 900 [159,1,val vmin] else
       s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,val (if kd = 1 \/ kd = 2 then
       word 0 else if kd = 3 then cc else if kd = 4 then x2 else sc);
       660,16,val (if kd = 1 then ckg else if kd = 3 \/ kd = 4 then word 0 else
       skg) + 2 EXP 64 * val (if kd = 1 then ckm else if kd = 3 then word 0
       else skm); 748,8,val (if kd = 1 then ckc else if kd = 3 then word 0 else
       scv)]) (if val av0 <= 33 then c2 else s2n_prch_splice_gcc13_O2 c2 0 3368
       [1116,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word_or htype2 (word
       16) else htype2); 1148,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word
       2 else sm); 3208,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then if eds =
       word 1 then word 4 else eds else eds)]) xa 0 xv (cr i)))) /\
     ~(sec = word 0) /\
     ~bit 5 fl8 /\
     704 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       704),704; conn,s2n_connection_size; sec,8; tlsb,libs2n_tls_size] /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208)) wins4 /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) wins7 /\ (~(a_ch t = word 0) ==> ALL
       (nonoverlapping (word_add (a_ch t) (word 8),8)) wins7 /\ (~(a_hd t =
       word 0) ==> ALL (nonoverlapping (a_hd t,68)) wins7))) /\
     64 <= val stackpointer /\
     208 <= val stackpointer /\
     ~(config = word 0) /\
     ~(mode = word 1) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       208),208; conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word (pc +
       libs2n_data),libs2n_data_size; ea,el; config,s2n_config_size] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 64),128) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),128)) wins1 /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word (pc +
       got_tls_get_addr),8; word (pc + got_s2n_null_sig_scheme),8; word (pc +
       data_s_s2n_stack_traces_enabled),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,libs2n_size;
       word (pc + got_tls_get_addr),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; word_sub stackpointer (word 64),128;
       tlsb,libs2n_tls_size; ea,el] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + data_s2n_ecdsa_sha1) \/ x =
       word (pc + data_s2n_rsa_pkcs1_md5_sha1) \/ (exists i. i < a_count /\ x =
       a_sch i)) ==> nonoverlapping (word_sub stackpointer (word 64),128)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,s2n_connection_size; tlsb,libs2n_tls_size]) /\
     nonoverlapping (word_sub stackpointer (word 32),32) (word pc,libs2n_size)
       /\
     (~(conn = word 0) ==> nonoverlapping (conn,s2n_connection_size) (word_sub
       stackpointer (word 32),32)) /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,libs2n_size; ea,el; word
       (pc + libs2n_data),libs2n_data_size] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       (CONS (word pc,libs2n_size) wins7) /\ (~(sec = word 0) ==> ALL
       (nonoverlapping (sec,8)) wins7) /\ (~(config = word 0) ==> ALL
       (nonoverlapping (config,s2n_config_size)) wins7 /\ (~(override = word 0
       /\ cpolicy = word 0) ==> ALL (nonoverlapping (pol,72)) wins7 /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) wins7 /\ ALL
       (nonoverlapping (a_sarr,8 * a_count)) wins7 /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) wins7 /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) wins7))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       wins9 /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping (pol,72)) wins9 /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) wins9 /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) wins9 /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==> ALL
       (nonoverlapping (a_sch i,56)) wins9 /\ ALL (nonoverlapping (word_add
       (a_curve i) (word 4),4)) wins9)))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) wins9 /\ (~(a_ch t = word 0) ==> ALL
       (nonoverlapping (word_add (a_ch t) (word 8),8)) wins9 /\ (~(a_hd t =
       word 0) ==> ALL (nonoverlapping (a_hd t,68)) wins9))) /\
     ALL (nonoverlapping (sec,8)) [config,s2n_config_size] /\
     (forall i. i < val ncs ==> ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       vact csv svv i) = word (pc + data_s2n_rsa))) /\
     (forall i. i < val ncs /\ ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       vact csv svv i) = word 0) ==> contained (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 vact csv svv i),1) (word (pc +
       libs2n_data),libs2n_data_size)) /\
     (forall i. i < val ncs ==> val (s2n_sca_eff_gcc13_O2 vact cs csv i) + 104
       <= 2 EXP 64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16)) [word
       pc,libs2n_size; word (pc + got_tls_get_addr),8; word (pc +
       got_memmove),8; word (pc + data_s_s2n_stack_traces_enabled),1;
       tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word (pc
       + got_tls_get_addr),8; word (pc + got_memmove),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(word_add stackpointer (word 40) = word 0) /\ ~(word_add ocs (word 24) =
       word 0) ==> nonoverlapping (word_add stackpointer (word 40),2) (word
       pc,libs2n_size) /\ nonoverlapping (word_add stackpointer (word 40),2)
       (ea,el) /\ nonoverlapping (word_add ocs (word 24),2) (word_sub
       stackpointer (word 16),16)) /\
     LENGTH la = 2 /\
     ~(word_add ocs (word 24) = word 0) /\
     ~(word_add stackpointer (word 40) = word 0) /\
     4880 <= val stackpointer /\
     nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer (word
       16),16) /\
     nonoverlapping (word_add stackpointer (word 40),2) (word_sub stackpointer
       (word 16),16) /\
     ALL (nonoverlapping (word_add stackpointer (word 40),2))
       [conn,s2n_connection_size; sec,8; word_add ocs (word 24),2; ea,el;
       tlsb,libs2n_tls_size; word (pc + libs2n_data),libs2n_data_size; word
       pc,libs2n_size] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       wins12 /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping (pol,72)) wins12 /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) wins12 /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) wins12 /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==>
       ALL (nonoverlapping (a_sch i,56)) wins12 /\ ALL (nonoverlapping
       (word_add (a_curve i) (word 4),4)) wins12)))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) wins12 /\ (~(a_ch t = word 0) ==>
       ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) wins12 /\ (~(a_hd t
       = word 0) ==> ALL (nonoverlapping (a_hd t,68)) wins12))) /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word_sub stackpointer
       (word 16),16; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 16),16;
       tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word (pc + libs2n_data),libs2n_data_size)) wins12 /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       wins12) /\
     (~(wire = word 0) ==> ALL (nonoverlapping wins2) wins12) /\
     s2n_alpns_strlen_contract slf ea el ev /\
     s2n_bctl_tolower_loc_contract tlf ea el ev tl tt /\
     s2n_fcm_lookup_contract_gcc13_O2 pc 4096 tga mcf nwf dif mdf duf szf fnf
       xff fcf mds H ka kl mdr ko tlsb ea el ev /\
     s2n_map_gcc13_O2 H map ma ml mv mfound mdata mval /\
     (forall k. mfound k ==> LENGTH (mval k) = 32 /\ nonoverlapping (mdata
       k,32) (word_add conn (word 1440),64)) /\
     (exists i. i < 256 /\ EL i sn = word 0) /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 4880),4880) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4880)) wins8 /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word (pc
       + libs2n_data),libs2n_data_size; word (pc + got_tls_get_addr),8; word
       (pc + got_memmove),8; word (pc + got_strlen),8; word (pc +
       got_ctype_tolower_loc),8; word (pc + data_s_s2n_stack_traces_enabled),1;
       ea,el; ma,ml; ka,kl; conn,s2n_connection_size; config,s2n_config_size]
       /\
     ALL (nonoverlapping (ka,kl)) [word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; word (pc + got_tls_get_addr),8; word (pc
       + got_memmove),8; word (pc + got_strlen),8; word (pc +
       got_ctype_tolower_loc),8; word (pc + data_s_s2n_stack_traces_enabled),1;
       ea,el; ma,ml; conn,s2n_connection_size; config,s2n_config_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word pc,libs2n_size; word
       (pc + libs2n_data),libs2n_data_size; word (pc + got_tls_get_addr),8;
       word (pc + got_memmove),8; word (pc + got_strlen),8; word (pc +
       got_ctype_tolower_loc),8; word (pc + data_s_s2n_stack_traces_enabled),1;
       ea,el; ma,ml] /\
     HD sn = word 0 /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       [word_sub stackpointer (word 4880),4880] /\ (~(override = word 0 /\
       cpolicy = word 0) ==> ALL (nonoverlapping (pol,72)) [word_sub
       stackpointer (word 4880),4880] /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word 4880),4880]
       /\ ALL (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer
       (word 4880),4880] /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==>
       ALL (nonoverlapping (a_sch i,56)) [word_sub stackpointer (word
       4880),4880] /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4))
       [word_sub stackpointer (word 4880),4880])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) [word_sub stackpointer (word
       4880),4880] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add
       (a_ch t) (word 8),8)) [word_sub stackpointer (word 4880),4880] /\
       (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68)) [word_sub
       stackpointer (word 4880),4880]))) /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 4880),4880] /\
     nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer (word
       4880),4880) /\
     (~(psk = word 0) ==> nonoverlapping (word_add psk (word 56),4) (word_sub
       stackpointer (word 4880),4880)) /\
     (~(wire = word 0) ==> nonoverlapping wins2 (word_sub stackpointer (word
       4880),4880)) /\
     nonoverlapping (word_add ocs (word 24),2) (tlsb,libs2n_tls_size) /\
     nonoverlapping (word_add ocs (word 24),2) (conn,s2n_connection_size) /\
     ~(override = word 0 /\ cpolicy = word 0) /\
     (33 < val av0 ==> s2n_sks_kind_gcc13_O2 ((sc = word 0 <=> skg = word 0) \/
       config = word 0 \/ override = word 0 /\ cpolicy = word 0) ckg ckm skg
       (~(gp = word 0) /\ s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv
       (val cnt) < val cnt) cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1
       d2 d3 idv (val cnt)) = kd) /\
     (33 < val av0 ==> s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3
       (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) = x2) /\
     (33 < val av0 ==> ~(gp = word 0) ==> ALL (nonoverlapping (gp,16)) wins3 /\
       ALL (nonoverlapping (ids,2 * val cnt)) wins3 /\ ALL (nonoverlapping
       (p0,2)) wins3 /\ ALL (nonoverlapping (p1,2)) wins3 /\ ALL
       (nonoverlapping (p2,2)) wins3 /\ ALL (nonoverlapping (p3,2)) wins3 /\
       ALL (nonoverlapping (cc,2)) wins3) /\
     s2n_elp_conn_gcc13_O2 true iana resp minv wo wl cw' mw' ccx
       (s2n_elp_bytes_gcc13_O2 ccx 2808 704) n = ccp /\
     LENGTH sn = 256 /\
     num_of_bytelist sn = s2n_elp_bytes_gcc13_O2 ccp 2128 256 /\
     word (s2n_elp_bytes_gcc13_O2 ccp 0 4) = flg /\
     word (s2n_elp_bytes_gcc13_O2 ccp 1504 1) = fex /\
     word (s2n_elp_bytes_gcc13_O2 ccp 1505 1) = fwc /\
     word (s2n_elp_bytes_gcc13_O2 ccp 8 8) = config /\
     word (s2n_elp_bytes_gcc13_O2 ccp 176 8) = sec /\
     word (s2n_elp_bytes_gcc13_O2 ccp 3586 1) = fl8 /\
     word (s2n_elp_bytes_gcc13_O2 ccp 3512 8) = wire /\
     word (s2n_elp_bytes_gcc13_O2 ccp 3520 4) = csz /\
     word (s2n_elp_bytes_gcc13_O2 ccp 161 1) = cv1 /\
     word (s2n_elp_bytes_gcc13_O2 ccp 162 1) = sv1 /\
     word (s2n_elp_bytes_gcc13_O2 ccp 2056 1) = rf /\
     word (s2n_elp_bytes_gcc13_O2 ccp 16 8) = override /\
     word (s2n_elp_bytes_gcc13_O2 ccp 1592 8) = psk /\
     s2n_elp_bytes_gcc13_O2 ccp 912 3368 = c2 /\
     (forall t. t < 3 ==> word (s2n_elp_bytes_gcc13_O2 ccp (1440 + 8 * t) 8) =
       fem t) /\
     (forall t. t < 3 ==> word (s2n_elp_bytes_gcc13_O2 ccp (1472 + 8 * t) 8) =
       fwm t) /\
     word (s2n_elp_bytes_gcc13_O2 ccp 92 4) = mode /\
     word (s2n_elp_bytes_gcc13_O2 ccp 2028 4) = htype2 /\
     word (s2n_elp_bytes_gcc13_O2 ccp 2032 4) = mn /\
     word (s2n_elp_bytes_gcc13_O2 ccp 1416 8) = a_cur /\
     word (s2n_elp_bytes_gcc13_O2 ccp 1152 4) = a_ptype /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 ccp (1440 + 8 * t) 8) =
       fem t) /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 ccp (1472 + 8 * t) 8) =
       fwm t) /\
     word (s2n_elp_bytes_gcc13_O2 ccp 163 1) = av0 /\
     s2n_elp_bytes_gcc13_O2 ccp 4 900 = c1 /\
     word (s2n_elp_bytes_gcc13_O2 ccp 2060 4) = sm /\
     word (s2n_elp_bytes_gcc13_O2 ccp 4120 4) = eds /\
     word (s2n_elp_bytes_gcc13_O2 ccp 600 8) = sc /\
     word (s2n_elp_bytes_gcc13_O2 ccp 664 8) = skg /\
     word (s2n_elp_bytes_gcc13_O2 ccp 672 8) = skm /\
     word (s2n_elp_bytes_gcc13_O2 ccp 752 8) = scv /\
     word (s2n_elp_bytes_gcc13_O2 ccp 648 8) = cc /\
     word (s2n_elp_bytes_gcc13_O2 ccp 768 8) = ckg /\
     word (s2n_elp_bytes_gcc13_O2 ccp 776 8) = ckm /\
     word (s2n_elp_bytes_gcc13_O2 ccp 856 8) = ckc /\
     word (s2n_elp_bytes_gcc13_O2 ccp 616 8) = p0 /\
     word (s2n_elp_bytes_gcc13_O2 ccp (616 + 8) 8) = p1 /\
     word (s2n_elp_bytes_gcc13_O2 ccp (616 + 16) 8) = p2 /\
     word (s2n_elp_bytes_gcc13_O2 ccp (616 + 24) 8) = p3 /\
     s2n_elp_bytes_gcc13_O2 ccp 1412 1 = LENGTH a_ss /\
     (forall i. i < LENGTH a_ss ==> word (s2n_elp_bytes_gcc13_O2 ccp (1156 + 2
       * i) 2) = EL i a_ss) /\
     ~(word_add stackpointer (word 56) = word 0) /\
     ALL (nonoverlapping (word_add stackpointer (word 56),8)) [word
       pc,libs2n_size; word (pc + got_tls_get_addr),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; word_sub stackpointer (word 16),16;
       tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size;
       config,s2n_config_size] /\
     (~(override = word 0 /\ cpolicy = word 0) ==> nonoverlapping (word_add
       stackpointer (word 56),8) (pol,72)) /\
     (~(eccp = word 0) ==> contained (eccp,16) (word (pc +
       libs2n_data),libs2n_data_size) /\ contained (ecurves,8 * val ecnt) (word
       (pc + libs2n_data),libs2n_data_size) /\ (forall i. i < val ecnt ==>
       contained (ecv i,2) (word (pc + libs2n_data),libs2n_data_size))) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) (CONS (word
       0,1) wins4) /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word pc,libs2n_size; word
       (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
       word_sub stackpointer (word 4880),4944] /\
     (~(word_add conn (word 2808) = word 0) ==> ALL (nonoverlapping (word_add
       conn (word 2808),704)) [word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el; word_sub
       stackpointer (word 4880),4944] /\ ALL (nonoverlapping (arr,8 * n))
       [tlsb,libs2n_tls_size; conn,s2n_connection_size; word_add conn (word
       2808),704; word_sub stackpointer (word 4880),4944] /\ (forall j. j < n
       ==> ALL (nonoverlapping (tys j,40)) [tlsb,libs2n_tls_size;
       conn,s2n_connection_size; word_add conn (word 2808),704; word_sub
       stackpointer (word 4880),4944] /\ (MEM (iana j)
       s2n_supported_extensions_gcc13_O2 ==> ALL (nonoverlapping
       (s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
       (s2n_extension_id_gcc13_O2 (iana j)),val (s2n_elp_psize_gcc13_O2
       (s2n_elp_bytes_gcc13_O2 ccx 2808 704) (s2n_extension_id_gcc13_O2 (iana
       j))))) [word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size; word_add conn
       (word 2808),704; word_sub stackpointer (word 4880),4944]))) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) [word 0,1;
       word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el; xa,0] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       [tlsb,libs2n_tls_size; word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; ea,el; xa,0; word_sub stackpointer (word
       4880),4944]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [tlsb,libs2n_tls_size; word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; ea,el; xa,0; conn,s2n_connection_size;
       word_sub stackpointer (word 4880),4944]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping
       (config,s2n_config_size)) wins5) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping wins2) wins10) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) wins10) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944))
       [conn,s2n_connection_size; sec,8; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) wins4 /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) wins14 /\ (~(a_ch t = word 0) ==>
       ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) wins14 /\ (~(a_hd t
       = word 0) ==> ALL (nonoverlapping (a_hd t,68)) wins14))) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944))
       [conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 4880),4944) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) wins1 /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,libs2n_size;
       word (pc + got_tls_get_addr),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el;
       word_sub stackpointer (word 4880),4944] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + data_s2n_ecdsa_sha1) \/ x =
       word (pc + data_s2n_rsa_pkcs1_md5_sha1) \/ (exists i. i < a_count /\ x =
       a_sch i)) ==> nonoverlapping (word_sub stackpointer (word 4880),4944)
       (word_add x (word 20),4)) /\
     nonoverlapping (word_sub stackpointer (word 4880),4944) (word
       pc,libs2n_size) /\
     (~(conn = word 0) ==> nonoverlapping (conn,s2n_connection_size) (word_sub
       stackpointer (word 4880),4944)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) [word
       pc,libs2n_size; ea,el; word (pc + libs2n_data),libs2n_data_size] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       (CONS (word pc,libs2n_size) wins14) /\ (~(sec = word 0) ==> ALL
       (nonoverlapping (sec,8)) wins14) /\ (~(config = word 0) ==> ALL
       (nonoverlapping (config,s2n_config_size)) wins14 /\ (~(override = word 0
       /\ cpolicy = word 0) ==> ALL (nonoverlapping (pol,72)) wins14 /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) wins14 /\ ALL
       (nonoverlapping (a_sarr,8 * a_count)) wins14 /\ (forall i. i < a_count
       /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) wins14 /\
       ALL (nonoverlapping (word_add (a_curve i) (word 4),4)) wins14))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       wins10 /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping (pol,72)) wins10 /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) wins10 /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) wins10 /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==>
       ALL (nonoverlapping (a_sch i,56)) wins10 /\ ALL (nonoverlapping
       (word_add (a_curve i) (word 4),4)) wins10)))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) wins10 /\ (~(a_ch t = word 0) ==>
       ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) wins10 /\ (~(a_hd t
       = word 0) ==> ALL (nonoverlapping (a_hd t,68)) wins10))) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) [word
       pc,libs2n_size; word (pc + got_tls_get_addr),8; word (pc +
       got_memmove),8; word (pc + data_s_s2n_stack_traces_enabled),1;
       tlsb,libs2n_tls_size; ea,el] /\
     (~(word_add stackpointer (word 40) = word 0) /\ ~(word_add ocs (word 24) =
       word 0) ==> nonoverlapping (word_sub stackpointer (word 4880),4944)
       (word pc,libs2n_size) /\ nonoverlapping (word_sub stackpointer (word
       4880),4944) (ea,el) /\ nonoverlapping (word_add ocs (word 24),2)
       (word_sub stackpointer (word 4880),4944)) /\
     nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer (word
       4880),4944) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944))
       [conn,s2n_connection_size; sec,8; word_add ocs (word 24),2; ea,el;
       tlsb,libs2n_tls_size; word (pc + libs2n_data),libs2n_data_size; word
       pc,libs2n_size] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       wins14 /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping (pol,72)) wins14 /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) wins14 /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) wins14 /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==>
       ALL (nonoverlapping (a_sch i,56)) wins14 /\ ALL (nonoverlapping
       (word_add (a_curve i) (word 4),4)) wins14)))) /\
     ALL (nonoverlapping (conn,s2n_connection_size)) wins14 /\
     ALL (nonoverlapping (sec,8)) wins14 /\
     ALL (nonoverlapping (word (pc + libs2n_data),libs2n_data_size)) wins14 /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       wins14) /\
     (~(wire = word 0) ==> ALL (nonoverlapping wins2) wins14) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) wins8 /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       [word_sub stackpointer (word 4880),4944] /\ (~(override = word 0 /\
       cpolicy = word 0) ==> ALL (nonoverlapping (pol,72)) [word_sub
       stackpointer (word 4880),4944] /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word 4880),4944]
       /\ ALL (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer
       (word 4880),4944] /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==>
       ALL (nonoverlapping (a_sch i,56)) [word_sub stackpointer (word
       4880),4944] /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4))
       [word_sub stackpointer (word 4880),4944])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) [word_sub stackpointer (word
       4880),4944] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add
       (a_ch t) (word 8),8)) [word_sub stackpointer (word 4880),4944] /\
       (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68)) [word_sub
       stackpointer (word 4880),4944]))) /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 4880),4944] /\
     (~(psk = word 0) ==> nonoverlapping (word_add psk (word 56),4) (word_sub
       stackpointer (word 4880),4944)) /\
     (~(wire = word 0) ==> nonoverlapping wins2 (word_sub stackpointer (word
       4880),4944)) /\
     (33 < val av0 ==> ~(gp = word 0) ==> ALL (nonoverlapping (gp,16)) wins5 /\
       ALL (nonoverlapping (ids,2 * val cnt)) wins5 /\ ALL (nonoverlapping
       (p0,2)) wins5 /\ ALL (nonoverlapping (p1,2)) wins5 /\ ALL
       (nonoverlapping (p2,2)) wins5 /\ ALL (nonoverlapping (p3,2)) wins5 /\
       ALL (nonoverlapping (cc,2)) wins5) /\
     ~(ocs = word 0) /\
     ver ntab = word 0 /\
     (forall i. i < ntab ==> ~(ver i = word 0)) /\
     ntab <= 216 /\
     ~(pol = word 0) /\
     ~(word_add stackpointer (word 48) = word 0) /\
     cci = (if s2n_sps_supports_tls13_gcc13_O2 pol ntab ptab ftab cp ncs mrv
       then c0 else s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,(if val sv0 <= 33
       then val sv0 else 33) + 256 * (if val sv0 <= 33 then val sv0 else 33)])
       /\
     ALL (nonoverlapping (word_add stackpointer (word 64),32)) (CONS (word 0,1)
       wins4) /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word pc,libs2n_size; word
       (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
       word_add stackpointer (word 64),32] /\
     (~(word_add conn (word 2808) = word 0) ==> ALL (nonoverlapping (word_add
       conn (word 2808),704)) [word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el; word_add
       stackpointer (word 64),32] /\ ALL (nonoverlapping (arr,8 * n))
       [tlsb,libs2n_tls_size; conn,s2n_connection_size; word_add conn (word
       2808),704; word_add stackpointer (word 64),32] /\ (forall j. j < n ==>
       ALL (nonoverlapping (tys j,40)) [tlsb,libs2n_tls_size;
       conn,s2n_connection_size; word_add conn (word 2808),704; word_add
       stackpointer (word 64),32] /\ (MEM (iana j)
       s2n_supported_extensions_gcc13_O2 ==> ALL (nonoverlapping
       (s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
       (s2n_extension_id_gcc13_O2 (iana j)),val (s2n_elp_psize_gcc13_O2
       (s2n_elp_bytes_gcc13_O2 ccx 2808 704) (s2n_extension_id_gcc13_O2 (iana
       j))))) [word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size; word_add conn
       (word 2808),704; word_add stackpointer (word 64),32]))) /\
     ALL (nonoverlapping (word_add stackpointer (word 64),32)) [word 0,1; word
       pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el; xa,0] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       [tlsb,libs2n_tls_size; word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; ea,el; xa,0; word_add stackpointer (word
       64),32]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [tlsb,libs2n_tls_size; word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; ea,el; xa,0; conn,s2n_connection_size;
       word_add stackpointer (word 64),32]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping
       (config,s2n_config_size)) wins6) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping wins2) wins11) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) wins11) /\
     ALL (nonoverlapping (word_add stackpointer (word 64),32))
       [conn,s2n_connection_size; sec,8; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word_add stackpointer (word 64),32)) wins4 /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) wins13 /\ (~(a_ch t = word 0) ==>
       ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) wins13 /\ (~(a_hd t
       = word 0) ==> ALL (nonoverlapping (a_hd t,68)) wins13))) /\
     ALL (nonoverlapping (word_add stackpointer (word 64),32))
       [conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     nonoverlapping (word 0,1) (word_add stackpointer (word 64),32) /\
     ALL (nonoverlapping (word_add stackpointer (word 64),32)) wins1 /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,libs2n_size;
       word (pc + got_tls_get_addr),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el;
       word_add stackpointer (word 64),32] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + data_s2n_ecdsa_sha1) \/ x =
       word (pc + data_s2n_rsa_pkcs1_md5_sha1) \/ (exists i. i < a_count /\ x =
       a_sch i)) ==> nonoverlapping (word_add stackpointer (word 64),32)
       (word_add x (word 20),4)) /\
     nonoverlapping (word_add stackpointer (word 64),32) (word pc,libs2n_size)
       /\
     (~(conn = word 0) ==> nonoverlapping (conn,s2n_connection_size) (word_add
       stackpointer (word 64),32)) /\
     ALL (nonoverlapping (word_add stackpointer (word 64),32)) [word
       pc,libs2n_size; ea,el; word (pc + libs2n_data),libs2n_data_size] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       (CONS (word pc,libs2n_size) wins13) /\ (~(sec = word 0) ==> ALL
       (nonoverlapping (sec,8)) wins13) /\ (~(config = word 0) ==> ALL
       (nonoverlapping (config,s2n_config_size)) wins13 /\ (~(override = word 0
       /\ cpolicy = word 0) ==> ALL (nonoverlapping (pol,72)) wins13 /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) wins13 /\ ALL
       (nonoverlapping (a_sarr,8 * a_count)) wins13 /\ (forall i. i < a_count
       /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) wins13 /\
       ALL (nonoverlapping (word_add (a_curve i) (word 4),4)) wins13))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       wins11 /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping (pol,72)) wins11 /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) wins11 /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) wins11 /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==>
       ALL (nonoverlapping (a_sch i,56)) wins11 /\ ALL (nonoverlapping
       (word_add (a_curve i) (word 4),4)) wins11)))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) wins11 /\ (~(a_ch t = word 0) ==>
       ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) wins11 /\ (~(a_hd t
       = word 0) ==> ALL (nonoverlapping (a_hd t,68)) wins11))) /\
     ALL (nonoverlapping (word_add stackpointer (word 64),32)) [word
       pc,libs2n_size; word (pc + got_tls_get_addr),8; word (pc +
       got_memmove),8; word (pc + data_s_s2n_stack_traces_enabled),1;
       tlsb,libs2n_tls_size; ea,el] /\
     (~(word_add stackpointer (word 40) = word 0) /\ ~(word_add ocs (word 24) =
       word 0) ==> nonoverlapping (word_add stackpointer (word 64),32) (word
       pc,libs2n_size) /\ nonoverlapping (word_add stackpointer (word 64),32)
       (ea,el) /\ nonoverlapping (word_add ocs (word 24),2) (word_add
       stackpointer (word 64),32)) /\
     nonoverlapping (word_add ocs (word 24),2) (word_add stackpointer (word
       64),32) /\
     ALL (nonoverlapping (word_add stackpointer (word 64),32))
       [conn,s2n_connection_size; sec,8; word_add ocs (word 24),2; ea,el;
       tlsb,libs2n_tls_size; word (pc + libs2n_data),libs2n_data_size; word
       pc,libs2n_size] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       wins13 /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping (pol,72)) wins13 /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) wins13 /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) wins13 /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==>
       ALL (nonoverlapping (a_sch i,56)) wins13 /\ ALL (nonoverlapping
       (word_add (a_curve i) (word 4),4)) wins13)))) /\
     ALL (nonoverlapping (conn,s2n_connection_size)) wins13 /\
     ALL (nonoverlapping (sec,8)) wins13 /\
     ALL (nonoverlapping (word (pc + libs2n_data),libs2n_data_size)) wins13 /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       wins13) /\
     (~(wire = word 0) ==> ALL (nonoverlapping wins2) wins13) /\
     ALL (nonoverlapping (word_add stackpointer (word 64),32)) wins8 /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       [word_add stackpointer (word 64),32] /\ (~(override = word 0 /\ cpolicy
       = word 0) ==> ALL (nonoverlapping (pol,72)) [word_add stackpointer (word
       64),32] /\ (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16))
       [word_add stackpointer (word 64),32] /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) [word_add stackpointer (word 64),32] /\ (forall i. i < a_count
       /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_add
       stackpointer (word 64),32] /\ ALL (nonoverlapping (word_add (a_curve i)
       (word 4),4)) [word_add stackpointer (word 64),32])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) [word_add stackpointer (word 64),32]
       /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add (a_ch t) (word
       8),8)) [word_add stackpointer (word 64),32] /\ (~(a_hd t = word 0) ==>
       ALL (nonoverlapping (a_hd t,68)) [word_add stackpointer (word 64),32])))
       /\
     ALL (nonoverlapping (sec,8)) [word_add stackpointer (word 64),32] /\
     (~(psk = word 0) ==> nonoverlapping (word_add psk (word 56),4) (word_add
       stackpointer (word 64),32)) /\
     (~(wire = word 0) ==> nonoverlapping wins2 (word_add stackpointer (word
       64),32)) /\
     (33 < val av0 ==> ~(gp = word 0) ==> ALL (nonoverlapping (gp,16)) wins6 /\
       ALL (nonoverlapping (ids,2 * val cnt)) wins6 /\ ALL (nonoverlapping
       (p0,2)) wins6 /\ ALL (nonoverlapping (p1,2)) wins6 /\ ALL
       (nonoverlapping (p2,2)) wins6 /\ ALL (nonoverlapping (p3,2)) wins6 /\
       ALL (nonoverlapping (cc,2)) wins6) /\
     val stackpointer + 96 <= 2 EXP 64 /\
     bit 4 fle /\
     nonoverlapping (word_add stackpointer (word 32),32) (word pc,libs2n_size)
       /\
     (~(conn = word 0) ==> nonoverlapping (conn,s2n_connection_size) (word_add
       stackpointer (word 32),32)) /\
     word (s2n_elp_bytes_gcc13_O2 c0e 3586 1) = fle /\
     word (s2n_elp_bytes_gcc13_O2 c0e 163 1) = actual0 /\
     word (s2n_elp_bytes_gcc13_O2 c0e 92 4) = mode0 /\
     word (s2n_elp_bytes_gcc13_O2 c0e 161 1) = cv0 /\
     word (s2n_elp_bytes_gcc13_O2 c0e 2028 4) = htype0 /\
     c0 = (if bit 1 fle \/ 33 < val (s2n_connection_protocol_version_gcc13_O2
       actual0 mode0 cv0 sv0) /\ ~(word_and (word 16) htype0 = word 0) then c0e
       else s2n_prch_splice_gcc13_O2 c0e 0 4280 [3586,1,val (word_or fle (word
       2))])
     ==> ensures arm
          (\s.
               aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + s2n_client_hello_recv) /\
               read SP s = word_add stackpointer (word 96) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               read X19 s = x19_init /\
               read X20 s = x20_init /\
               read X29 s = x29_init /\
               read (memory :> bytes (conn,s2n_connection_size)) s = c0e /\
               read (memory :> bytes64 (word (pc + data_extension_lists))) s =
                 arr /\
               read (memory :> bytes8 (word (pc + 1048896))) s = word n /\
               (forall j. j < n ==> read (memory :> bytes64 (word_add arr (word
                 (8 * j)))) s = tys j /\ read (memory :> bytes16 (tys j)) s =
                 iana j /\ read (memory :> bytes8 (word_add (tys j) (word 2)))
                 s = resp j /\ read (memory :> bytes16 (word_add (tys j) (word
                 4))) s = minv j /\ read (memory :> bytes64 (word_add (tys j)
                 (word 16))) s = recvf j /\ read (memory :> bytes64 (word_add
                 (tys j) (word 32))) s = mfn j /\ (MEM (iana j)
                 s2n_supported_extensions_gcc13_O2 ==> read (memory :> bytelist
                 (s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
                 (s2n_extension_id_gcc13_O2 (iana j)),val
                 (s2n_elp_psize_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
                 (s2n_extension_id_gcc13_O2 (iana j))))) s = ed j)) /\
               (forall i. i < 60 ==> read (memory :> bytes8 (word (pc +
                 data_s2n_extension_ianas_to_ids + i))) s = word
                 (s2n_extension_id_gcc13_O2 (word i))) /\
               read (memory :> bytes64 (word (pc + got_tls_get_addr))) s = tga
                 /\
               read (memory :> bytes64 (word (pc + got_memmove))) s = mmf /\
               read (memory :> bytes64 (word (pc + got_memset))) s = msf /\
               read (memory :> bytes8 (word (pc +
                 data_s_s2n_stack_traces_enabled))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes8 pol) s = minb /\
               read (memory :> bytes64 (word_add config (word 16))) s = map /\
               read (memory :> bytes (ma,ml)) s = mv /\
               read (memory :> bytes64 (word (pc + got_strlen))) s = slf /\
               read (memory :> bytes64 (word (pc + got_ctype_tolower_loc))) s =
                 tlf /\
               read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 8))) s =
                 word (pc + s2n_evp_hash_init) /\
               read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 16))) s
                 = word (pc + s2n_evp_hash_update) /\
               read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 24))) s
                 = word (pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 48))) s
                 = word (pc + s2n_evp_hash_free) /\
               read (memory :> bytes (word (pc + data_s2n_evp_mds),72)) s =
                 s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64 (word (pc + got_memcmp))) s = mcf /\
               read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_new))) s =
                 nwf /\
               read (memory :> bytes64 (word (pc + got_EVP_DigestInit_ex))) s =
                 dif /\
               read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_md))) s = mdf
                 /\
               read (memory :> bytes64 (word (pc + got_EVP_DigestUpdate))) s =
                 duf /\
               read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_size))) s =
                 szf /\
               read (memory :> bytes64 (word (pc + got_EVP_DigestFinal_ex))) s
                 = fnf /\
               read (memory :> bytes64 (word (pc + got_EVP_DigestFinalXOF))) s
                 = xff /\
               read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_free))) s =
                 fcf /\
               read (memory :> bytes (ka,kl)) s = m /\
               read (memory :> bytes64 sec) s = ocs /\
               read (memory :> bytelist (word_add ocs (word 24),2)) s = la /\
               read (memory :> bytes64 (word (pc + got_s2n_chacha20_poly1305)))
                 s = word (pc + data_s2n_chacha20_poly1305) /\
               read (memory :> bytes64 (word_add config (word 96))) s = cpolicy
                 /\
               s2n_sca_wire_gcc13_O2 wire (word_zx ((word_subword csz
                 (1,16):int16))) (word 2) e s /\
               (~(wire = word 0) ==> read (memory :> bytelist (wire,2)) s =
                 tls_u16 v) /\
               read (memory :> bytes64 (word_add pol (word 8))) s = cp /\
               read (memory :> bytes16 cp) s = ncs /\
               read (memory :> bytes64 (word_add cp (word 8))) s = suites /\
               read (memory :> bytes8 (word_add cp (word 16))) s = boost /\
               (~(psk = word 0) ==> read (memory :> bytes32 (word_add psk (word
                 56))) s = hm) /\
               read (memory :> bytes (xa,0)) s = xv /\
               (forall t. t < 3 ==> read (memory :> bytes64 (word_add config
                 (word (24 + 8 * t)))) s = dc t) /\
               s2n_sca_data_gcc13_O2 pc (val ncs) suites vact cs csv svv fs fc
                 ciph rafn cifn s /\
               read (memory :> bytes8 config) s = fflags /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add config
                 (word (24 + 8 * t)))) s = dc t) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
                 bytes64 (word_add pol (word 24))) s = a_prefs) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> read (memory :> bytes8 a_prefs) s = word a_count) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> read (memory :> bytes64 (word_add a_prefs (word 8))) s
                 = a_sarr) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> read (memory :> bytes64
                 (word_add a_sarr (word (8 * i)))) s = a_sch i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes16 (a_sch i)) s = a_iana i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes32 (word_add (a_sch i) (word 16))) s = a_hash
                 i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes32 (word_add (a_sch i) (word 20))) s = a_alg
                 i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes8 (word_add (a_sch i) (word 24))) s = a_minv
                 i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes8 (word_add (a_sch i) (word 25))) s = a_maxv
                 i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes16 (word_add (a_sch i) (word 26))) s = a_lnid
                 i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes64 (word_add (a_sch i) (word 32))) s = a_curve
                 i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes32 (word_add (a_curve i) (word 4))) s = a_cnid
                 i)) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t)))
                 s = a_ch t) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t) = word 0) ==> read (memory :> bytes64
                 (word_add (s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm
                 t) (dc t)) (word 8))) s = a_pk t) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t) = word 0) ==> ~(a_ch t = word 0) ==> read
                 (memory :> bytes64 (word_add (a_ch t) (word 8))) s = a_hd t)
                 /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t) = word 0) ==> ~(a_ch t = word 0) ==> ~(a_hd
                 t = word 0) ==> read (memory :> bytes32 (a_hd t)) s = a_hpt t)
                 /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t) = word 0) ==> ~(a_ch t = word 0) ==> ~(a_hd
                 t = word 0) ==> read (memory :> bytes32 (word_add (a_hd t)
                 (word 64))) s = a_hnid t) /\
               read (memory :> bytes64 (word (pc + got_s2n_rsa))) s = word (pc
                 + data_s2n_rsa) /\
               read (memory :> bytes64 (word (pc + got_s2n_null_sig_scheme))) s
                 = word (pc + data_s2n_null_sig_scheme) /\
               read (memory :> bytes64 (word (pc +
                 got_s2n_rsa_pkcs1_md5_sha1))) s = word (pc +
                 data_s2n_rsa_pkcs1_md5_sha1) /\
               read (memory :> bytes64 (word (pc + got_s2n_ecdsa_sha1))) s =
                 word (pc + data_s2n_ecdsa_sha1) /\
               read (memory :> bytes64 (word (pc + got_s2n_rsa_pkcs1_sha1))) s
                 = word (pc + data_s2n_rsa_pkcs1_sha1) /\
               (forall j. j < val ncs ==> read (memory :> bytes
                 (s2n_sca_eff_gcc13_O2 vact cs csv j,104)) s =
                 s2n_sca_effv_gcc13_O2 vact csv svv j) /\
               (forall j. j < val ncs /\ ~(s2n_sca_kex_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 vact csv svv j) = word 0) ==> read
                 (memory :> bytes8 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
                 vact csv svv j))) s = eph j) /\
               (33 < val av0 ==> read (memory :> bytes64 (word_add pol (word
                 48))) s = gp) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes8 gp)
                 s = cnt) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes64
                 (word_add gp (word 8))) s = ids) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes
                 (ids,2 * val cnt)) s = idv) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes16 p0)
                 s = d0) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes16 p1)
                 s = d1) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes16 p2)
                 s = d2) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes16 p3)
                 s = d3) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes16 cc)
                 s = cid) /\
               (~(eccp = word 0) ==> read (memory :> bytes8 eccp) s = ecnt /\
                 read (memory :> bytes64 (word_add eccp (word 8))) s = ecurves
                 /\ (forall i. i < val ecnt ==> read (memory :> bytes64
                 (word_add ecurves (word (8 * i)))) s = ecv i /\ read (memory
                 :> bytes16 (ecv i)) s = eids i)) /\
               read (memory :> bytes64 (word (pc +
                 got_s2n_ecc_curve_secp256r1))) s = word (pc +
                 data_s2n_ecc_curve_secp256r1) /\
               read (memory :> bytes64 (word_add pol (word 40))) s = eccp /\
               (forall i. i <= ntab ==> read (memory :> bytes64 (word (pc +
                 data_security_policy_selection + 24 * i))) s = ver i) /\
               (forall i. i < ntab ==> read (memory :> bytes64 (word (pc +
                 data_security_policy_selection + 24 * i + 8))) s = ptab i /\
                 read (memory :> bytes8 (word (pc +
                 data_security_policy_selection + 24 * i + 16))) s = ftab i) /\
               (forall j. j < val ncs ==> read (memory :> bytes64 (word_add
                 suites (word (8 * j)))) s = cs j /\ read (memory :> bytes8
                 (word_add (cs j) (word 100))) s = mrv j) /\
               read (memory :> bytes64 (word_add conn (word 8))) s = config /\
               read (memory :> bytes64 (word_add conn (word 16))) s = override
                 /\
               read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
               read (memory :> bytes8 (word_add conn (word 162))) s = sv0 /\
               read (memory :> bytes64 (word_add config (word 120))) s = word
                 0)
          (\s.
               if bit 2 fle then read PC s = returnaddress /\ read SP s =
                 word_add stackpointer (word 96) /\ read X30 s = returnaddress
                 /\ read X19 s = x19_init /\ read X20 s = x20_init /\ read X29
                 s = x29_init /\ read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_ASYNC_BLOCKED else if eccp = word 0 then read PC s =
                 returnaddress /\ read SP s = word_add stackpointer (word 96)
                 /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
                 X20 s = x20_init /\ read X29 s = x29_init /\ read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_NULL else if
                 s2n_elp_error_gcc13_O2 true iana resp minv recvf mfn wo wl eb
                 cw' eerr mb mw' merr ccx (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
                 n = NONE then if val av0 <= 33 then if val cv1 < val minb then
                 read PC s = returnaddress /\ read SP s = word_add stackpointer
                 (word 96) /\ read X30 s = returnaddress /\ read X19 s =
                 x19_init /\ read X20 s = x20_init /\ read X29 s = x29_init /\
                 read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED else if
                 s2n_prch_quic_gcc13_O2 flg config fflags /\ val vmin <= 33
                 then read PC s = returnaddress /\ read SP s = word_add
                 stackpointer (word 96) /\ read X30 s = returnaddress /\ read
                 X19 s = x19_init /\ read X20 s = x20_init /\ read X29 s =
                 x29_init /\ read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED else (read PC s =
                 returnaddress /\ read SP s = word_add stackpointer (word 96)
                 /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
                 X20 s = x20_init /\ read X29 s = x29_init) /\
                 s2n_prch_pieces_gcc13_O2 conn (s2n_prch_splice_gcc13_O2 c1 0
                 900 [159,1,val vmin]) c2 s /\ (if val cv1 <
                 val sv1 /\ s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 22016) then read X0 s = word 4294967295
                 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_FALLBACK_DETECTED else if
                 s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 255) /\ bit 3 rf then read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_BAD_MESSAGE else if FST
                 res_v = 1 then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_NULL else if FST res_v = 2 then read X0 s = word
                 4294967295 else if FST res_v = 0 then exists j. j < val ncs /\
                 SND res_v = s2n_sca_eff_gcc13_O2 vmin cs csv j /\ read (memory
                 :> bytes64 sec) s = SND res_v /\ read (memory :> bytes32 conn)
                 s = flg1 /\ (if (33 < val
                 (s2n_connection_protocol_version_gcc13_O2 vmin mode cv1 sv1)
                 /\ bit 4 htype2) /\ (0 < val mn /\ val mn < 2 EXP 31) /\ ~(la
                 = tls_u16 (s2n_sca_iana_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin
                 csv svv j))) then read X0 s = word 4294967295 /\ read (memory
                 :> bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_BAD_MESSAGE else if ~(psk = word 0) then read X0 s =
                 word 0 else if ~(s2n_prch_sa_err_gcc13_O2 pc vmin mode a_ptype
                 config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 vmin (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i)
                 (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid
                 i)) a_ss = NONE) then read X0 s = word 4294967295 /\ read
                 (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
                 word (s2n_prch_code_gcc13_O2 (s2n_prch_sa_err_gcc13_O2 pc vmin
                 mode a_ptype config override cpolicy a_prefs a_count a_iana
                 (\i. s2n_sig_scheme_ok_gcc13_O2 vmin (bit 2 ((word_subword
                 flg1 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin csv
                 svv j) 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
                 vmin csv svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex
                 fwc (fem t) (fwm t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss)) else s2n_prch_sa_stored_gcc13_O2 pc vmin
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin csv
                 svv j) 40 4)) mode a_ptype a_count a_sch a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 vmin (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i)
                 (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid
                 i)) a_ss (read (memory :> bytes64 (word_add conn (word 1416)))
                 s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read (memory :>
                 bytes64 (word_add conn (word 1416))) s) (read (memory :>
                 bytes32 (word_add (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) (word 20))) s) fex fwc fem fwm dc tlsb s)
                 else read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_CIPHER_NOT_SUPPORTED) else if s2n_prch_sel_ok_gcc13_O2
                 sc skg kd sm then if val cv1 < val minb then read PC s =
                 returnaddress /\ read SP s = word_add stackpointer (word 96)
                 /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
                 X20 s = x20_init /\ read X29 s = x29_init /\ read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED
                 else if s2n_prch_quic_gcc13_O2 flg config fflags /\ val av0 <=
                 33 then read PC s = returnaddress /\ read SP s = word_add
                 stackpointer (word 96) /\ read X30 s = returnaddress /\ read
                 X19 s = x19_init /\ read X20 s = x20_init /\ read X29 s =
                 x29_init /\ read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED else (read PC s =
                 returnaddress /\ read SP s = word_add stackpointer (word 96)
                 /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
                 X20 s = x20_init /\ read X29 s = x29_init) /\
                 s2n_prch_pieces_gcc13_O2 conn (s2n_prch_splice_gcc13_O2 c1 0
                 900 [596,8,val (if kd = 1 \/ kd = 2 then word 0 else if kd = 3
                 then cc else if kd = 4 then x2 else sc); 660,16,val (if kd = 1
                 then ckg else if kd = 3 \/ kd = 4 then word 0 else skg) + 2
                 EXP 64 * val (if kd = 1 then ckm else if kd = 3 then word 0
                 else skm); 748,8,val (if kd = 1 then ckc else if kd = 3 then
                 word 0 else scv)]) (s2n_prch_splice_gcc13_O2 c2 0 3368
                 [1116,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word_or
                 htype2 (word 16) else htype2); 1148,4,val (if ~(kd = 0 \/ kd
                 = 1 \/ kd = 3) then word 2 else sm); 3208,4,val (if ~(kd = 0
                 \/ kd = 1 \/ kd = 3) then if eds = word 1 then word 4 else
                 eds else eds)]) s /\ (if val cv1 <
                 val sv1 /\ s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 22016) then read X0 s = word 4294967295
                 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_FALLBACK_DETECTED else if
                 s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 255) /\ bit 3 rf then read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_BAD_MESSAGE else if FST
                 res_a = 1 then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_NULL else if FST res_a = 2 then read X0 s = word
                 4294967295 else if FST res_a = 0 then exists j. j < val ncs /\
                 SND res_a = s2n_sca_eff_gcc13_O2 av0 cs csv j /\ read (memory
                 :> bytes64 sec) s = SND res_a /\ read (memory :> bytes32 conn)
                 s = flg1 /\ (if (33 < val
                 (s2n_connection_protocol_version_gcc13_O2 av0 mode cv1 sv1) /\
                 bit 4 (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word_or htype2
                 (word 16) else htype2)) /\ (0 < val mn /\ val mn < 2 EXP 31)
                 /\ ~(la = tls_u16 (s2n_sca_iana_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 av0 csv svv j))) then read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_BAD_MESSAGE else if ~(psk =
                 word 0) then read X0 s = word 0 else if
                 ~(s2n_prch_sa_err_gcc13_O2 pc av0 mode a_ptype config override
                 cpolicy a_prefs a_count a_iana (\i. s2n_sig_scheme_ok_gcc13_O2
                 av0 (bit 2 ((word_subword flg1 (0,8):byte)) \/ ~(config = word
                 0) /\ bit 1 fflags) mode (word (s2n_sca_field_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 av0 csv svv j) 40 4))
                 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j))
                 (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm
                 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv i)
                 (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid i)) a_ss =
                 NONE) then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 (s2n_prch_code_gcc13_O2 (s2n_prch_sa_err_gcc13_O2 pc av0 mode
                 a_ptype config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i)
                 (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid
                 i)) a_ss)) else s2n_prch_sa_stored_gcc13_O2 pc av0 (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) mode a_ptype a_count a_sch a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i)
                 (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid
                 i)) a_ss (read (memory :> bytes64 (word_add conn (word 1416)))
                 s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read (memory :>
                 bytes64 (word_add conn (word 1416))) s) (read (memory :>
                 bytes32 (word_add (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) (word 20))) s) fex fwc fem fwm dc tlsb s)
                 else read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_CIPHER_NOT_SUPPORTED) else read PC s = returnaddress
                 /\ read SP s = word_add stackpointer (word 96) /\ read X30 s =
                 returnaddress /\ read X19 s = x19_init /\ read X20 s =
                 x20_init /\ read X29 s = x29_init /\ read X0 s = word
                 4294967295 /\ (if sc = word 0 <=> skg = word 0 then read
                 (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
                 word S2N_ERR_INVALID_SUPPORTED_GROUP_STATE else if kd = 0 then
                 read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno)))
                 s = word S2N_ERR_NULL else read (memory :> bytes32 (word_add
                 tlsb (word tls_s2n_errno))) s = word S2N_ERR_SAFETY) else read
                 PC s = returnaddress /\ read SP s = word_add stackpointer
                 (word 96) /\ read X30 s = returnaddress /\ read X19 s =
                 x19_init /\ read X20 s = x20_init /\ read X29 s = x29_init /\
                 read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word tls_s2n_errno))) s = word
                 (s2n_elp_code_gcc13_O2 (s2n_elp_error_gcc13_O2 true iana resp
                 minv recvf mfn wo wl eb cw' eerr mb mw' merr ccx
                 (s2n_elp_bytes_gcc13_O2 ccx 2808 704) n)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
          MAYCHANGE
          [memory :> bytes (word_sub stackpointer (word 4880),4880);
           memory :> bytes (stackpointer,64);
           memory :> bytes (word_add stackpointer (word 64),32);
           memory :> bytes (conn,s2n_connection_size); memory :> bytes (sec,8);
           memory :> bytes (tlsb,libs2n_tls_size)])`;;

let S2N_CLIENT_HELLO_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CLIENT_HELLO_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ========================================================================= *)
(* The second statement. pc, returnaddress and stackpointer are as before    *)
(* (stackpointer is the stack pointer at the entry minus 96); x19_init,      *)
(* x20_init and x29_init are the callee-saved registers, which the function  *)
(* restores; tga, tlsb, ea, el and ev describe the thread-local variables of *)
(* s2n-tls as in the other statements; fle is the flags byte at the entry    *)
(* and actual0, mode0, cv0, sv0 and htype0 are the fields that               *)
(* s2n_handshake_type_check_tls13_flag reads. The antecedent says that the   *)
(* hello is parsed, that callback_invoked and callback_async_blocked are     *)
(* clear, that the handshake is not a HelloRetryRequest handshake, and that  *)
(* the memory the function writes is apart from the image, the thread-local  *)
(* variables and the connection.                                             *)
(* ========================================================================= *)

let S2N_CLIENT_HELLO_RECV_NULL_CONFIG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc returnaddress stackpointer conn fle actual0 mode0 cv0 sv0 htype0
   x19_init x20_init x29_init tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(conn = word 0) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~bit 1 (fle:byte) /\ ~bit 2 fle /\ bit 4 fle /\
     ~(33 < val(s2n_connection_protocol_version_gcc13_O2 actual0 mode0 cv0
                 (sv0:byte)) /\
       ~(word_and (word 16:int32) (htype0:int32) = word 0)) /\
     ALL (nonoverlapping (word_add stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (word_add stackpointer (word 64),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_hello_recv) /\
               read X30 s = returnaddress /\
               read SP s = word_add stackpointer (word 96) /\
               read X0 s = conn /\
               read X19 s = x19_init /\ read X20 s = x20_init /\
               read X29 s = x29_init /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__client_hello__sslv2))) s = fle /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = word 0 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               actual0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode0 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__client_protocol_version))) s =
               cv0 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               sv0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
               tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read SP s = word_add stackpointer (word 96) /\
               read X30 s = returnaddress /\
               read X19 s = x19_init /\ read X20 s = x20_init /\
               read X29 s = x29_init /\
               read X0 s = word 0xffffffff /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__client_hello__sslv2))) s =
               word_or fle (word 2) /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = word S2N_ERR_CONFIG_NULL_BEFORE_CH_CALLBACK)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_add stackpointer (word 32),32);
                      memory :> bytes(word_add stackpointer (word 64),32);
                      memory :> bytes(word_add conn
                        (word s2n_connection__client_hello__sslv2),1);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_CLIENT_HELLO_RECV_NULL_CONFIG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_HELLO_RECV_NULL_CONFIG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
