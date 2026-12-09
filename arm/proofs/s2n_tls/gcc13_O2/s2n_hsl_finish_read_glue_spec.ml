(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The chain of the five callees of s2n_finish_read for the lift of          *)
(* s2n_hsl_finish_read2_spec.ml (ASSUMED here: TO BE PROVED by running the   *)
(* code of the function with the theorems of its callees, in                 *)
(* s2n_hsl_finish_read_glue_proof.ml): the theorem of s2n_finish_read_spec.  *)
(* ml (the transcript update, the wipe of handshake.io, the secrets update,  *)
(* the key schedule update, which stays a contract, and the advance of the   *)
(* message number) for the calls that s2n_handshake_message_process makes    *)
(* after the handler of a message that the server has received, with a       *)
(* postcondition that also says what the transcript hashes hold.             *)
(*                                                                           *)
(* THE CASE. Seven facts are added to the antecedent: the connection is not  *)
(* NULL, its protocol version is above TLS 1.2, the data pointer of          *)
(* handshake.io is not NULL, the type of the secrets that the message        *)
(* derives is 0 (the ClientHello of a handshake without early data, or the   *)
(* client's Finished: s2n_tsu_stype), the mode is the server's (0), the      *)
(* state machine is that of TLS 1.3 (2), and no byte of a receive IO context *)
(* is written (the advance of the message number sets one only when          *)
(* managed_recv_io is set and the context is not NULL). With them the        *)
(* conjuncts of the committed statement that concern the secrets of the      *)
(* types 1 to 3 (early, handshake and master secrets: the key exchange, the  *)
(* pre-shared key, the allocator's contract and the regions of the           *)
(* callbacks), the TLS 1.2 state machine, the client's key schedule and the  *)
(* disjointness of the stuffer's bytes from the policy, the curves and the   *)
(* key exchange objects, which only the allocating secrets need, are gone    *)
(* (each had a guard that is false here), and the frame and the              *)
(* postcondition are those of the type 0 for a TLS 1.3 server: the           *)
(* stack, the transcript hashes, the wiped stuffer, AWS-LC's region, the     *)
(* thread-local block, the message number and errno, and, for the client's   *)
(* Finished, the digest and workspace of the hashes and the resumption       *)
(* master secret, with the regions of the key schedule ws. The unused        *)
(* variables are gone too; sb2 is sb (the extract secret of a type 0 is      *)
(* unchanged).                                                               *)
(*                                                                           *)
(* THE STRENGTHENING. The committed postcondition says of the handshake      *)
(* hashes for TLS 1.3 only that AWS-LC's region keeps the relations of the  *)
(* contexts that the transcript update did not change (s2n_handshake_hashes_ *)
(* frame): the secrets update and the key schedule may change the region,    *)
(* and nothing says what the seven states hold after them. Here the          *)
(* representation after the call, s2n_hfr_fin_hashes (the states have        *)
(* absorbed the message, as the transcript update leaves them,               *)
(* s2n_hfr_bss1; for the client's Finished the workspace is consistent with  *)
(* no bytes and holds the algorithm of the HMAC of the suite, as the secrets *)
(* update leaves it: s2n_tls13_secrets_update_ws_spec.ml), is part of the    *)
(* precondition P of the contract of the key schedule and, with the          *)
(* postcondition Q of the caller, of its postcondition (s2n_hfr_q): a key    *)
(* schedule that keeps the digest contexts (the server's does: its theorem   *)
(* says that the relations of the digest contexts are kept) meets the        *)
(* contract with them, and the final state has the representation through Q  *)
(* 0. What the lift needs about the hashes is that and the message in the    *)
(* hashes (s2n_hfr_bss1 with the bytes of the message).                      *)
(*                                                                           *)
(* THE PREDICATE PA of the region of AWS-LC at the entry of the key          *)
(* schedule is closed under the frames of the two steps before it: the       *)
(* digest frame of the transcript update (the contexts of the hash states    *)
(* are the only ones that change) and that of the secrets update (the        *)
(* workspace context), as the postconditions of those callees give them. It  *)
(* was a function of the observation ko (PA m1 iff PA m2 if ko m1 = ko m2);  *)
(* the lift needs it to say also that the digest relations of the other      *)
(* contexts (those of the record MACs of the crypto parameters) hold at the  *)
(* entry of the key schedule as they did before the call, which are kept by  *)
(* the frames but not a function of ko.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_finish_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_hash_alg_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["CLIENT_FINISHED"; "data_derive_methods"; "data_handshakes";
   "data_initialized"; "data_key_schedules"; "data_s2n_evp_hash";
   "data_s2n_evp_mds"; "data_s2n_fips_mode_enabled";
   "data_s2n_in_unit_test_value"; "data_s2n_mem_free_cb";
   "data_s2n_mem_malloc_cb";
   "data_s2n_tls13_label_client_application_traffic_secret";
   "data_s2n_tls13_label_client_application_traffic_secret_data";
   "data_s2n_tls13_label_client_early_traffic_secret";
   "data_s2n_tls13_label_client_early_traffic_secret_data";
   "data_s2n_tls13_label_client_handshake_traffic_secret";
   "data_s2n_tls13_label_client_handshake_traffic_secret_data";
   "data_s2n_tls13_label_exporter_master_secret";
   "data_s2n_tls13_label_exporter_master_secret_data";
   "data_s2n_tls13_label_finished"; "data_s2n_tls13_label_finished_data";
   "data_s2n_tls13_label_resumption_master_secret";
   "data_s2n_tls13_label_resumption_master_secret_data";
   "data_s2n_tls13_label_server_application_traffic_secret";
   "data_s2n_tls13_label_server_application_traffic_secret_data";
   "data_s2n_tls13_label_server_handshake_traffic_secret";
   "data_s2n_tls13_label_server_handshake_traffic_secret_data";
   "data_s_s2n_stack_traces_enabled"; "data_state_machine";
   "data_tls13_handshakes"; "data_tls13_state_machine";
   "got_EVP_DigestFinalXOF"; "got_EVP_DigestFinal_ex";
   "got_EVP_DigestInit_ex"; "got_EVP_DigestUpdate"; "got_EVP_MD_CTX_copy_ex";
   "got_EVP_MD_CTX_free"; "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_new";
   "got_free"; "got_malloc"; "got_memmove"; "got_memset";
   "got_s2n_tls13_label_client_application_traffic_secret";
   "got_s2n_tls13_label_client_early_traffic_secret";
   "got_s2n_tls13_label_client_handshake_traffic_secret";
   "got_s2n_tls13_label_exporter_master_secret";
   "got_s2n_tls13_label_finished";
   "got_s2n_tls13_label_resumption_master_secret";
   "got_s2n_tls13_label_server_application_traffic_secret";
   "got_s2n_tls13_label_server_handshake_traffic_secret"; "got_setsockopt";
   "got_tls_get_addr"; "libs2n_data"; "libs2n_data_size"; "libs2n_size";
   "libs2n_tls_size"; "s2n_cipher_suite__prf_alg"; "s2n_client_key_schedule";
   "s2n_config_size"; "s2n_connection__actual_protocol_version";
   "s2n_connection__client_hello__random";
   "s2n_connection__client_protocol_version"; "s2n_connection__config";
   "s2n_connection__early_data_state";
   "s2n_connection__handshake__client_finished";
   "s2n_connection__handshake__finished_len";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__hashes"; "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__alloced";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__required_hash_algs";
   "s2n_connection__handshake__server_finished";
   "s2n_connection__handshake__state_machine"; "s2n_connection__mode";
   "s2n_connection__recv_io_context"; "s2n_connection__secret_cb";
   "s2n_connection__secret_cb_context";
   "s2n_connection__secrets__extract_secret_type"; "s2n_connection__secure";
   "s2n_connection__send"; "s2n_connection__send_io_context";
   "s2n_connection__server_protocol_version"; "s2n_connection_size";
   "s2n_derive_client_application_traffic_secret";
   "s2n_derive_client_early_traffic_secret";
   "s2n_derive_client_handshake_traffic_secret";
   "s2n_derive_server_application_traffic_secret";
   "s2n_derive_server_handshake_traffic_secret"; "s2n_evp_hash_copy";
   "s2n_evp_hash_digest"; "s2n_evp_hash_free"; "s2n_evp_hash_init";
   "s2n_evp_hash_update"; "s2n_finish_read"; "s2n_mem_free_no_mlock_impl";
   "s2n_mem_malloc_no_mlock_impl"; "s2n_server_key_schedule";
   "s2n_tls13_secret_client_app"; "s2n_tls13_secret_client_early";
   "s2n_tls13_secret_client_hs"; "s2n_tls13_secret_exporter";
   "s2n_tls13_secret_extract"; "s2n_tls13_secret_resumption";
   "s2n_tls13_secret_server_app"; "s2n_tls13_secret_server_hs";
   "s2n_wak_cekey"; "s2n_wak_ckkey"; "s2n_wak_cpriv"; "s2n_wak_cpub";
   "s2n_wak_css"; "s2n_wak_sekey"; "s2n_wak_skkey"; "s2n_wak_spriv";
   "s2n_wak_spub"; "s2n_wak_sss"];;

(* ------------------------------------------------------------------------- *)
(* The bytes that the states of the handshake hashes hold after the          *)
(* transcript update has absorbed the bytes d of the message, in the states  *)
(* of the algorithms that the array rq of required algorithms selects        *)
(* (s2n_conn_hash_updated_gcc13_O2), and the representation of the hashes    *)
(* in the region (ka,kl) after the calls: for the client's Finished (cf) the *)
(* workspace holds no bytes and the algorithm of the HMAC of alg and is not  *)
(* ready (the state in which the resumption secret derivation leaves it);    *)
(* otherwise the workspace is as before (wa, wr).                            *)
(* ------------------------------------------------------------------------- *)

let s2n_hfr_bss1 = new_definition
 `s2n_hfr_bss1 (rq:num->byte) (bss:num->byte list) (d:byte list) =
    \a. if s2n_conn_hash_updated_gcc13_O2 rq a then APPEND (bss a) d
        else bss a`;;

let s2n_hfr_fin_hashes = new_definition
 `s2n_hfr_fin_hashes (pc:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (hs:int64) (ctx:num->int64)
    (cf:bool) (alg:num) (rq:num->byte) (bss:num->byte list) (d:byte list)
    (wa:num) (wr:bool) (ka:int64) (kl:num) (s:armstate) <=>
    s2n_handshake_hashes_gcc13_O2 pc mds mdr (read (memory :> bytes(ka,kl)) s)
      hs ctx
      (if cf then (\a. if a = 0 then [] else s2n_hfr_bss1 rq bss d a)
       else s2n_hfr_bss1 rq bss d)
      (if cf then EL alg s2n_hmac_hash_algs_gcc13_O2 else wa)
      (if cf then F else wr) s`;;

(* the postcondition of the key schedule with the hashes: Q r holds, and if  *)
(* the result is 0 so does the representation R                              *)

let s2n_hfr_q = new_definition
 `s2n_hfr_q (Q:int32->armstate->bool) (R:armstate->bool) =
    \r s. Q r s /\ (r = word 0 ==> R s)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_GLUE_STMT =
 `!(conn:int64) (actual:byte) (cmode:int32) (cv:byte) (sv:byte) (stype:int32)
  (sec:int64) (cs:int64) (alg:int32) (est:int32) (hs:int64) (sb:(byte)list)
  (ms:((byte)list)list) (ms1:((byte)list)list) (ctx:num->int64)
  (bss:num->(byte)list) (wa:num) (wr:bool) (sm:int32) (htype:int32) (mn:int32)
  (hs12:num) (sm12:num) (fl:byte) (fips:byte) (mds:num->int64)
  (H:num->(byte)list->(byte)list) (HL:num->num) (m:num) (pc:num)
  (returnaddress:int64) (stackpointer:int64) (tga:int64) (nwf:int64)
  (fcf:int64) (dif:int64) (mdf:int64) (duf:int64) (szf:int64) (fnf:int64)
  (xff:int64) (cpf:int64) (mmf:int64) (msf:int64) (sk:num) (n:num) (ka:int64)
  (kl:num) (mdr:num->int64->num->(byte)list->bool) (ko:num->K) (tlsb:int64)
  (ea:int64) (el:num) (ev:num) (qflags:byte) (scb:int64) (sctx:int64)
  (config:int64) (fflags:byte) (u:byte) (kcb:int64) (kctx:int64)
  (cr:(byte)list) (h:H) (cont:int64#num->num) (regions:(int64#num)list)
  (align:num) (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
  (alloc:H->num->int64#H) (free:H->int64->H) (fm:int64) (ff:int64) (fr:int64)
  (frl:num) (eds:int32) (iodata:int64) (wc:int32) (hwm:int32) (flb:byte)
  (d:(byte)list) (rq:num->byte) (nl:(int64#num)list) (ws:(int64#num)list)
  (Ik:armstate->bool) (PA:num->bool) (Q:int32->armstate->bool) (cfl:int32)
  (sendf:int64) (sioc:int64) (rctx:int64) (sof:int64) (eloc:int64).
    aligned 4096 (word pc:int64) /\
    pc + libs2n_size <= 2 EXP 64 /\
    aligned 16 stackpointer /\
    tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
    evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
    evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
    memset_contract msf ea el ev /\
    s2n_socket_write_cork_setsockopt_contract sof eloc ea el ev /\
    sk + 2080 <= 2 EXP 64 /\
    n <= sk + 2016 /\
    ALL (nonoverlapping (word_sub stackpointer (word (sk + 2080)),sk + 2080))
      [word 0,1; word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl; eloc,4] /\
    ALL (nonoverlapping (ka,kl)) [word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; ea,el] /\
    ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; ea,el; ka,kl] /\
    ALL (nonoverlapping (eloc,4)) [word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl] /\
    ALL (nonoverlapping (word (pc + libs2n_data):int64,libs2n_data_size))
      [word 0,1] /\
    ~(conn = word 0) /\
    33 < val (s2n_connection_protocol_version_gcc13_O2 actual cmode cv sv) /\
    ~(iodata = word 0) /\
    val stype = 0 /\
    cmode = word 0 /\
    ~(bit 8 cfl /\ ~(rctx = word 0)) /\
    sm = word 2 /\
    ALL (nonoverlapping (conn,s2n_connection_size)) [word_sub stackpointer
      (word (sk + 2080)),sk + 2080; word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl; word 0,1; eloc,4; hs,s2n_handshake_hashes_size] /\
    ~(word_add conn (word s2n_connection__handshake__io) = word 0) /\
    val htype < 256 /\
    val mn < 30 /\
    word_zx cfl = qflags /\
    (bit 0 cfl /\ bit 7 cfl /\ ~(sendf = word 0) /\ ~(sioc = word 0)
      ==> nonoverlapping (word_add sioc (word 8),4) (word_sub stackpointer
      (word (sk + 2080)),sk + 2080)) /\
    (ALL (nonoverlapping (iodata,val hwm)) [word_sub stackpointer (word (sk +
      2080)),sk + 2080; word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl; conn,s2n_connection_size; hs,s2n_handshake_hashes_size; eloc,4] /\
     ~(hs = word 0) /\
     val wc <= val hwm /\
     val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
     ALL (nonoverlapping (hs,s2n_handshake_hashes_size)) [word pc,libs2n_size;
       word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
       ka,kl; word_sub stackpointer (word (sk + 2080)),sk + 2080; eloc,4] /\
     ALL (\a. LENGTH (bss a) + val wc < 2 EXP 64) [1; 2; 3; 4; 5; 6; 7] /\
     (if s2n_conn_hash_updated_gcc13_O2 rq (val alg) then APPEND (bss (val
       alg)) d else bss (val alg)) = tls_transcript (H (val alg)) ms1) /\
    ~(config = word 0) /\
    evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
    evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
    evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
    evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
    evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
    evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
    evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
    memmove_contract mmf ea el ev /\
    allocator_model regions align heap_repr live alloc free /\
    s2n_call_secret_callbacks_xcontract_gcc13_O2 pc regions align heap_repr
      live alloc free fm ff sk tga msf mmf tlsb ea el ev fr frl /\
    (~(scb = word 0)
      ==> (! t b. s2n_secret_cb_contract_gcc13_O2 scb sk pc ea el ev fr frl t
      b)) /\
    (~(kcb = word 0)
      ==> (! l. s2n_key_log_cb_contract_gcc13_O2 kcb sk pc ea el ev fr frl l))
      /\
    (val alg = 4 \/ val alg = 5) /\
    HL (val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2 /\
    ~bit 0 fips /\
    val mn < 32 /\
    ~(sec = word 0) /\
    ~(cs = word 0) /\
    ~(hs = word 0) /\
    val est <= 3 /\
    sk + 2048 <= 2 EXP 64 /\
    val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
    bss (val alg) = tls_transcript (H (val alg)) ms /\
    0 = s2n_tsu_stype_gcc13_O2 (s2n_conn_message_type_gcc13_O2 sm hs12 (val
      htype) (val mn)) (val eds) /\
    ALL (nonoverlapping (word_sub stackpointer (word (sk + 2080)),sk + 2080))
      [word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
      tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1; conn,s2n_connection_size;
      sec,8; word_add cs (word s2n_cipher_suite__prf_alg),4;
      hs,s2n_handshake_hashes_size; fr,frl] /\
    ALL (nonoverlapping (word_sub stackpointer (word (sk + 2080)),sk + 2080))
      [word 0,1; tlsb,libs2n_tls_size; ea,el; ka,kl;
      word (pc + libs2n_data),libs2n_data_size; sec,8;
      word_add cs (word s2n_cipher_suite__prf_alg),4;
      hs,s2n_handshake_hashes_size; fr,frl] /\
    ALL (nonoverlapping (conn,s2n_connection_size)) [word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl; word 0,1; sec,8; word_add cs (word s2n_cipher_suite__prf_alg),4;
      hs,s2n_handshake_hashes_size; fr,frl] /\
    ALL (nonoverlapping (hs,s2n_handshake_hashes_size)) [word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl; word 0,1; sec,8; word_add cs (word s2n_cipher_suite__prf_alg),4;
      fr,frl] /\
    ALL (nonoverlapping (sec,8)) [tlsb,libs2n_tls_size; ka,kl; fr,frl] /\
    ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
      [tlsb,libs2n_tls_size; ka,kl; fr,frl] /\
    ALL (nonoverlapping (fr,frl)) [word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; ea,el; tlsb,libs2n_tls_size;
      ka,kl] /\
    ALLPAIRS nonoverlapping [word 0,1; word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; ea,el; tlsb,libs2n_tls_size;
      word_sub stackpointer (word (sk + 2080)),sk + 2080;
      word_sub stackpointer (word (sk + 2080)),sk + 2080; fr,frl; ka,kl;
      conn,s2n_connection_size; sec,8;
      word_add cs (word s2n_cipher_suite__prf_alg),4;
      hs,s2n_handshake_hashes_size] regions /\
    ALL (nonoverlapping (config,s2n_config_size)) [word_sub stackpointer (word
      (sk + 2080)),sk + 2080;
      word_sub stackpointer (word (sk + 2080)),sk + 2080;
      tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
      hs,s2n_handshake_hashes_size; fr,frl] /\
    ALL (nonoverlapping (config,s2n_config_size)) regions /\
    PA m /\
    s2n_key_schedule_contract_gcc13_O2 (word (pc + s2n_server_key_schedule)) n
      pc conn nl ws (\s. (Ik s /\ PA (read (memory :> bytes (ka,kl)) s))
      /\ s2n_hfr_fin_hashes pc mds mdr hs ctx (s2n_conn_message_type_gcc13_O2
      sm hs12 (val htype) (val mn) = CLIENT_FINISHED) (val alg) rq bss d wa wr
      ka kl s)
    (s2n_hfr_q Q (s2n_hfr_fin_hashes pc mds mdr hs ctx
      (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
      CLIENT_FINISHED) (val alg) rq bss d wa wr ka kl)) /\
    s2n_key_schedule_update_kept_gcc13_O2 (word_sub stackpointer (word 32)) Ik
      /\
    (! r. s2n_key_schedule_update_kept_gcc13_O2 (word_sub stackpointer (word
      32)) (Q r)) /\
    (! s s'.
         Ik s /\
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
          (if s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
            CLIENT_FINISHED
           then MAYCHANGE (MAP (\r. memory :> bytes r) [word_sub stackpointer
             (word (sk + 2080)),sk + 2080; hs,392;
             word_add conn (word (s2n_connection__handshake__io + 24)),13;
             iodata,val hwm; ka,kl; tlsb,libs2n_tls_size;
             word_add hs (word 392),48; word_add hs (word 440),24;
             word_add conn (word s2n_tls13_secret_resumption),48])
           else MAYCHANGE (MAP (\r. memory :> bytes r) [word_sub stackpointer
             (word (sk + 2080)),sk + 2080; hs,392;
             word_add conn (word (s2n_connection__handshake__io + 24)),13;
             iodata,val hwm; ka,kl; tlsb,libs2n_tls_size])))
         s
         s'
         ==> Ik s') /\
    (! m1 m2. s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1
                (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m2
              ==> PA m1 ==> PA m2) /\
    (! m1 m2. s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1 [ctx 0; word 0] m2
              ==> PA m1 ==> PA m2) /\
    (! r s s'. Q r s /\ (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) [word_sub stackpointer (word (sk
      + 2080)),sk + 2080;
      word_add conn (word s2n_connection__handshake__message_number),4;
      eloc,4; tlsb,libs2n_tls_size])) s s' ==> Q r s') /\
    ALL (nonoverlapping (word_sub stackpointer (word (sk + 2080)),sk + 2080))
      nl /\
    ALL (nonoverlapping (word_sub stackpointer (word (sk + 2080)),sk + 2080))
      ws /\
    ALL (nonoverlapping (word pc,libs2n_size)) ws /\
    ALL (nonoverlapping (word (pc + libs2n_data):int64,libs2n_data_size)) ws /\
    ALL (nonoverlapping (ea,el)) ws /\
    ALL (\r. ALL (nonoverlapping r) regions) ws /\
    ALL (nonoverlapping (eloc,4)) regions /\
    ALLPAIRS nonoverlapping
    [word_add conn (word s2n_connection__handshake__state_machine),4;
      word_add conn (word s2n_connection__handshake__handshake_type),4;
      word_add conn (word s2n_connection__handshake__message_number),4;
     word_add conn (word s2n_connection__mode),4; conn,4;
       word_add conn (word s2n_connection__send),8;
       word_add conn (word s2n_connection__send_io_context),8;
     word_add conn (word s2n_connection__recv_io_context),8;
       word_add conn (word s2n_tls13_secret_extract),48;
       word_add conn (word s2n_connection__secrets__extract_secret_type),4;
     word_add conn (word s2n_tls13_secret_client_early),48;
       word_add conn (word s2n_tls13_secret_client_hs),48;
       word_add conn (word s2n_tls13_secret_server_hs),48;
     word_add conn (word s2n_tls13_secret_client_app),48;
       word_add conn (word s2n_tls13_secret_server_app),48;
       word_add conn (word s2n_tls13_secret_resumption),48;
     word_add conn (word s2n_tls13_secret_exporter),48;
       word_add conn (word s2n_connection__handshake__client_finished),48;
       word_add conn (word s2n_connection__handshake__server_finished),48;
     word_add conn (word s2n_connection__handshake__finished_len),1;
       word_add conn (word (s2n_connection__handshake__io + 24)),13;
     word_add conn (word s2n_wak_sekey),8;
       word_add conn (word s2n_wak_cekey),8;
       word_add conn (word s2n_wak_skkey),8;
     word_add conn (word s2n_wak_ckkey),8;
       word_add conn (word s2n_wak_spub),24;
       word_add conn (word s2n_wak_spriv),24;
     word_add conn (word s2n_wak_sss),24;
       word_add conn (word s2n_wak_cpub),24;
       word_add conn (word s2n_wak_cpriv),24;
     word_add conn (word s2n_wak_css),24]
    ws /\
    ALL (nonoverlapping (iodata,val hwm)) ws /\
    ALL (nonoverlapping (iodata,val hwm)) regions /\
    nonoverlapping (iodata,val hwm) (fr,frl) /\
    nonoverlapping (iodata,val hwm) (sec,8) /\
    nonoverlapping (iodata,val hwm) (word_add cs (word
      s2n_cipher_suite__prf_alg),4) /\
    nonoverlapping (iodata,val hwm) (config,s2n_config_size)
    ==> ensures arm
        (\s.
             aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
             read PC s = word (pc + s2n_finish_read) /\
             read X30 s = returnaddress /\
             read SP s = stackpointer /\
             read X0 s = conn /\
             read (memory :> bytes64 (word (pc + got_tls_get_addr))) s = tga /\
             read (memory :> bytes8 (word (pc +
               data_s_s2n_stack_traces_enabled))) s = word 0 /\
             read (memory :> bytes (ea,el)) s = ev /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__handshake__io))) s = iodata /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__handshake__io__write_cursor))) s = wc /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__handshake__io__high_water_mark))) s = hwm /\
             read (memory :> bytes8 (word_add conn (word
               s2n_connection__handshake__io__alloced))) s = flb /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__handshake__hashes))) s = hs /\
             read (memory :> bytelist (iodata,val wc)) s = d /\
             ALL (\a. read (memory :> bytes8 (word_add conn (word
               (s2n_connection__handshake__required_hash_algs + a)))) s = rq
               a) [1; 2; 3; 4; 5; 6] /\
             s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
             read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 16))) s =
               word (pc + s2n_evp_hash_update) /\
             read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_md))) s = mdf
               /\
             read (memory :> bytes64 (word (pc + got_EVP_DigestUpdate))) s =
               duf /\
             read (memory :> bytes64 (word (pc + got_memset))) s = msf /\
             read (memory :> bytes (ka,kl)) s = m /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__handshake__state_machine))) s = sm /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__handshake__handshake_type))) s = htype /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__handshake__message_number))) s = mn /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__mode))) s = cmode /\
             read (memory :> bytes32 conn) s = cfl /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__send))) s = sendf /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__send_io_context))) s = sioc /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__recv_io_context))) s = rctx /\
             read (memory :> bytes (word (pc + data_tls13_handshakes),32768))
               s = num_of_wordlist tls13_handshakes_gcc13_O2 /\
             read (memory :> bytes (word (pc + data_tls13_state_machine),504))
               s = num_of_wordlist (tls13_state_machine_gcc13_O2 pc) /\
             read (memory :> bytes (word (pc + data_handshakes),32768)) s =
               hs12 /\
             read (memory :> bytes (word (pc + data_state_machine),504)) s =
               sm12 /\
             read (memory :> bytes64 (word (pc + got_setsockopt))) s = sof /\
             read (memory :> bytes64 (word (pc + data_key_schedules))) s =
               word (pc + s2n_server_key_schedule) /\
             read (memory :> bytes64 (word (pc + data_key_schedules + 8))) s =
               word (pc + s2n_client_key_schedule) /\
             Ik s /\
             read (memory :> bytes8 (word_add conn (word
               s2n_connection__actual_protocol_version))) s = actual /\
             read (memory :> bytes8 (word_add conn (word
               s2n_connection__client_protocol_version))) s = cv /\
             read (memory :> bytes8 (word_add conn (word
               s2n_connection__server_protocol_version))) s = sv /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__early_data_state))) s = eds /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__secrets__extract_secret_type))) s = est /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__secure))) s = sec /\
             read (memory :> bytes64 (word_add sec (word 0))) s = cs /\
             read (memory :> bytes32 (word_add cs (word
               s2n_cipher_suite__prf_alg))) s = alg /\
             read (memory :> bytelist (word_add conn (word
               s2n_tls13_secret_extract),EL (val alg)
               s2n_hmac_digest_sizes_gcc13_O2)) s = sb /\
             read (memory :> bytes8 (word_add conn (word
               s2n_connection__handshake__finished_len))) s = fl /\
             read (memory :> bytes64 (word (pc + data_derive_methods + 16))) s
               = word (pc + s2n_derive_client_early_traffic_secret) /\
             read (memory :> bytes64 (word (pc + data_derive_methods + 24))) s
               = word (pc + s2n_derive_client_early_traffic_secret) /\
             read (memory :> bytes64 (word (pc + data_derive_methods + 32))) s
               = word (pc + s2n_derive_server_handshake_traffic_secret) /\
             read (memory :> bytes64 (word (pc + data_derive_methods + 40))) s
               = word (pc + s2n_derive_client_handshake_traffic_secret) /\
             read (memory :> bytes64 (word (pc + data_derive_methods + 48))) s
               = word (pc + s2n_derive_server_application_traffic_secret) /\
             read (memory :> bytes64 (word (pc + data_derive_methods + 56))) s
               = word (pc + s2n_derive_client_application_traffic_secret) /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_client_early_traffic_secret
               data_s2n_tls13_label_client_early_traffic_secret
               data_s2n_tls13_label_client_early_traffic_secret_data
               "c e traffic" s /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_client_handshake_traffic_secret
               data_s2n_tls13_label_client_handshake_traffic_secret
               data_s2n_tls13_label_client_handshake_traffic_secret_data
               "c hs traffic" s /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_server_handshake_traffic_secret
               data_s2n_tls13_label_server_handshake_traffic_secret
               data_s2n_tls13_label_server_handshake_traffic_secret_data
               "s hs traffic" s /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_client_application_traffic_secret
               data_s2n_tls13_label_client_application_traffic_secret
               data_s2n_tls13_label_client_application_traffic_secret_data
               "c ap traffic" s /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_server_application_traffic_secret
               data_s2n_tls13_label_server_application_traffic_secret
               data_s2n_tls13_label_server_application_traffic_secret_data
               "s ap traffic" s /\
             s2n_tls13_label_gcc13_O2 pc got_s2n_tls13_label_finished
               data_s2n_tls13_label_finished
               data_s2n_tls13_label_finished_data "finished" s /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_exporter_master_secret
               data_s2n_tls13_label_exporter_master_secret
               data_s2n_tls13_label_exporter_master_secret_data "exp master" s
               /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_resumption_master_secret
               data_s2n_tls13_label_resumption_master_secret
               data_s2n_tls13_label_resumption_master_secret_data "res master"
               s /\
             read (memory :> bytes8 (word (pc + data_s2n_fips_mode_enabled)))
               s = fips /\
             read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 8))) s =
               word (pc + s2n_evp_hash_init) /\
             read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 24))) s =
               word (pc + s2n_evp_hash_digest) /\
             read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 32))) s =
               word (pc + s2n_evp_hash_copy) /\
             read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 48))) s =
               word (pc + s2n_evp_hash_free) /\
             read (memory :> bytes (word (pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
             read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_new))) s = nwf
               /\
             read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_free))) s =
               fcf /\
             read (memory :> bytes64 (word (pc + got_EVP_DigestInit_ex))) s =
               dif /\
             read (memory :> bytes64 (word (pc + 1048032))) s = szf /\
             read (memory :> bytes64 (word (pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
             read (memory :> bytes64 (word (pc + got_EVP_DigestFinalXOF))) s =
               xff /\
             read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
             read (memory :> bytes64 (word (pc + got_memmove))) s = mmf /\
             read (memory :> bytes8 conn) s = qflags /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__secret_cb))) s = scb /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__secret_cb_context))) s = sctx /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__config))) s = config /\
             read (memory :> bytelist (word_add conn (word
               s2n_connection__client_hello__random),32)) s = cr /\
             (~(config = word 0) ==> read (memory :> bytes8 config) s = fflags
               /\ read (memory :> bytes64 (word_add config (word 392))) s =
               kcb /\ read (memory :> bytes64 (word_add config (word 400))) s
               = kctx) /\
             read (memory :> bytes8 (word (pc + data_s2n_in_unit_test_value)))
               s = u /\
             read (memory :> bytes64 (word (pc + got_malloc))) s = fm /\
             read (memory :> bytes64 (word (pc + got_free))) s = ff /\
             read (memory :> bytes64 (word (pc + data_s2n_mem_malloc_cb))) s =
               word (pc + s2n_mem_malloc_no_mlock_impl) /\
             read (memory :> bytes64 (word (pc + data_s2n_mem_free_cb))) s =
               word (pc + s2n_mem_free_no_mlock_impl) /\
             read (memory :> bytes8 (word (pc + data_initialized))) s = word 1
               /\
             heap_repr h s /\
             ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
        (\s.
             read PC s = returnaddress /\
             (read X0 s = word 0 \/ read X0 s = word 0xffffffff) /\
             (? m1.
                  s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                    (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m1 /\
                  ((? m'. read (memory :> bytes (ka,kl)) s = m'
                    /\ s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1 [ctx 0;
                    word 0] m') /\ (? h'. heap_repr h' s /\ live h' = live h)
                    /\ ALL (\blk. read (memory :> bytes blk) s = cont blk)
                    (live h) \/
                   ((? h'. heap_repr h' s /\ live h' = live h)
                     /\ ALL (\blk. read (memory :> bytes blk) s = cont blk)
                     (live h)) /\
                   (? r. s2n_hfr_q Q (s2n_hfr_fin_hashes pc mds mdr hs ctx
                     (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val
                     mn) = CLIENT_FINISHED) (val alg) rq bss d wa wr ka kl) r
                     s))) /\
             (read X0 s = word 0
              ==> read (memory :> bytes32 (word_add conn (word
                s2n_connection__handshake__io__read_cursor))) s = word 0 /\
                  read (memory :> bytes32 (word_add conn (word
                    s2n_connection__handshake__io__write_cursor))) s = word 0
                    /\
                  read (memory :> bytes32 (word_add conn (word
                    s2n_connection__handshake__io__high_water_mark))) s = word
                    0 /\
                  read (memory :> bytes8 (word_add conn (word
                    s2n_connection__handshake__io__alloced))) s = word_and flb
                    (word 0xfb) /\
                  read (memory :> bytelist (iodata,val hwm)) s = REPLICATE
                    (val hwm) (word 0x77) /\
                  ((if s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val
                    mn) = CLIENT_FINISHED then est = word 3
                    /\ read (memory :> bytelist (word_add conn (word
                    s2n_tls13_secret_resumption),EL (val alg)
                    s2n_hmac_digest_sizes_gcc13_O2)) s = s2n_tsu_ds_gcc13_O2 H
                    (val alg) sb "res master" ms1 else true) /\
                   s2n_hfr_q Q (s2n_hfr_fin_hashes pc mds mdr hs ctx
                     (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val
                     mn) = CLIENT_FINISHED) (val alg) rq bss d wa wr ka kl)
                     (word 0) s) /\
                  read (memory :> bytes32 (word_add conn (word
                    s2n_connection__handshake__message_number))) s = word
                    (s2n_advance_message_next_gcc13_O2 sm cmode (val htype)
                    (val mn))))
        (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [X18] ,,
         (if s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
           CLIENT_FINISHED
          then MAYCHANGE
               [memory :> bytes (word_sub stackpointer (word (sk + 2080)),sk +
                 2080);
                memory :> bytes (hs,392);
                  memory :> bytes (word_add conn (word
                  (s2n_connection__handshake__io + 24)),13);
                memory :> bytes (iodata,val hwm); memory :> bytes (ka,kl);
                memory :> bytes (tlsb,libs2n_tls_size);
                  memory :> bytes (word_add hs (word 392),48);
                memory :> bytes (word_add hs (word 440),24);
                  memory :> bytes (word_add conn (word
                  s2n_tls13_secret_resumption),48);
                memory :> bytes (word_add conn (word
                  s2n_connection__handshake__message_number),4);
                  memory :> bytes (eloc,4)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) ws)
          else MAYCHANGE
               [memory :> bytes (word_sub stackpointer (word (sk + 2080)),sk +
                 2080);
                memory :> bytes (hs,392);
                  memory :> bytes (word_add conn (word
                  (s2n_connection__handshake__io + 24)),13);
                memory :> bytes (iodata,val hwm); memory :> bytes (ka,kl);
                memory :> bytes (tlsb,libs2n_tls_size);
                  memory :> bytes (word_add conn (word
                  s2n_connection__handshake__message_number),4);
                memory :> bytes (eloc,4)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) ws)))`;;

let () = if frees S2N_HFR_GLUE_STMT <> []
         then failwith "S2N_HFR_GLUE_STMT: free variables";;

let S2N_HFR_GLUE = assume_spec S2N_HFR_GLUE_STMT;;
