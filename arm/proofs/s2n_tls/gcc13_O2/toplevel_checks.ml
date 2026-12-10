(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Regression checks of the statements of the top-level theorem on the image *)
(* side (toplevel_env.ml, toplevel_internal.ml, toplevel_stmt.ml): the       *)
(* statement-level checks of the second and third reviews that look at the   *)
(* shape of the environment, the handler contracts and the runs of calls,    *)
(* and the checks of the internal part (T140: the six decoders reach every   *)
(* use of the invariant, the hash relation of the memory part is the one     *)
(* with the events in flight, no definition has a hypothesis or a free       *)
(* variable). The memory definitions (toplevel_mem.ml) and the internal      *)
(* part (toplevel_internal.ml) are tested on the dumps of the image by the   *)
(* memory regression and the internal-part regression (TOPLEVEL_DESIGN.md,   *)
(* 1.6).                                                                     *)
(* ========================================================================= *)

needs "common/tls13_server_checks.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_stmt.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_handlers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_keep.ml";;

t128_check "2.1"
  "s2n_runs and s2n_neg_post carry the callbacks and their contexts"
  (string_of_bool(forall (fun n -> has_var_named (concl s2n_runs_RULES) n)
                    ["recvf"; "sendf"; "rctx"; "sctx"; "eloc"])) "true";;

t128_check "2.2"
  "the send handler contract fixes ss' = ss unless it is the ServerHello"
  (string_of_bool(has_sub (def_rhs s2n_hs_send_contract)
                          `(~sh ==> ss' = tls_g_ss g)`)) "true";;

t128_check "2.2b" "the receive handler contract keeps the secret (no ss')"
  (string_of_bool(not(has_var_named (def_rhs s2n_hs_recv_contract) "ss'")))
  "true";;

t128_check "2.4"
  "S2N_RUNS_CLOSED: the step statement implies the closure, no hypotheses"
  (string_of_bool(hyp S2N_RUNS_CLOSED = [] &&
                  frees(concl S2N_RUNS_CLOSED) = [])) "true";;

t128_check "3.3"
  "the callbacks' stack window cbw is a parameter of the environment"
  (string_of_bool(has_var_named (def_rhs s2n_srv_env_lib) "cbw")) "true";;

(* ---- 2.4 / R.2: the status variable is a parameter of a call ----------- *)
let r_rules = CONJUNCTS s2n_runs_RULES;;

t137_check "2.4a"
  "the status variable *blocked is not a parameter of the states of s2n_runs"
  (string_of_bool(not(has_var_named (concl (el 0 r_rules)) "blocked")))
    "true";;

t137_check "2.4b"
  "the status variable is a parameter of the environment of one call"
  (string_of_bool(has_var_named (def_rhs s2n_srv_env_stack) "blocked" &&
                  not(has_var_named (def_rhs s2n_srv_env_lib) "blocked")))
  "true";;

(* ---- the internal part (toplevel_internal.ml) -------------------------- *)

let t140_check id desc got expect =
  Printf.printf "T140 %-6s %s %s (got %s, expected %s)\n%!" id
    (if got = expect then "PASS" else "FAIL") desc got expect;;

(* the applications of a constant in a term: its argument lists *)
let t140_apps name tm =
  map (fun t -> snd(strip_comb t))
      (find_terms (fun t -> let (c,args) = strip_comb t in
                            is_const c && fst(dest_const c) = name &&
                            type_of t = bool_ty) tm);;

let t140_dec = ["mds"; "mdr"; "blkv"; "aeadv"; "cipv"; "kv"];;

(* the six decoders are the arguments 8 to 13 of the invariant (after pc,    *)
(* imp, hs12, sm12, pkv, ka and kl), as variables of those names             *)
let t140_has_dec name tm =
  let apps = t140_apps name tm in
  apps <> [] &&
  forall (fun args ->
    length args >= 13 &&
    map (fun a -> if is_var a then name_of a else "?")
        (fst(chop_list 6 (snd(chop_list 7 args)))) = t140_dec) apps;;

t140_check "5.1"
  "every use of the invariant, the post and the runs has the six decoders"
  (string_of_bool
    (let tm = list_mk_conj
        [S2N_NEGOTIATE_STEP_STMT; S2N_RUNS_LEMMA_STMT; S2N_INV_CONFORMS_STMT;
         S2N_RUNS_CLOSED_STMT; concl s2n_runs_RULES;
         concl s2n_hs_send_contract; concl s2n_hs_recv_contract] in
     forall (fun n -> t140_has_dec n tm)
       ["s2n_srv_inv"; "s2n_neg_post"; "s2n_runs"; "s2n_srv_init";
        "s2n_srv_inv_pend"])) "true";;

t140_check "5.2"
  "the decoders of the invariant are those of the environment s2n_srv_env_hyp"
  (string_of_bool
    (let tm = S2N_NEGOTIATE_STEP_STMT in
     forall (fun d ->
       exists (fun args -> exists (fun a -> is_var a && name_of a = d) args)
              (t140_apps "s2n_srv_env_hyp" tm)) t140_dec)) "true";;

t140_check "5.3"
  "the pending-message invariant is the core of the internal part"
  (string_of_bool(
     can (find_term (fun t -> is_const t &&
                              fst(dest_const t) = "s2n_srv_int_core"))
         (concl s2n_srv_inv_pend) &&
     not(can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "s2n_rel_rec"))
         (concl s2n_srv_inv_pend)))) "true";;

t140_check "5.4"
  "the postcondition and the invariant have s2n_srv_int2, not the first form"
  (string_of_bool(
     forall (fun th -> can (find_term (fun t -> is_const t &&
                              fst(dest_const t) = "s2n_srv_int2")) (concl th))
       [s2n_srv_inv; s2n_neg_post] &&
     not(can get_const_type "s2n_srv_int"))) "true";;

t140_check "5.5"
  "the memory part states the hash relation with the events in flight"
  (string_of_bool(
     can (find_term (fun t -> is_const t &&
                              fst(dest_const t) = "s2n_rel_hash_fl"))
         (concl s2n_int_hashes))) "true";;

t140_check "5.6"
  "the internal definitions have no hypothesis and no free variable"
  (string_of_bool(forall (fun th -> hyp th = [] && frees(concl th) = [])
     [s2n_srv_io_ccs; s2n_int_stuffer; s2n_int_bufs; s2n_conn_suite;
      s2n_int_sid; s2n_int_ch; s2n_int_misc; s2n_int_hashes; s2n_int_secrets;
      s2n_int_choice; s2n_int_aead; s2n_int_kex; s2n_srv_int_core;
      s2n_srv_int2; s2n_absorbed; s2n_rel_hash_fl; s2n_int_hio;
      s2n_int_heap])) "true";;

t140_check "5.7"
  "the hash relation of the memory part with no event in flight: s2n_rel_hash"
  (string_of_bool(hyp S2N_REL_HASH_FL_NIL = [] &&
                  hyp S2N_ABSORBED_HRR = [] &&
                  frees(concl S2N_ABSORBED_HRR) = [])) "true";;

t140_check "5.8"
  "the state of early data counts a received message in flight (s2n_int_misc)"
  (string_of_bool(has_sub (def_rhs s2n_int_misc)
     `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`)) "true";;


(* ---- the states inside a call (toplevel_handlers.ml, T146) -------------- *)

let t146_check id desc got expect =
  Printf.printf "T146 %-6s %s %s (got %s, expected %s)\n%!" id
    (if got = expect then "PASS" else "FAIL") desc got expect;;

t146_check "1.1"
  "the contracts inside a call have the six decoders at every use"
  (string_of_bool
    (let tm = list_mk_conj
        [concl s2n_hs_send_contract_in; concl s2n_hs_recv_contract_in;
         concl s2n_hs_ccs_send_contract_in; concl s2n_hs_ccs_recv_contract_in]
     in forall (fun n -> t140_has_dec n tm)
          ["s2n_srv_inv_send_in"; "s2n_srv_inv_pend_in"])) "true";;

t146_check "1.2"
  "the send contract inside a call fixes ss' = ss unless it is the ServerHello"
  (string_of_bool(has_sub (def_rhs s2n_hs_send_contract_in)
                          `(~sh ==> ss' = tls_g_ss g)`)) "true";;

t146_check "1.3"
  "the invariants inside a call have the core of the internal part and the \
   memory part of a state inside a call, not s2n_srv_int2 or s2n_srv_mem"
  (string_of_bool(
     forall (fun th ->
       can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = "s2n_srv_int_core")) (concl th) &&
       can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = "s2n_srv_mem_in")) (concl th) &&
       not(can (find_term (fun t -> is_const t &&
                        (fst(dest_const t) = "s2n_srv_int2" ||
                         fst(dest_const t) = "s2n_srv_mem"))) (concl th)))
       [s2n_srv_inv_send_in; s2n_srv_inv_pend_in])) "true";;

t146_check "1.4"
  "the fields inside a call say negotiate_in_use 1 (that between calls says 0)"
  (string_of_bool(
     has_sub (def_rhs s2n_srv_fields_in)
       `read (memory :> bytes8
               (word_add conn (word s2n_connection__negotiate_in_use))) s =
        word 1` &&
     has_sub (def_rhs s2n_srv_fields)
       `read (memory :> bytes8
               (word_add conn (word s2n_connection__negotiate_in_use))) s =
        word 0`)) "true";;

t146_check "1.5"
  "the definitions inside a call have no hypothesis and no free variable"
  (string_of_bool(forall (fun th -> hyp th = [] && frees(concl th) = [])
     [s2n_srv_fields_in; s2n_srv_record_consumed; s2n_srv_pending_in_h;
      s2n_srv_mem_in; s2n_srv_io_hmsg; s2n_srv_inv_send_in;
      s2n_srv_inv_pend_in; s2n_hs_send_contract_in; s2n_hs_recv_contract_in;
      s2n_hs_ccs_send_contract_in; s2n_hs_ccs_recv_contract_in])) "true";;

(* ---- the heap part and the new conjuncts (toplevel_foot.ml, T159) ------- *)

let t159_check id desc got expect =
  Printf.printf "T159 %-6s %s %s (got %s, expected %s)\n%!" id
    (if got = expect then "PASS" else "FAIL") desc got expect;;

(* the number of occurrences of a term inside a term (find_terms keeps one   *)
(* copy of equal subterms)                                                   *)
let rec t159_count sub tm =
  (if aconv tm sub then 1 else 0) +
  (match tm with
     Comb(f,x) -> t159_count sub f + t159_count sub x
   | Abs(_,b) -> t159_count sub b
   | _ -> 0);;

(* an equation f m1 = f m2 of the decoder named f, inside a term *)
let t159_has_tie tm f =
  can (find_term (fun t -> is_eq t &&
         (let l = lhand t and r = rand t in
          is_comb l && is_comb r &&
          (try name_of(rator l) = f && name_of(rator r) = f &&
               name_of(rand l) = "m1" && name_of(rand r) = "m2"
           with Failure _ -> false)))) tm;;

t159_check "1.1"
  "the fields say that the type of the TLS 1.3 machine is a full handshake \
   of the compatibility mode with its message number in the row"
  (string_of_bool(forall (fun th ->
     has_sub (def_rhs th)
       `sm = 2 ==> (t = 35 \/ t = 51) /\
                   ~(tls13_handshake_gcc13_O2 t = []) /\
                   ODD(t DIV FULL_HANDSHAKE) /\
                   ODD(t DIV MIDDLEBOX_COMPAT) /\
                   mn < LENGTH(tls13_handshake_gcc13_O2 t)`)
     [s2n_srv_fields; s2n_srv_fields_in])) "true";;

t159_check "1.2"
  "s2n_cfg_ok pins the callbacks of the APP rows of the contract audit"
  (string_of_bool(forall (fun a -> has_sub (def_rhs s2n_cfg_ok) a)
     [`read (memory :> bytes64
              (word_add config (word s2n_config__early_data_cb))) s = word 0`;
      `read (memory :> bytes64
              (word_add config (word s2n_config__cache_delete))) s = word 0`;
      `read (memory :> bytes64
              (word_add conn (word s2n_connection__secret_cb))) s = word 0`;
      `read (memory :> bytes64
              (word_add conn
                (word s2n_connection__async_offload_op__op_data_free))) s =
       word 0`])) "true";;

t159_check "1.3"
  "the core of the internal part, between calls and inside, has the heap \
   conjuncts: handshake.io (the messages of the trace) and the heap (the \
   messages processed)"
  (string_of_bool(forall (fun th ->
     has_sub (def_rhs th)
       `s2n_int_hio (conn:int64) (live:H->(int64#num)list) (h:H)
          (tls_ev_msgs (tls_g_tr g)) (s:armstate)` &&
     has_sub (def_rhs th)
       `s2n_int_heap (pc:num) (cfg:tls_cfg) (conn:int64)
          (live:H->(int64#num)list) (h:H)
          (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (s:armstate)`)
     [s2n_srv_int_core; s2n_drv_int_core])) "true";;

t159_check "1.4"
  "the heap conjunct: the owned blocks are live and disjoint, the pointees \
   that the invariant reads are in the image or in a live block apart from \
   them"
  (string_of_bool(
     has_sub (def_rhs s2n_int_heap)
       `ALL (\b. SND b = 0 \/ MEM b ((live:H->(int64#num)list) (h:H)))
            (s2n_owned (conn:int64) (s:armstate))` &&
     has_sub (def_rhs s2n_int_heap)
       `s2n_int_shape (conn:int64) (s:armstate)` &&
     has_sub (def_rhs s2n_int_heap)
       `PAIRWISE nonoverlapping (s2n_owned (conn:int64) (s:armstate))` &&
     has_sub (def_rhs s2n_int_heap)
       `EX (contained (r:int64#num))
           [word 0,4096; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size]` &&
     has_sub (def_rhs s2n_int_heap)
       `EX (contained (r:int64#num)) ((live:H->(int64#num)list) (h:H)) /\
        ALL (nonoverlapping r) (s2n_owned (conn:int64) (s:armstate))`))
  "true";;

t159_check "1.5"
  "the footprint and the owned blocks are definitions without hypotheses \
   (and, but for the recursions, without free variables)"
  (string_of_bool(
     forall (fun th -> hyp th = [] && frees(concl th) = [])
       [s2n_fp_be16; s2n_fp_cert; s2n_fp_default_certs;
        s2n_fp_cfg_rel; s2n_fp_map_entry; s2n_fp_cfg_ok;
        s2n_fp_suite; s2n_fp_config; s2n_fp_kex; s2n_fp_choice;
        s2n_fp_foreign; s2n_fp_blk;
        s2n_owned; s2n_int_shape;
        s2n_int_hio; s2n_int_heap] &&
     forall (fun th -> hyp th = [])
       [s2n_fp_suites; s2n_fp_codes; s2n_fp_read_codes; s2n_fp_chain;
        s2n_fp_certs; s2n_fp_map_only])) "true";;

t159_check "1.6"
  "the stored choices have the PRF algorithm of the suite in its struct, the \
   hashes have the table of the digest algorithms, handshake.io has the \
   room of the first message, and the key exchange says when the client's \
   key object is NULL"
  (string_of_bool(
     has_sub (def_rhs s2n_int_choice)
       `read (memory :> bytes32
         (word_add
           (read (memory :> bytes64
                   (word_add
                     (read (memory :> bytes64
                             (word_add (conn:int64)
                                       (word s2n_connection__secure)))
                           (s:armstate))
                     (word s2n_crypto_parameters__cipher_suite))) s)
           (word s2n_cipher_suite__prf_alg))) s =
        word(tls_suite_prf (cs:int16))` &&
     has_sub (def_rhs s2n_int_hashes)
       `read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) (s:armstate) =
        s2n_evp_mds_gcc13_O2 (mds:num->int64)` &&
     has_sub (def_rhs s2n_int_hio)
       `LENGTH(HD (ms:(byte list)list)) <= hsize` &&
     has_sub (def_rhs s2n_int_hio) `17413 <= hsize` &&
     has_sub (def_rhs s2n_int_kex)
       `((peer:int64) = word 0 <=>
         ~tls_has_share (ch:tls_client_hello) (grp:int16))`)) "true";;

t159_check "1.7"
  "the ties of the key agreement group keep the key objects of the \
   certificates (pkv m1 = pkv m2)"
  (string_of_bool(
     can (find_term (fun t -> is_imp t &&
            t159_has_tie (lhand t) "kko" && t159_has_tie (rand t) "pkv" &&
            t159_has_tie (rand t) "xv" && t159_has_tie (rand t) "ro"))
         (def_rhs s2n_lib_ties))) "true";;

t159_check "1.8"
  "the environment has the static and the initialised data of the library"
  (string_of_bool(
     has_sub (def_rhs s2n_srv_env) `s2n_lib_static pc s` &&
     has_sub (def_rhs s2n_srv_env) `s2n_lib_init pc s` &&
     forall (fun th -> hyp th = [] && frees(concl th) = [])
       [s2n_lib_static; s2n_lib_init])) "true";;

t159_check "1.9"
  "the configuration facts that the EncryptedExtensions sender needs: the \
   application protocol has a 0 byte, there are no QUIC transport \
   parameters and no maximum fragment length is negotiated; the extensions \
   requested are those of the last ClientHello; the static fields of the \
   five types of the EncryptedExtensions and the count of their list"
  (string_of_bool(
     has_sub (def_rhs s2n_cfg_ok)
       `MEM (word 0:byte)
          (read (memory :> bytelist
            (word_add conn (word s2n_connection__application_protocol),
             s2n_connection__application_protocol_size)) s)` &&
     has_sub (def_rhs s2n_cfg_ok)
       `read (memory :> bytes32
          (word_add conn
            (word s2n_connection__our_quic_transport_parameters__size))) s =
        word 0` &&
     has_sub (def_rhs s2n_cfg_ok)
       `read (memory :> bytes8
          (word_add conn (word s2n_connection__negotiated_mfl_code))) s =
        word 0` &&
     has_sub (def_rhs s2n_int_ch)
       `ODD(read (memory :> bytes
              (word_add conn
                (word s2n_connection__extension_requests_received),3)) s DIV
            2 EXP s2n_extension_id_gcc13_O2 (word 16))
        ==> ~(tls_ch_ext ch (word 16) = NONE)` &&
     has_sub (def_rhs s2n_lib_static)
       `read (memory :> bytes8(word(pc + data_extension_lists +
          s2n_extension_type_list_size * 4 +
          s2n_extension_type_list__count))) s = word 5` &&
     has_sub (def_rhs s2n_lib_static)
       `read (memory :> bytes16(word(pc +
          data_s2n_quic_transport_parameters_extension +
          s2n_extension_type__iana_value))) s = word 57`)) "true";;

t159_check "2.1"
  "the cores of the internal part have what a ClientHello handler finds in \
   the connection (s2n_int_fresh) and the suite of the secure parameters \
   (s2n_int_suite)"
  (string_of_bool(forall (fun th ->
     has_sub (def_rhs th)
       `s2n_int_fresh (conn:int64)
          (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (s:armstate)` &&
     has_sub (def_rhs th)
       `s2n_int_suite (pc:num) (conn:int64) (s:armstate)` &&
     has_sub (def_rhs th)
       `s2n_int_scheme (pc:num) (conn:int64)
          (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (s:armstate)`)
     [s2n_srv_int_core; s2n_drv_int_core])) "true";;

t159_check "2.2"
  "handshake.io is a growable stuffer that owns its blob; the blob is live \
   with its allocated size, or freed once the handshake is complete"
  (string_of_bool(
     has_sub (def_rhs s2n_int_hio) `bit 0 (hflags:byte)` &&
     has_sub (def_rhs s2n_int_hio) `bit 1 (hflags:byte)` &&
     has_sub (def_rhs s2n_int_hio)
       `tls_nfin (ms:(byte list)list) = 2 /\ (hdata:int64) = word 0 /\
        (hsize:num) = 0 /\ (hall:num) = 0` &&
     has_sub (def_rhs s2n_int_hio)
       `MEM (hdata:int64,hall:num) ((live:H->(int64#num)list) (h:H))`))
  "true";;

t159_check "2.3"
  "the stored ClientHello has its allocated size, its growable flag and the \
   blobs of the parsed hello inside its body"
  (string_of_bool(
     has_sub (def_rhs s2n_int_ch)
       `s2n_blob_within (conn:int64)
          s2n_connection__client_hello__cipher_suites
          (data:int64,LENGTH(m:byte list) - 4) (s:armstate)` &&
     has_sub (def_rhs s2n_int_ch)
       `LENGTH(m:byte list) - 4 <= (alc:num)` &&
     has_sub (def_rhs s2n_blob_within)
       `(bs:num) = 0 \/ contained (bd:int64,bs) (b:int64#num)`)) "true";;

t159_check "2.4"
  "the environment: the relocated slots without the two allocator callbacks, \
   which s2n_lib_init pins to the implementations without mlock, and the \
   extension types of the ClientHello"
  (string_of_bool(
     has_sub (def_rhs s2n_srv_env) `s2n_srv_env_relocated (pc:num) imp` &&
     not(has_sub (def_rhs s2n_srv_env)
           `s2n_tls_libs2n_gcc13_O2_relocated (pc:num) imp`) &&
     has_sub (def_rhs s2n_srv_env) `s2n_lib_static_ch (pc:num) (s:armstate)` &&
     has_sub (def_rhs s2n_lib_init)
       `read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
        word(pc + s2n_mem_malloc_no_mlock_impl)` &&
     has_sub (def_rhs s2n_lib_init)
       `read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
        word(pc + s2n_mem_free_no_mlock_impl)`)) "true";;

t159_check "2.5"
  "the new definitions have no hypothesis and no free variable"
  (string_of_bool(forall (fun th -> hyp th = [] && frees(concl th) = [])
     [s2n_int_fresh; s2n_int_suite; s2n_int_scheme; s2n_blob_within;
      s2n_sni_ptr;
      s2n_lib_static_ch; s2n_srv_env_relocated])) "true";;

t159_check "3.1"
  "the policy chain: the static policy, its static tables and the scope \
   conditions are conjuncts of s2n_cfg_ok; the definitions of the chain \
   have no hypothesis and no free variable"
  (string_of_bool(
     has_sub (def_rhs s2n_cfg_ok)
       `s2n_pol_static (pc:num) conn (s:armstate)` &&
     has_sub (def_rhs s2n_cfg_ok)
       `s2n_pol_closed (pc:num) conn (s:armstate)` &&
     has_sub (def_rhs s2n_cfg_ok)
       `s2n_pol_no_rsa (pc:num) conn (s:armstate)` &&
     has_sub (def_rhs s2n_cfg_ok) `s2n_pol_no_spg conn (s:armstate)` &&
     forall (fun th -> hyp th = [] && frees(concl th) = [])
       [s2n_fp_blk; s2n_fp_blko; s2n_policy_of; s2n_pol_cp; s2n_pol_sp;
        s2n_pol_ep; s2n_pol_gp; s2n_pol_suite_list; s2n_pol_scheme_list;
        s2n_pol_curve_list; s2n_pol_suite_regions; s2n_pol_scheme_regions;
        s2n_pol_regions; s2n_pol_data_regions; s2n_pol_static;
        s2n_pol_closed; s2n_pol_no_rsa; s2n_pol_no_spg;
        tls_hrr_nocookie; s2n_lib_static_tab;
        s2n_static_suites_gcc13_O2; s2n_static_kexs_gcc13_O2;
        s2n_static_schemes_gcc13_O2; s2n_static_curves_gcc13_O2;
        s2n_static_ras_gcc13_O2] &&
     hyp s2n_pol_arr = [] && hyp s2n_chain_room = []))
  "true";;

t159_check "3.2"
  "the static tables: 37 suites, 4 key exchange structs, 21 schemes, 4 \
   curves and 19 record algorithms, in the environment (the fields) and in \
   s2n_lib_init (the record algorithm slots)"
  (string_of_bool(
     let n th = length(dest_list(rhs(concl th))) in
     n s2n_static_suites_gcc13_O2 = 37 && n s2n_static_kexs_gcc13_O2 = 4 &&
     n s2n_static_schemes_gcc13_O2 = 21 && n s2n_static_curves_gcc13_O2 = 4 &&
     n s2n_static_ras_gcc13_O2 = 19 &&
     has_sub (def_rhs s2n_srv_env)
       `s2n_lib_static_tab (pc:num) (s:armstate)` &&
     has_sub (def_rhs s2n_lib_init)
       `EX (\r. read (memory :> bytes64(word(pc + FST (t:num#num#num#num#num) +
                        s2n_cipher_suite__record_alg))) (s:armstate) =
                word(pc + FST (r:num#num)))
           s2n_static_ras_gcc13_O2`)) "true";;

t159_check "3.3"
  "the fields: the type is 0 before the TLS 1.3 machine, and the \
   HelloRetryRequest of the trace has no cookie (both forms)"
  (string_of_bool(forall (fun th ->
     has_sub (def_rhs th) `~(sm = 2) ==> t = 0` &&
     has_sub (def_rhs th) `tls_hrr_nocookie (tls_ev_msgs (tr:tls_ev list))`)
     [s2n_srv_fields; s2n_srv_fields_in])) "true";;

t159_check "3.4"
  "what a ClientHello handler finds: the bitmap of the extensions received, \
   the curves at the first hello, the client curve after the \
   HelloRetryRequest, the curves of the first hello in the policy, the \
   matches of the server name by type of certificate"
  (string_of_bool(
     has_sub (def_rhs s2n_int_fresh)
       `read (memory :> bytes
         (word_add conn
           (word s2n_connection__extension_requests_received),3)) (s:armstate)
        = 0` &&
     has_sub (def_rhs s2n_int_fresh)
       `tls_has_hrr ms /\ LENGTH (chs:(byte list)list) = 1
        ==> ~bit 4 (fl:byte) /\
            read (memory :> bytes
              (word_add conn
                (word s2n_connection__extension_requests_received),3))
              (s:armstate) = 0 /\
            read (memory :> bytes64
              (word_add conn
                (word s2n_connection__kex_params__client_ecc_evp_params)))
              s = word 0 /\
            read (memory :> bytes64
              (word_add conn
                (word (s2n_connection__kex_params__client_ecc_evp_params +
                       s2n_ecc_evp_params__evp_pkey)))) s = word 0` &&
     has_sub (def_rhs s2n_int_fresh)
       `s2n_connection__kex_params__client_ecc_evp_params +
        s2n_ecc_evp_params__evp_pkey` &&
     has_sub (def_rhs s2n_int_fresh)
       `(j:num) < LENGTH (s2n_pol_curve_list conn (s:armstate))` &&
     has_sub (def_rhs s2n_int_fresh)
       `(p:int64) = EL (j:num) (s2n_pol_curve_list conn (s:armstate))` &&
     has_sub (def_rhs s2n_int_fresh) `(k:num) MOD 4` &&
     has_sub (def_rhs s2n_int_fresh)
       `MEM (word 0:byte)
          (read (memory :> bytelist
            (word_add conn (word s2n_connection__server_name),
             s2n_connection__server_name_size)) (s:armstate))`)) "true";;

t159_check "3.5"
  "the foreign list has the policy chain, the heap part says that the \
   configuration, the chain-and-key structs and the private keys are whole \
   blocks, s2n_int_suite has the stored curves and s2n_int_scheme the \
   stored scheme"
  (string_of_bool(
     has_sub (def_rhs s2n_fp_foreign)
       `s2n_pol_regions (conn:int64) (s:armstate)` &&
     has_sub (def_rhs s2n_int_heap)
       `MEM (config:int64,s2n_config_size)
            ((live:H->(int64#num)list) (h:H))` &&
     has_sub (def_rhs s2n_int_heap)
       `MEM (SND (p:num#int64),s2n_cert_chain_and_key_size)
            ((live:H->(int64#num)list) (h:H))` &&
     has_sub (def_rhs s2n_int_scheme)
       `~(hash = 0) /\ ~(sigalg = 226)` &&
     has_sub (def_rhs s2n_int_suite)
       `p = word 0 \/ MEM (p:int64) (s2n_pol_curve_list conn (s:armstate))`))
  "true";;

t159_check "3.6"
  "the configuration facts of the Certificate and CertificateVerify handlers: \
   no certificate of type 3, verify_after_sign off, no asynchronous \
   operation, no KEM group, no OCSP response and SCT list, an EVP private \
   key; the certificates of the configuration fit in handshake.io"
  (string_of_bool(
     has_sub (def_rhs s2n_cfg_ok)
       `read (memory :> bytes64
          (word_add config
            (word(s2n_config__default_certs_by_type + 24)))) (s:armstate) =
        word 0` &&
     has_sub (def_rhs s2n_cfg_ok)
       `read (memory :> bytes32
          (word_add conn (word s2n_connection__handshake__async_state)))
          (s:armstate) = word 0` &&
     has_sub (def_rhs s2n_cfg_ok)
       `read (memory :> bytes32
          (word_add (SND (p:num#int64))
            (word s2n_cert_chain_and_key__ocsp_status__size))) (s:armstate) =
        word 0` &&
     has_sub (def_rhs s2n_cfg_ok)
       `read (memory :> bytes64
          (word_add (pkey:int64) (word s2n_pkey__sign))) (s:armstate) =
        word(pc + s2n_pkey_evp_sign)` &&
     has_sub (def_rhs s2n_cfg_rel)
       `s2n_chain_room (tls_cert_chain (cert:tls_cert)) + 20 <= 17413`))
  "true";;

t159_check "3.7"
  "the blobs of the five stuffers: owned blobs are live with their allocated \
   size, buffer_in and out are growable, the alloced-empty in, and the end \
   of every blob does not wrap (handshake.io too)"
  (string_of_bool(
     has_sub (def_rhs s2n_int_heap)
       `s2n_int_blobs (conn:int64) (live:H->(int64#num)list) (h:H)
          (s:armstate)` &&
     has_sub (def_rhs s2n_int_blobs)
       `size <= alc /\ (data = word 0 ==> alc = 0) /\
        (~(data = word 0) ==> MEM (data,alc) ((live:H->(int64#num)list) h))` &&
     has_sub (def_rhs s2n_int_hio) `val (hdata:int64) + hsize < 2 EXP 64` &&
     hyp s2n_int_blobs = [] && frees(concl s2n_int_blobs) = []))
  "true";;

t159_check "3.8"
  "the output buffer and the first send: the cores have s2n_int_out (flags \
   byte 3, the empty out of the first send with the null suite of the \
   initial parameters and the room of the largest record), and s2n_cfg_ok \
   has the conditions of the send path"
  (string_of_bool(forall (fun th ->
     has_sub (def_rhs th)
       `s2n_int_out (pc:num) (conn:int64) (live:H->(int64#num)list) (h:H)
          (g:tls_ghost) (s:armstate)`)
     [s2n_srv_int_core; s2n_drv_int_core] &&
     has_sub (def_rhs s2n_int_out) `MIN (mfl:num) 16384 + 22 <= osize` &&
     has_sub (def_rhs s2n_int_out) `tls_g_S (g:tls_ghost) = []` &&
     has_sub (def_rhs s2n_cfg_ok)
       `read (memory :> bytes32
          (word_add config (word s2n_config__send_buffer_size_override)))
          (s:armstate) = word 0` &&
     has_sub (def_rhs s2n_cfg_ok)
       `read (memory :> bytes8
          (word_add conn (word s2n_connection__reader_warning_out)))
          (s:armstate) = word 0` &&
     hyp s2n_int_out = [] && frees(concl s2n_int_out) = []))
  "true";;

t159_check "3.9"
  "the pending first ClientHello: the client curve is NULL when the key \
   object of the client is (the curve and the key are set together by the \
   key share handler), and the key of the hybrid curve of the server is NULL"
  (string_of_bool(
     has_sub (def_rhs s2n_int_kex)
       `(peer:int64) = word 0
        ==> read (memory :> bytes64
              (word_add conn
                (word (s2n_connection__kex_params__client_ecc_evp_params +
                       s2n_ecc_evp_params__negotiated_curve))))
              (s:armstate) = word 0` &&
     has_sub (def_rhs s2n_int_kex)
       `read (memory :> bytes64
          (word_add conn
            (word(
        s2n_connection__kex_params__server_kem_group_params__ecc_params +
                  s2n_ecc_evp_params__evp_pkey)))) (s:armstate) = word 0`))
  "true";;

t159_check "3.10"
  "the flags of the stored hello (client_hello_received before the first \
   hello and after the HelloRetryRequest; bits 2 and 5 after a hello), the \
   protocol versions 34, the raw message empty before the first hello, the \
   parsed table of extensions inside the stored hello, the bits of \
   supported_versions and key_share, the curves at the last hello"
  (string_of_bool(
     has_sub (def_rhs s2n_int_fresh)
       `((chs:(byte list)list) = [] \/ tls_has_hrr ms /\ LENGTH chs = 1)
        ==> ~bit 0 (read (memory :> bytes8
              (word_add conn
                (word s2n_connection__handshake__client_hello_received)))
              (s:armstate)) /\
            ~bit s2n_connection__handshake__renegotiation_bit
              (read (memory :> bytes8
                (word_add conn
                  (word s2n_connection__handshake__renegotiation))) s) /\
            read (memory :> bytes64
              (word_add conn (word s2n_kem_srv_pkey))) s = word 0` &&
     has_sub (def_rhs s2n_int_fresh)
       `~((chs:(byte list)list) = []) ==> ~bit 2 (fl:byte) /\ ~bit 5 fl` &&
     has_sub (def_rhs s2n_int_fresh)
       `~((chs:(byte list)list) = [])
        ==> read (memory :> bytes8
              (word_add conn (word s2n_connection__actual_protocol_version)))
              (s:armstate) = word 34` &&
     has_sub (def_rhs s2n_int_fresh)
       `read (memory :> bytes8
          (word_add conn (word s2n_connection__server_protocol_version)))
          (s:armstate) = word 34` &&
     has_sub (def_rhs s2n_int_fresh)
       `MEM (read (memory :> bytes16 (p:int64)) (s:armstate)) gs` &&
     has_sub (def_rhs s2n_int_fresh) `tls_msg_ch (LAST (chs:(byte list)list))`
     && not(has_sub (def_rhs s2n_int_fresh)
              `tls_msg_ch (HD (chs:(byte list)list))`) &&
     has_sub (def_rhs s2n_int_ch)
       `(chs:(byte list)list) = []
        ==> read (memory :> bytes64
              (word_add conn
                (word s2n_connection__client_hello__raw_message__data)))
              (s:armstate) = word 0 /\
            read (memory :> bytes32
              (word_add conn
                (word s2n_connection__client_hello__raw_message__size))) s =
            word 0 /\
            read (memory :> bytes32
              (word_add conn
                (word s2n_connection__client_hello__raw_message__allocated)))
              s = word 0` &&
     has_sub (def_rhs s2n_int_ch)
       `s2n_pch_in_gcc13_O2
          (word_add conn (word s2n_connection__client_hello)) (data:int64)
          (LENGTH(m:byte list) - 4) (read memory (s:armstate))` &&
     has_sub (def_rhs s2n_int_ch)
       `~(tls_has_hrr (ms:(byte list)list) /\ LENGTH (chs:(byte list)list) = 1)
        ==> ODD(read (memory :> bytes
                  (word_add conn
                    (word s2n_connection__extension_requests_received),3))
                  (s:armstate) DIV
                2 EXP s2n_extension_id_gcc13_O2 (word 43)) /\
            ODD(read (memory :> bytes
                  (word_add conn
                    (word s2n_connection__extension_requests_received),3))
                  s DIV
                2 EXP s2n_extension_id_gcc13_O2 (word 51))`))
  "true";;

t159_check "3.11"
  "the domain-name map of the configuration: not NULL and a hash table of \
   the representation of the lookup (s2n_map_regs_gcc13_O2 with the hash of \
   the primitives, the contents of the pieces, values of 32 bytes) in both \
   cores; the regions behind the configuration are apart from it (heap)"
  (string_of_bool(forall (fun th ->
     has_sub (def_rhs th)
       `s2n_int_map (P:tls_prims) (conn:int64) (s:armstate)`)
     [s2n_srv_int_core; s2n_drv_int_core; s2n_hsl_int_core_nohio] &&
     has_sub (def_rhs s2n_int_map)
       `s2n_map_regs_gcc13_O2 (tls_p_H (P:tls_prims)) (map:int64) cap tbl keys
          kp mfound mdata mval mvr` &&
     has_sub (def_rhs s2n_int_map)
       `s2n_map_in_gcc13_O2 (map:int64) cap tbl keys kp mdata mval mvr
          (s:armstate)` &&
     has_sub (def_rhs s2n_int_map)
       `LENGTH ((mval:byte list->byte list) k) = 32`
     && has_sub (def_rhs s2n_int_heap)
       `\r. SND (r:int64#num) = 0 \/
            nonoverlapping r (config:int64,s2n_config_size)` &&
     hyp s2n_int_map = [] && frees(concl s2n_int_map) = []))
  "true";;

t159_check "3.12"
  "the scope: no strongly preferred groups in the policy, and the flags \
   corked_io, managed_send_io and managed_recv_io of the connection clear \
   (both are conjuncts of s2n_cfg_ok)"
  (string_of_bool(
     has_sub (def_rhs s2n_pol_no_spg)
       `s2n_pol_gp conn (s:armstate) = word 0 \/
        read (memory :> bytes8 (s2n_pol_gp conn s)) s = word 0` &&
     has_sub (def_rhs s2n_cfg_ok)
       `~bit s2n_connection__corked_io_bit
          (read (memory :> bytes8
            (word_add conn (word s2n_connection__corked_io))) (s:armstate))` &&
     has_sub (def_rhs s2n_cfg_ok)
       `~bit s2n_connection__managed_send_io_bit
          (read (memory :> bytes8
            (word_add conn (word s2n_connection__managed_send_io)))
            (s:armstate))` &&
     has_sub (def_rhs s2n_cfg_ok)
       `~bit s2n_connection__managed_recv_io_bit
          (read (memory :> bytes8
            (word_add conn (word s2n_connection__managed_recv_io)))
            (s:armstate))` &&
     hyp s2n_pol_no_spg = [] && frees(concl s2n_pol_no_spg) = []))
  "true";;

t159_check "3.13"
  "the cursors of in and buffer_in at a boundary: a conjunct of the memory \
   parts of the boundaries (s2n_srv_mem and s2n_drv_mem), not of the \
   internal part, and not of the memory part of a state inside a handler \
   or inside s2n_handshake_message_process"
  (string_of_bool(
     forall (fun th -> has_sub (def_rhs th)
                         `s2n_srv_in_rel (conn:int64) (s:armstate)`)
       [s2n_srv_mem; s2n_drv_mem] &&
     not(has_sub (def_rhs s2n_srv_mem_in) `s2n_srv_in_rel (conn:int64) s`) &&
     not(has_sub (def_rhs s2n_drv_mem_mid)
           `s2n_srv_in_rel (conn:int64) (s:armstate)`) &&
     has_sub (def_rhs s2n_srv_in_rel)
       `~((ind:int64) = word 0) /\ (hwc:num) = 5 ==> (brc:num) = 5 + iwc` &&
     has_sub (def_rhs s2n_srv_in_rel)
       `(hwc:num) < 5 ==> (irc:num) = iwc` &&
     hyp s2n_srv_in_rel = [] && frees(concl s2n_srv_in_rel) = []))
  "true";;

t159_check "3.14"
  "the data pointer of every node of a certificate chain is not NULL"
  (string_of_bool(
     has_sub (def_rhs s2n_chain_rel)
       `~(read (memory :> bytes64
            (word_add (p:int64) (word s2n_cert__raw__data))) (s:armstate) =
          word 0)` &&
     hyp s2n_chain_rel = []))
  "true";;

t159_check "3.15"
  "the library after s2n_init: the flag of the integration tests is 0 (the \
   environment variable S2N_INTEG_TEST is not defined), and the ALPN lists \
   of the configuration and of the connection are empty"
  (string_of_bool(
     has_sub (def_rhs s2n_lib_init)
       `read (memory :> bytes8(word(pc + data_s2n_in_integ_test_value)))
          (s:armstate) = word 0` &&
     has_sub (def_rhs s2n_cfg_ok)
       `read (memory :> bytes32
          (word_add config (word s2n_config__application_protocols__size)))
          (s:armstate) = word 0` &&
     has_sub (def_rhs s2n_cfg_ok)
       `read (memory :> bytes32
          (word_add conn
            (word s2n_connection__application_protocols_overridden__size)))
          (s:armstate) = word 0`))
  "true";;

t159_check "3.16"
  "the handshake type of the TLS 1.3 machine is 35 or 51 (NEGOTIATED + \
   FULL_HANDSHAKE + MIDDLEBOX_COMPAT, and with HELLO_RETRY_REQUEST), in both \
   forms of the fields"
  (string_of_bool(forall (fun th ->
     has_sub (def_rhs th) `(t:num) = 35 \/ t = 51`)
     [s2n_srv_fields; s2n_srv_fields_in])) "true";;

t159_check "3.17"
  "the environment: the key size function of the signing contracts is at \
   most 17405 (the last conjunct of s2n_lib_prims)"
  (string_of_bool(
     has_sub (def_rhs s2n_lib_prims) `!k. val((ksz:num->int32) k) <= 17405` &&
     hyp s2n_lib_prims = [] && frees(concl s2n_lib_prims) = []))
  "true";;

t159_check "3.18"
  "an event in flight is accounted by the position of the handshake: the \
   entries of the row up to the message number have the events of the trace \
   and of the flight (s2n_srv_fl_pos), a conjunct next to the state of \
   handshake.io in the boundary (s2n_srv_int2) and in the driver \
   (s2n_drv_inv), not in the invariants inside a handler; nothing to say \
   without an event in flight"
  (string_of_bool(
     has_sub (def_rhs s2n_srv_fl_pos)
       `s2n_rel_progress (sm:num) (t:num) ((mn:num) + 1)
          (APPEND (tr:tls_ev list) (fl:tls_ev list))` &&
     has_sub (def_rhs s2n_srv_fl_pos) `~((fl:tls_ev list) = [])` &&
     has_sub (def_rhs s2n_srv_int2)
       `s2n_srv_fl_pos (conn:int64) (tls_g_tr g) (tls_g_fl g) (s:armstate)` &&
     has_sub (def_rhs s2n_drv_inv)
       `s2n_srv_fl_pos (conn:int64) (tls_g_tr g) (tls_g_fl g) (s:armstate)` &&
     not(has_sub (def_rhs s2n_srv_inv_send_in)
           `s2n_srv_fl_pos (conn:int64) (tls_g_tr g) (tls_g_fl g)
              (s:armstate)`) &&
     hyp s2n_srv_fl_pos = [] && frees(concl s2n_srv_fl_pos) = [] &&
     hyp S2N_SRV_FL_POS_NIL = [] && frees(concl S2N_SRV_FL_POS_NIL) = []))
  "true";;

t159_check "3.19"
  "what the events of a completed handshake and the CertificateVerify sender \
   read: the stored cipher suite is a static suite struct (s2n_int_suite), \
   the negotiated curve is not NULL once a message is processed, and once a \
   message of type Certificate is among the messages the last one that \
   decodes exists and its chain is that of the stored choice (s2n_int_choice)"
  (string_of_bool(
     has_sub (def_rhs s2n_int_suite)
       `EX (\t. (su:int64) = word(pc + FST t)) s2n_static_suites_gcc13_O2` &&
     has_sub (def_rhs s2n_int_choice) `~((curve:int64) = word 0)` &&
     has_sub (def_rhs s2n_int_choice)
       `(?m. MEM m (ms:(byte list)list) /\ ~(m = []) /\
             HD m = tls_msg_certificate)
        ==> ~(tls_ms_cert ms = NONE) /\
            ALL (\cert. tls_opt_chain (tls_ms_cert ms) = tls_cert_chain cert)
                (s2n_certs_at (s2n_default_certs (config:int64) (s:armstate))
                              (tls_cfg_certs cfg) chk)`))
  "true";;

t159_check "3.20"
  "the message that a receive handler finds in handshake.io lies inside its \
   blob: the body ends at most at the size of the blob (s2n_srv_io_body: the \
   stuffer invariant read cursor <= write cursor <= size is not carried by \
   the invariants inside a handler)"
  (string_of_bool(
     has_sub (def_rhs s2n_srv_io_body)
       `(rc:num) + LENGTH (body:byte list) <=
        val(read (memory :> bytes32
          (word_add (conn:int64)
            (word s2n_connection__handshake__io__blob__size))) (s:armstate))`
     && hyp s2n_srv_io_body = [] && frees(concl s2n_srv_io_body) = []))
  "true";;

t159_check "3.21"
  "the stored hello: the struct of the parsed hello (the version, the random, \
   the blobs and the table of the 21 extensions) is the view of the hello \
   that the library decodes from the body of the last hello (s2n_int_ch, \
   with the copies s2n_pch_hview and s2n_pch_hext of the statement of the \
   ClientHello chain)"
  (string_of_bool(
     has_sub (def_rhs s2n_int_ch)
       `s2n_get_client_hello_gcc13_O2
          (SUB_LIST(4,LENGTH (m:byte list) - 4) m) =
        SOME(hello:tls_client_hello,hrest:byte list)` &&
     has_sub (def_rhs s2n_int_ch)
       `s2n_pch_view_gcc13_O2
          (word_add (conn:int64) (word s2n_connection__client_hello))
          (read memory (s:armstate)) = s2n_pch_hview (hello:tls_client_hello)`
     && hyp s2n_pch_hview = [] && hyp s2n_pch_hext = []))
  "true";;

t159_check "3.22"
  "the state of the server name: the flags of a match are 0 when the name \
   is empty, and a name that is not empty comes, once a hello is processed, \
   from the server_name extension of the last hello: its first byte is the \
   first byte of the host name that the callback decodes (s2n_int_fresh)"
  (string_of_bool(
     has_sub (def_rhs s2n_int_fresh)
       `read (memory :> bytes8
          (word_add (conn:int64) (word s2n_connection__server_name)))
          (s:armstate) = word 0
        ==> read (memory :> bytes8
              (word_add conn
                (word
                 s2n_connection__handshake_params__exact_sni_match_exists)))
              s = word 0 /\
            read (memory :> bytes8
              (word_add conn
                (word s2n_connection__handshake_params__wc_sni_match_exists)))
              s = word 0` &&
     has_sub (def_rhs s2n_int_fresh)
       `tls_opt_all
          (\ch. ?d h r. tls_ch_ext ch (word 0) = SOME d /\
                        s2n_get_server_name_gcc13_O2 d = SOME(h,r) /\
                        ~(h = []) /\ LENGTH h < 256 /\
                        read (memory :> bytes8
                          (word_add (conn:int64)
                            (word s2n_connection__server_name)))
                          (s:armstate) = HD h)
          (tls_ms_ch (ms:(byte list)list))` &&
     not(has_sub (def_rhs s2n_int_fresh)
       `tls_opt_all (\ch. ?d. tls_ch_ext ch (word 0) = SOME d /\
                                 ~(d = []))
          (tls_ms_ch (ms:(byte list)list))`) &&
     hyp s2n_int_fresh = [] && frees(concl s2n_int_fresh) = []))
  "true";;

t159_check "3.23"
  "every suite of the policy has the key exchange ECDHE or the one of TLS \
   1.3 (the pointer in the suite is one of the two static structs of the \
   image): the last conjunct of s2n_cfg_ok"
  (string_of_bool(
     has_sub (def_rhs s2n_cfg_ok)
       `s2n_pol_ecdhe_only (pc:num) (conn:int64) (s:armstate)` &&
     has_sub (def_rhs s2n_pol_ecdhe_only)
       `ALL (\cs. read (memory :> bytes64
                  (word_add cs (word s2n_cipher_suite__key_exchange_alg)))
                  (s:armstate) = word(pc + data_s2n_ecdhe) \/
              read (memory :> bytes64
                  (word_add cs (word s2n_cipher_suite__key_exchange_alg))) s =
              word(pc + data_s2n_tls13_kex))
        (s2n_pol_suite_list (conn:int64) s)` &&
     hyp s2n_pol_ecdhe_only = [] && frees(concl s2n_pol_ecdhe_only) = []))
  "true";;

t159_check "3.24"
  "the stack depth of the library functions is at most s2n_skmax = 24576 \
   (the stack part of the environment: H-SK), and the contract of the \
   ClientHello receive handler in the three bundles of the drivers has the \
   numeric antecedent of its lift"
  (string_of_bool(
     s2n_skmax = 24576 &&
     has_sub (def_rhs s2n_srv_env_stack)
       (subst [mk_small_numeral s2n_skmax, `skmax:num`]
              `(sk:num) <= skmax`) &&
     forall (fun th ->
       has_sub (def_rhs th) `1360 <= (n:num) /\ 65888 <= (sk:num) + n`)
       [s2n_drv_hyps_mp; s2n_drv_hyps_rio; s2n_drv_hyps_impl]))
  "true";;

(* the head constant and the names of the arguments (numerals as digits)    *)
let t159_arg_names args =
  map (fun a -> if is_var a then fst(dest_var a)
                else if is_numeral a then string_of_int(dest_small_numeral a)
                else string_of_term a) args;;
let t159_app_names tm =
  let h,args = strip_comb tm in
  (try fst(dest_const h) with Failure _ -> "?"),t159_arg_names args;;

t159_check "3.24b"
  "H-SK: the small class s2n_lib_small (the digest and AEAD groups, the \
   contracts of the key share callback s2n_lib_ks, RAND_public_bytes and \
   nanosleep) is a conjunct of the library part of the environment at the \
   window s2n_skw = 3072, the same for every sk, and the nine contracts of \
   AWS-LC of s2n_lib_ks are those of the key agreement group s2n_lib_kex at \
   that window"
  (string_of_bool(
     s2n_skw = 3072 &&
     (let w = string_of_int s2n_skw in
      let names tm = t159_app_names tm in
      let envc = conjuncts(def_rhs s2n_srv_env_lib)
      and small = conjuncts(def_rhs s2n_lib_small)
      and ks = conjuncts(def_rhs s2n_lib_ks)
      and kex = conjuncts(def_rhs s2n_lib_kex) in
      names(el (length envc - 2) envc) =
        ("s2n_lib_small",
         ["imp"; "ea"; "el"; "ev"; "ka"; "kl"; "mdr"; "mo"; "mds"; "H"; "HL";
          "aeadv"; "blkv"; "cipv"; "ao"; "aeads"; "SEAL"; "OPEN"; "kv";
          "kko"; "pt"; "rko"; "regions"; "heap_repr"; "live"; "alloc";
          "free"]) &&
      length small = 5 &&
      names(el 0 small) =
        ("s2n_lib_digest",
         ["imp"; "ea"; "el"; "ev"; w; "ka"; "kl"; "mdr"; "mo"; "mds"; "H";
          "HL"]) &&
      names(el 1 small) =
        ("s2n_lib_aead",
         ["imp"; "ea"; "el"; "ev"; w; "ka"; "kl"; "aeadv"; "blkv"; "cipv";
          "ao"; "aeads"; "SEAL"; "OPEN"]) &&
      names(el 2 small) =
        ("s2n_lib_ks",
         ["imp"; "ea"; "el"; "ev"; "ka"; "kl"; "kv"; "kko"; "pt"; "regions";
          "heap_repr"; "live"; "alloc"; "free"]) &&
      names(el 3 small) =
        ("rand_public_bytes_contract",
         ["imp \"RAND_public_bytes\""; "ea"; "el"; "ev"; w; "ka"; "kl";
          "rko"]) &&
      names(el 4 small) =
        ("nanosleep_contract",
         ["imp \"nanosleep\""; "ea"; "el"; "ev"; w]) &&
      length ks = 11 &&
      forall (fun a ->
        exists (aconv (subst [`sk:num`, mk_small_numeral s2n_skw] a)) kex)
        (fst(chop_list 9 ks)) &&
      names(el 9 ks) =
        ("malloc_contract_ib",
         ["imp \"malloc\""; "ea"; "el"; "ev"; w; "regions"; "heap_repr";
          "live"; "alloc"]) &&
      names(el 10 ks) =
        ("free_contract_ib",
         ["imp \"free\""; "ea"; "el"; "ev"; w; "regions"; "heap_repr";
          "live"; "free"])) &&
     not(has_var_named (def_rhs s2n_lib_small) "sk") &&
     not(has_var_named (def_rhs s2n_lib_ks) "sk") &&
     hyp s2n_lib_small = [] && hyp s2n_lib_ks = [] &&
     frees(concl s2n_lib_small) = [] && frees(concl s2n_lib_ks) = []))
  "true";;

t159_check "3.24c"
  "H-RNG-ERR: the contract of s2n_public_random in the EK form (the \
   generator's contract at the small window, the liveness hypothesis of the \
   rejection loop) is the last conjunct of the library part of the \
   environment, at the window s2n_skw"
  (string_of_bool(
     (let names tm = t159_app_names tm in
      let envc = conjuncts(def_rhs s2n_srv_env_lib) in
      names(last envc) =
        ("s2n_lib_rng",
         ["pc"; "imp"; "ea"; "el"; "ev"; "ka"; "kl"; "rko"; "tlsb"]) &&
      (let h,args = strip_comb(def_rhs s2n_lib_rng) in
       fst(dest_const h) = "s2n_public_random_contract_ek_gcc13_O2" &&
       aconv (hd args) `word(pc + s2n_public_random):int64` &&
       t159_arg_names (tl args) =
         ["pc"; "imp \"__tls_get_addr\""; "imp \"RAND_public_bytes\"";
          string_of_int s2n_skw; "ka"; "kl"; "rko"; "tlsb"; "ea"; "el";
          "ev"])) &&
     hyp s2n_lib_rng = [] && frees(concl s2n_lib_rng) = []))
  "true";;

t159_check "3.24d"
  "H-AEAD-KEYS: the ties of the AEAD group keep the key objects of the \
   certificates and the signing contexts and objects (pkv, scv, sko), as \
   those of the digest and the key agreement groups do"
  (string_of_bool(
     can (find_term (fun t -> is_imp t &&
            t159_has_tie (lhand t) "ao" && t159_has_tie (rand t) "pkv" &&
            t159_has_tie (rand t) "scv" && t159_has_tie (rand t) "sko" &&
            t159_has_tie (rand t) "mdr" && t159_has_tie (rand t) "kv" &&
            t159_has_tie (rand t) "ro"))
         (def_rhs s2n_lib_ties))) "true";;

t159_check "3.25"
  "a static suite that is available (bit 0 of its first byte) has a record \
   algorithm that is not NULL: s2n_init sets both together (the last \
   conjunct of s2n_lib_init)"
  (string_of_bool(
     has_sub (def_rhs s2n_lib_init)
       `bit s2n_cipher_suite__available_bit
          (read (memory :> bytes8(word(pc + FST (t:num#num#num#num#num) +
            s2n_cipher_suite__available))) (s:armstate))
        ==> ~(read (memory :> bytes64(word(pc + FST t +
                s2n_cipher_suite__record_alg))) s = word 0)`))
  "true";;

t159_check "3.26"
  "the policy of the connection supports TLS 1.3 (the predicate of \
   s2n_security_policy_supports_tls13 on the table of the 216 named \
   policies and on the cipher preferences): the last conjunct of s2n_cfg_ok"
  (string_of_bool(
     has_sub (def_rhs s2n_cfg_ok)
       `s2n_pol_tls13 (pc:num) (conn:int64) (s:armstate)` &&
     has_sub (def_rhs s2n_pol_tls13)
       `s2n_sps_supports_tls13_gcc13_O2
          (s2n_policy_of (conn:int64) (s:armstate)) 216` &&
     hyp s2n_pol_tls13 = [] && frees(concl s2n_pol_tls13) = []))
  "true";;

t159_check "3.27"
  "the position at a head state: once the TLS 1.3 machine is selected the \
   message number is at least 1 (s2n_srv_pos_ok), the last conjunct of the \
   memory parts s2n_srv_mem and s2n_drv_mem, and not a conjunct of the \
   memory parts inside a handler (s2n_srv_mem_in, s2n_drv_mem_mid)"
  (string_of_bool(
     has_sub (def_rhs s2n_srv_pos_ok) `(sm:num) = 2 ==> 1 <= (mn:num)` &&
     has_sub (def_rhs s2n_srv_mem)
       `s2n_srv_pos_ok (conn:int64) (s:armstate)` &&
     has_sub (def_rhs s2n_drv_mem)
       `s2n_srv_pos_ok (conn:int64) (s:armstate)` &&
     not(has_sub (def_rhs s2n_srv_mem_in)
           `s2n_srv_pos_ok (conn:int64) (s:armstate)`) &&
     not(has_sub (def_rhs s2n_drv_mem_mid)
           `s2n_srv_pos_ok (conn:int64) (s:armstate)`) &&
     hyp s2n_srv_pos_ok = [] && frees(concl s2n_srv_pos_ok) = []))
  "true";;

t159_check "3.28"
  "the success part of the send contract of a handler ends with the event of \
   the sender: the event of the message in flight (the message decoded) is \
   s2n_hsl_send_ev mt sh, so that the position of the event in the tables \
   (s2n_srv_fl_pos) is that of its entry"
  (string_of_bool(
     has_sub (def_rhs s2n_hs_send_contract_rep)
       `tls_ev_event (EvMsg F (tls_handshake (mt:byte,body:byte list))) =
        SOME (s2n_hsl_send_ev mt (sh:bool))`))
  "true";;

t159_check "3.29"
  "the list of the slots that s2n_cfg_ok pins to NULL has the six slots of \
   the parameters of the KEM groups and no longer the slot of the key \
   object of the curve of the server's KEM group (760: D1b-xv, a conclusion \
   of s2n_int_fresh at the entries of the two hellos, T159 3.71)"
  (string_of_bool(
     has_sub (def_rhs s2n_cfg_ok)
       `ALL (\off. read (memory :> bytes64
                    (word_add (conn:int64) (word off))) (s:armstate) = word 0)
            [s2n_connection__kex_params__server_kem_group_params;
             s2n_connection__kex_params__server_kem_group_params__kem_params;
             s2n_connection__kex_params__server_kem_group_params__ecc_params;
             s2n_connection__kex_params__client_kem_group_params;
             s2n_connection__kex_params__client_kem_group_params__kem_params;
             s2n_connection__kex_params__client_kem_group_params__ecc_params]`
     && not(can (find_term (fun t -> is_const t &&
                  fst(dest_const t) = "s2n_kem_srv_pkey"))
                (def_rhs s2n_cfg_ok)) &&
     layout "s2n_kem_srv_pkey" = 760))
  "true";;

t159_check "3.30"
  "the success part of the post of the contract of s2n_finish_read ends with \
   the position of a head state (s2n_srv_pos_ok), once"
  (string_of_bool(
     has_sub (def_rhs s2n_hs_finish_read_contract)
       `s2n_srv_pos_ok (conn:int64) (s:armstate)` &&
     t159_count `s2n_srv_pos_ok (conn:int64) (s:armstate)`
       (def_rhs s2n_hs_finish_read_contract) = 1))
  "true";;

t159_check "3.31"
  "the sites of the unclaimed continuation after a failed callee are the \
   seven instructions after the calls of the handlers of the messages, of \
   s2n_finish_read, of the send handlers and of three callees of the write \
   pass, and the one after the call of the change_cipher_spec receive \
   handler in s2n_handshake_read_io (the blr at 1100), and the instruction \
   564 of the read that only the trial decryption of early data executes"
  (string_of_bool(
     has_sub (def_rhs s2n_drv_ufail_sites)
       `s2n_handshake_read_io + 1104` &&
     has_sub (def_rhs s2n_drv_ufail_sites)
       `s2n_handshake_read_io + 564` &&
     length(dest_list(def_rhs s2n_drv_ufail_sites)) = 8))
  "true";;

t159_check "3.32"
  "before the first hello the 832 bytes of the stored hello that come before \
   its version field are 0: a conjunct of the case chs = [] of s2n_int_fresh"
  (string_of_bool(
     has_sub (def_rhs s2n_int_fresh)
       `read (memory :> bytes
          (word_add (conn:int64) (word s2n_connection__client_hello),832))
          (s:armstate) = 0` &&
     hyp s2n_int_fresh = [] && frees(concl s2n_int_fresh) = []))
  "true";;

t159_check "3.33"
  "the blocks that the connection owns are apart from the configuration \
   block: the last conjunct of s2n_int_heap"
  (string_of_bool(
     has_sub (def_rhs s2n_int_heap)
       `ALL (\r. SND r = 0 \/ nonoverlapping r (config:int64,s2n_config_size))
            (s2n_owned (conn:int64) (s:armstate))` &&
     hyp s2n_int_heap = [] && frees(concl s2n_int_heap) = []))
  "true";;

t159_check "3.34"
  "the list s2n_hsl_keepo has nineteen elements: the eight fields of out \
   (the read and write cursors stay the elements 4 and 5), the three words \
   of the handshake state at conn + 2028, 2032 and 2060 (the handshake \
   type, the message number and the state machine: D9), then the five words \
   that s2n_srv_in_rel reads (the write cursor of header_in at conn + 1660, \
   the data pointer of the stuffer in at 1712, its read and write cursors \
   at 1736 and 1740, the read cursor of buffer_in at 1696: D10), then the \
   status of the record at conn + 1792 (in_status: D6 of D1b-xi), then the \
   data pointer and the write cursor of buffer_in at conn + 1672 and 1700 \
   (D1b-xii); both \
   send contracts have the equation with the ghost kepto twice \
   (precondition and success part), the receive contracts do not mention \
   the list"
  (string_of_bool(
     let l = dest_list(def_rhs s2n_hsl_keepo) in
     let uses_keepo tm =
       can (find_term (fun t -> is_const t &&
                                fst(dest_const t) = "s2n_hsl_keepo")) tm in
     let eqn = `s2n_hsl_keepo (conn:int64) (s:armstate) = (kepto:num list)` in
     length l = 19 &&
     aconv (el 4 l)
       `val(read (memory :> bytes32 (word_add (conn:int64)
          (word s2n_connection__out__read_cursor))) (s:armstate))` &&
     aconv (el 5 l)
       `val(read (memory :> bytes32 (word_add (conn:int64)
          (word s2n_connection__out__write_cursor))) (s:armstate))` &&
     aconv (el 8 l)
       `val(read (memory :> bytes32 (word_add (conn:int64)
          (word s2n_connection__handshake__handshake_type))) (s:armstate))` &&
     aconv (el 9 l)
       `val(read (memory :> bytes32 (word_add (conn:int64)
          (word s2n_connection__handshake__message_number))) (s:armstate))` &&
     aconv (el 10 l)
       `val(read (memory :> bytes32 (word_add (conn:int64)
          (word s2n_connection__handshake__state_machine))) (s:armstate))` &&
     aconv (el 11 l)
       `val(read (memory :> bytes32 (word_add (conn:int64)
          (word s2n_connection__header_in__write_cursor))) (s:armstate))` &&
     aconv (el 12 l)
       `val(read (memory :> bytes64 (word_add (conn:int64)
          (word s2n_connection__in__blob__data))) (s:armstate))` &&
     aconv (el 13 l)
       `val(read (memory :> bytes32 (word_add (conn:int64)
          (word s2n_connection__in__read_cursor))) (s:armstate))` &&
     aconv (el 14 l)
       `val(read (memory :> bytes32 (word_add (conn:int64)
          (word s2n_connection__in__write_cursor))) (s:armstate))` &&
     aconv (el 15 l)
       `val(read (memory :> bytes32 (word_add (conn:int64)
          (word s2n_connection__buffer_in__read_cursor))) (s:armstate))` &&
     aconv (el 16 l)
       `val(read (memory :> bytes32 (word_add (conn:int64)
          (word s2n_connection__in_status))) (s:armstate))` &&
     aconv (el 17 l)
       `val(read (memory :> bytes64 (word_add (conn:int64)
          (word s2n_connection__buffer_in__blob__data))) (s:armstate))` &&
     aconv (el 18 l)
       `val(read (memory :> bytes32 (word_add (conn:int64)
          (word s2n_connection__buffer_in__write_cursor))) (s:armstate))` &&
     t159_count eqn (def_rhs s2n_hs_send_contract_rep) = 2 &&
     t159_count eqn (def_rhs s2n_hs_ccs_send_contract_rep) = 2 &&
     not(uses_keepo(def_rhs s2n_hs_recv_contract_rep)) &&
     not(uses_keepo(def_rhs s2n_hs_ccs_recv_contract_rep)) &&
     hyp s2n_hsl_keepo = [] && frees(concl s2n_hsl_keepo) = [] &&
     forall (fun th -> hyp th = [] && frees(concl th) = [])
       [S2N_HSL_KEEPO_WORDS; S2N_HSL_KEEPO_INPUT; S2N_HSL_KEEPO_IN_REL;
        S2N_HSL_KEEPO_POS_OK; S2N_HSL_KEEPO_IN_STATUS; S2N_HSL_KEEPO_BUFIN;
        S2N_HSL_PENDING_IN_LENGTH; S2N_HSL_KEEPO_PENDING_IN]))
  "true";;

(* the body of a definition under its lets *)
let rec t159_let_body tm =
  let rec spine t =
    match t with
      Comb(f,x) -> let (h,args) = spine f in (h, args @ [x])
    | _ -> (t,[]) in
  match spine tm with
    (Const("LET",_), l :: _ :: _) ->
      let rec strip x = if is_abs x then strip (snd(dest_abs x)) else x in
      t159_let_body (strip l)
  | (Const("LET_END",_), [b]) -> t159_let_body b
  | _ -> tm;;

t159_check "3.35"
  "the list of the elliptic curves of the policy has at most four entries \
   (the pointer to the list is NULL or its count byte is at most 4): \
   s2n_pol_ecc_le4 is the conjunct of s2n_cfg_ok before the last three"
  (string_of_bool(
     (let l = conjuncts(t159_let_body(def_rhs s2n_cfg_ok)) in
      aconv (el (length l - 4) l)
        `s2n_pol_ecc_le4 (conn:int64) (s:armstate)`) &&
     aconv (def_rhs s2n_pol_ecc_le4)
       `s2n_pol_ep (conn:int64) (s:armstate) = word 0 \/
        val(read (memory :> bytes8 (s2n_pol_ep conn s)) s) <= 4` &&
     hyp s2n_pol_ecc_le4 = [] && frees(concl s2n_pol_ecc_le4) = []))
  "true";;

t159_check "3.36"
  "the byte count of the signature schemes of the client (conn + 1412) is at \
   most 128 and the last byte of the server name (conn + 2383) is 0: the \
   two conjuncts of s2n_int_fresh before the last one (3.70), in every state"
  (string_of_bool(
     let l = conjuncts(t159_let_body(def_rhs s2n_int_fresh)) in
     let n = length l - 1 in
     aconv (el (n - 2) l)
       `val(read (memory :> bytes8 (word_add (conn:int64)
          (word s2n_connection__handshake_params__peer_sig_scheme_list__len)))
          (s:armstate)) <= 128` &&
     aconv (el (n - 1) l)
       `read (memory :> bytes8 (word_add (conn:int64)
          (word(s2n_connection__server_name + 255)))) (s:armstate) = word 0` &&
     hyp s2n_int_fresh = [] && frees(concl s2n_int_fresh) = []))
  "true";;

t159_check "3.37"
  "the status of the record is 0 at a head state: s2n_srv_in_status is the \
   last conjunct of s2n_srv_mem and of s2n_drv_mem, after s2n_srv_pos_ok, \
   and not a part of the forms inside a call (s2n_srv_mem_in, \
   s2n_drv_mem_mid), where the record is in the stuffer in"
  (string_of_bool(
     let uses_const c tm =
       can (find_term (fun t -> is_const t && fst(dest_const t) = c)) tm in
     let tok = `s2n_srv_in_status (conn:int64) (s:armstate)` in
     let pok = `s2n_srv_pos_ok (conn:int64) (s:armstate)` in
     let tail2 tm = let l = conjuncts tm in
                    aconv (el (length l - 2) l) pok && aconv (last l) tok in
     tail2 (def_rhs s2n_srv_mem) && tail2 (def_rhs s2n_drv_mem) &&
     not(uses_const "s2n_srv_in_status" (def_rhs s2n_srv_mem_in)) &&
     not(uses_const "s2n_srv_in_status" (def_rhs s2n_drv_mem_mid)) &&
     aconv (def_rhs s2n_srv_in_status)
       `read (memory :> bytes32
           (word_add (conn:int64) (word s2n_connection__in_status)))
           (s:armstate) = word 0` &&
     hyp s2n_srv_in_status = [] && frees(concl s2n_srv_in_status) = []))
  "true";;

t159_check "3.38"
  "when nothing is in flight the bytes sent are the wire: the last conjunct \
   of s2n_srv_inv and of s2n_drv_core is tls_g_fl g = [] ==> tls_g_S g = \
   tls_g_wire P g"
  (string_of_bool(
     let c = `tls_g_fl (g:tls_ghost) = []
              ==> tls_g_S g = tls_g_wire (P:tls_prims) g` in
     aconv (last(conjuncts(def_rhs s2n_srv_inv))) c &&
     aconv (last(conjuncts(def_rhs s2n_drv_core))) c))
  "true";;

t159_check "3.39"
  "the unclaimed continuation allows the result of the trial decryption of \
   early data: the second conjunct of s2n_drv_ufail is bit 31 of X0 or X0 = \
   S2N_ERR_EARLY_DATA_TRIAL_DECRYPT"
  (string_of_bool(
     has_sub (def_rhs s2n_drv_ufail)
       `bit 31 (read X0 (s:armstate)) \/
        read X0 s = word S2N_ERR_EARLY_DATA_TRIAL_DECRYPT` &&
     layout "S2N_ERR_EARLY_DATA_TRIAL_DECRYPT" = 335544399))
  "true";;

t159_check "3.40"
  "the counters of the bytes delivered and sent are the lengths of the bytes \
   read and sent modulo 2^64 (the counters are 64-bit words: nothing \
   bounds the length of a trace): s2n_int_misc, and the posts of the \
   wrapper and of the driver carry the clause of the bytes sent"
  (string_of_bool(
     has_sub (def_rhs s2n_int_misc)
       `val(read (memory :> bytes64 (word_add (conn:int64)
          (word s2n_connection__wire_bytes_in))) (s:armstate)) =
        LENGTH (tls_g_R g) MOD 2 EXP 64` &&
     has_sub (def_rhs s2n_int_misc)
       `val(read (memory :> bytes64 (word_add (conn:int64)
          (word s2n_connection__wire_bytes_out))) (s:armstate)) =
        LENGTH (tls_g_S g) MOD 2 EXP 64` &&
     has_sub (def_rhs s2n_neg_post)
       `tls_head_ok P cfg g' /\
        (tls_g_fl g' = [] ==> tls_g_S g' = tls_g_wire P g')` &&
     has_sub (def_rhs s2n_drv_post)
       `tls_head_ok P cfg g' /\
        (tls_g_fl g' = [] ==> tls_g_S g' = tls_g_wire P g')`))
  "true";;

t159_check "3.41"
  "the static objects of the record layer (D1b-xii, a228): the null cipher \
   has the type 0, the three AEAD ciphers of TLS 1.3 have the type 2, the \
   IV size 12, the byte 0 at 9 and the tag size 16, and the three record \
   algorithms of TLS 1.3 have the flag bit 2 and not the flag bit 0: the \
   conjuncts of s2n_lib_static before the last thirteen (3.72, 3.77)"
  (string_of_bool(
     let l0 = conjuncts(def_rhs s2n_lib_static) in
     let l = fst(chop_list (length l0 - 13) l0) in
     let n = length l in
     n >= 39 &&
     aconv (el (n - 39) l)
       `read (memory :> bytes32(word(pc + data_s2n_null_cipher))) (s:armstate)
        = word 0` &&
     aconv (el (n - 38) l)
       `read (memory :> bytes32(word(pc + data_s2n_tls13_aes128_gcm)))
          (s:armstate) = word 2` &&
     aconv (el (n - 37) l)
       `read (memory :> bytes8(word(pc + data_s2n_tls13_aes128_gcm + 8)))
          (s:armstate) = word 12` &&
     aconv (el (n - 21) l)
       `~bit 0 (read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_chacha20_poly1305 +
          s2n_record_algorithm__flags))) (s:armstate))` &&
     aconv (el (n - 22) l)
       `bit 2 (read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_chacha20_poly1305 +
          s2n_record_algorithm__flags))) (s:armstate))` &&
     hyp s2n_lib_static = [] && frees(concl s2n_lib_static) = []))
  "true";;

t159_check "3.42"
  "a complete header of the record in header_in means that buffer_in has a \
   block and nothing unread beyond the record (D1b-xii, a228): the last \
   conjunct of s2n_srv_in_rel"
  (string_of_bool(
     (let l = conjuncts(t159_let_body(def_rhs s2n_srv_in_rel)) in
      aconv (el (length l - 3) l)
       `(hwc:num) = 5 ==> ~((bbd:int64) = word 0) /\ (bwc:num) = brc`) &&
     hyp s2n_srv_in_rel = [] && frees(concl s2n_srv_in_rel) = []))
  "true";;

t159_check "3.43"
  "s2n_cfg_ok has the three flags that only the code of a client or of the \
   early data sets clear (D1b-xii, a228 and a231): the receive flag of the \
   kernel TLS, the early data expected flag and the renegotiation flag, its \
   last three conjuncts"
  (string_of_bool(
     let l = conjuncts(t159_let_body(def_rhs s2n_cfg_ok)) in
     let n = length l in
     aconv (el (n - 3) l)
       `~bit s2n_connection__ktls_recv_enabled_bit
          (read (memory :> bytes8
            (word_add (conn:int64) (word s2n_connection__ktls_recv_enabled)))
            (s:armstate))` &&
     aconv (el (n - 2) l)
       `~bit s2n_connection__early_data_expected_bit
          (read (memory :> bytes8
            (word_add (conn:int64) (word s2n_connection__early_data_expected)))
            (s:armstate))` &&
     aconv (el (n - 1) l)
       `~bit s2n_connection__handshake__renegotiation_bit
          (read (memory :> bytes8
            (word_add (conn:int64)
              (word s2n_connection__handshake__renegotiation)))
            (s:armstate))` &&
     hyp s2n_cfg_ok = [] && frees(concl s2n_cfg_ok) = []))
  "true";;

t159_check "3.44"
  "the protocol version of the connection is 0, 33 or 34 (never SSLv3: \
   D1b-xii, a228): the last conjunct of s2n_srv_fields and of \
   s2n_srv_fields_in"
  (string_of_bool(
     let c = `(let apv = val(read (memory :> bytes8
                 (word_add (conn:int64)
                   (word s2n_connection__actual_protocol_version)))
                 (s:armstate)) in
               apv = 0 \/ apv = 33 \/ apv = 34)` in
     aconv (last(conjuncts(def_rhs s2n_srv_fields))) c &&
     aconv (last(conjuncts(def_rhs s2n_srv_fields_in))) c))
  "true";;

t159_check "3.45"
  "the protocol version is established only when a ServerHello is in the \
   trace or in flight (last conjunct of s2n_int_misc, D1b-xii, a231) and the \
   initial parameters have the null suite (last conjunct of s2n_int_suite, \
   D1b-xii, a228)"
  (string_of_bool(
     (let l = conjuncts(t159_let_body(def_rhs s2n_int_misc)) in
      aconv (el (length l - 2) l)
       `~(read (memory :> bytes8
            (word_add (conn:int64)
              (word s2n_connection__actual_protocol_version_established)))
            (s:armstate) = word 0)
        ==> tls_sent_sh mp`) &&
     aconv (last(conjuncts(t159_let_body(def_rhs s2n_int_suite))))
       `read (memory :> bytes64
          (word_add (read (memory :> bytes64
                      (word_add (conn:int64) (word s2n_connection__initial)))
                      (s:armstate))
                    (word s2n_crypto_parameters__cipher_suite))) s =
        word(pc + data_s2n_null_cipher_suite)`))
  "true";;

t159_check "3.46"
  "the failed outcome of the read driver and of the message processor keeps \
   the configuration (D1b-xii, a221): the failed disjuncts of s2n_drv_rd_post \
   and s2n_drv_mp_post have s2n_cfg_ok and the block of the configuration \
   live"
  (string_of_bool(
     let c = `s2n_cfg_ok (pc:num) (conn:int64) (s:armstate)` in
     let m = `MEM (read (memory :> bytes64
                  (word_add (conn:int64) (word s2n_connection__config)))
                  (s:armstate), s2n_config_size)
                 ((live:H->(int64#num)list) h')` in
     t159_count c (def_rhs s2n_drv_rd_post) = 1 &&
     t159_count m (def_rhs s2n_drv_rd_post) = 1 &&
     t159_count c (def_rhs s2n_drv_mp_post) = 1 &&
     t159_count m (def_rhs s2n_drv_mp_post) = 1))
  "true";;

t159_check "3.47"
  "the stored ClientHello decodes from the last ClientHello message of the \
   trace (D1b-xii, a198): the existential of s2n_int_ch has the conjunct \
   tls_msg_ch m = SOME (tls_ch_repair hello)"
  (string_of_bool(
     t159_count
       `tls_msg_ch (m:byte list) =
        SOME (tls_ch_repair (hello:tls_client_hello))`
       (def_rhs s2n_int_ch) = 1))
  "true";;

t159_check "3.48"
  "the record MAC of the initial crypto parameters is a keyed HMAC of the \
   algorithm NONE (D1b-xii, a228): the last conjunct of s2n_int_hashes"
  (string_of_bool(
     t159_count `s2n_hmac_keyed_gcc13_O2` (def_rhs s2n_int_hashes) = 1 &&
     hyp s2n_int_hashes = [] && frees(concl s2n_int_hashes) = []))
  "true";;

t159_check "3.49"
  "the stuffer alert_in is a view of the 2 bytes inside the connection and \
   not growable (D1b-xii, a231): the last two conjuncts of s2n_int_shape \
   (the data pointer and the size) and the last conjunct of s2n_int_blobs"
  (string_of_bool(
     let l = conjuncts(def_rhs s2n_int_shape) in
     let n = length l in
     aconv (el (n - 2) l)
       `read (memory :> bytes64
          (word_add (conn:int64) (word s2n_connection__alert_in)))
          (s:armstate) =
        word_add conn (word s2n_connection__alert_in_data)` &&
     aconv (el (n - 1) l)
       `read (memory :> bytes32
          (word_add (conn:int64) (word (s2n_connection__alert_in + 8))))
          (s:armstate) = word 2` &&
     aconv (last(conjuncts(def_rhs s2n_int_blobs)))
       `~bit 1 (read (memory :> bytes8
          (word_add (conn:int64) (word (s2n_connection__alert_in + 36))))
          (s:armstate))` &&
     hyp s2n_int_shape = [] && hyp s2n_int_blobs = []))
  "true";;

t159_check "3.50"
  "the initial parameters have the null suite whatever the buffer out \
   holds (D15, a207): the last conjunct of s2n_int_out, not under the test \
   of the data pointer of out"
  (string_of_bool(
     aconv (last(conjuncts(t159_let_body(def_rhs s2n_int_out))))
       `read (memory :> bytes64
          (word_add (ini:int64) (word s2n_crypto_parameters__cipher_suite)))
          (s:armstate) = word(pc + data_s2n_null_cipher_suite)` &&
     hyp s2n_int_out = [] && frees(concl s2n_int_out) = []))
  "true";;

t159_check "3.51"
  "the static bytes and the record algorithms of the suites of TLS 1.3 \
   (D16, a207): the last seven conjuncts of s2n_lib_static (the byte of \
   s2n_unknown_protocol_version is 0; the HMAC algorithm 0 and the flags \
   word 4 of the three record algorithms of TLS 1.3) and the last three of \
   s2n_lib_init but one (the record_alg of the three suites of TLS 1.3), \
   both before the last thirteen (3.72, 3.77) and the last two (3.73) that \
   D1b-xv adds"
  (string_of_bool(
     let l0 = conjuncts(def_rhs s2n_lib_static) in
     let l = fst(chop_list (length l0 - 13) l0) in
     let n = length l in
     let m0 = conjuncts(def_rhs s2n_lib_init) in
     let m = fst(chop_list (length m0 - 2) m0) in
     let k = length m in
     n >= 20 && k >= 3 &&
     aconv (el (n - 20) l)
       `read (memory :> bytes8(word(pc + data_s2n_unknown_protocol_version)))
          (s:armstate) = word 0` &&
     aconv (el (n - 19) l)
       `read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_aes128_gcm +
          s2n_record_algorithm__hmac_alg))) (s:armstate) = word 0` &&
     aconv (el (n - 18) l)
       `read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_aes128_gcm +
          s2n_record_algorithm__flags))) (s:armstate) = word 4` &&
     aconv (el (n - 14) l)
       `read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_chacha20_poly1305 +
          s2n_record_algorithm__flags))) (s:armstate) = word 4` &&
     aconv (el (k - 4) m)
       `read (memory :> bytes64(word(pc + data_s2n_tls13_aes_128_gcm_sha256 +
          s2n_cipher_suite__record_alg))) (s:armstate) =
        word(pc + data_s2n_tls13_record_alg_aes128_gcm)` &&
     aconv (el (k - 2) m)
       `read (memory :> bytes64(word(pc +
          data_s2n_tls13_chacha20_poly1305_sha256 +
          s2n_cipher_suite__record_alg))) (s:armstate) =
        word(pc + data_s2n_tls13_record_alg_chacha20_poly1305)` &&
     hyp s2n_lib_static = [] && hyp s2n_lib_init = [] &&
     frees(concl s2n_lib_static) = [] && frees(concl s2n_lib_init) = []))
  "true";;

t159_check "3.52"
  "the records written carry the trace and the first rc bytes of the \
   message in flight, and the record of a change_cipher_spec in flight \
   exactly when rc is not 0 (D13, a207): s2n_srv_io_ro is the last \
   conjunct of s2n_srv_int2 (the boundary) and of s2n_drv_inv (the driver), \
   and not a part of the invariants inside a handler (s2n_srv_inv_send_in, \
   s2n_srv_inv_pend_in); its text, no hypotheses and no free variables"
  (string_of_bool(
     let uses_const c tm =
       can (find_term (fun t -> is_const t && fst(dest_const t) = c)) tm in
     let tok = `s2n_srv_io_ro (conn:int64) (g:tls_ghost) (s:armstate)` in
     aconv (last(conjuncts(def_rhs s2n_srv_int2))) tok &&
     aconv (last(conjuncts(def_rhs s2n_drv_inv))) tok &&
     not(uses_const "s2n_srv_io_ro" (def_rhs s2n_srv_inv_send_in)) &&
     not(uses_const "s2n_srv_io_ro" (def_rhs s2n_srv_inv_pend_in)) &&
     aconv (t159_let_body(def_rhs s2n_srv_io_ro))
       `(!m. tls_g_fl (g:tls_ghost) = [EvMsg F m]
             ==> tls_ro_ok F
                   (tls_items T []
                     (APPEND (tls_g_tr g) [EvMsg F (SUB_LIST(0,rc) m)]))
                   (tls_g_ro g)) /\
        (tls_g_fl g = [EvCcs F]
         ==> tls_ro_ok F
               (tls_items T []
                 (if rc = 0 then tls_g_tr g
                  else APPEND (tls_g_tr g) [EvCcs F]))
               (tls_g_ro g))` &&
     hyp s2n_srv_io_ro = [] && frees(concl s2n_srv_io_ro) = []))
  "true";;

t159_check "3.53"
  "the position after a receive handler (D1b-xiii, main, a180/a205): the \
   success part of the postcondition of s2n_hs_recv_contract_rep has \
   s2n_srv_fl_pos of the trace and the message in flight, after the \
   invariant inside the call"
  (string_of_bool(
     has_sub (def_rhs s2n_hs_recv_contract_rep)
       `s2n_srv_fl_pos (conn:int64) (tls_g_tr (g:tls_ghost))
          [EvMsg T (tls_handshake (mt:byte,body:byte list))] (s:armstate)` &&
     t159_count `s2n_srv_fl_pos` (def_rhs s2n_hs_recv_contract_rep) = 1 &&
     hyp s2n_hs_recv_contract_rep = [] &&
     frees(concl s2n_hs_recv_contract_rep) = []))
  "true";;

t159_check "3.54"
  "the required hashes with the events in flight (D1b-xiii, main, a180/a205): \
   the clause of required_hash_algs of s2n_int_hashes is under the test of \
   the messages of the trace and of the flight, not of the trace alone (the \
   first ClientHello in flight has narrowed it)"
  (string_of_bool(
     has_sub (def_rhs s2n_int_hashes)
       `~(APPEND (ms:(byte list)list) (tls_ev_msgs (fl:tls_ev list)) = [])
        ==> ALL (\a. ~((rq:num->byte) a = word 0) <=> a = (prf:num))
              [1; 2; 3; 4; 5; 6; 7]` &&
     hyp s2n_int_hashes = [] && frees(concl s2n_int_hashes) = []))
  "true";;

t159_check "3.55"
  "the renegotiation bit of the byte at conn + 2056 is clear at both hellos \
   (D1b-xiv, G2 of a204): in the conjunct of s2n_int_fresh that has the bit \
   client_hello_received clear"
  (string_of_bool(
     has_sub (def_rhs s2n_int_fresh)
       `~bit s2n_connection__handshake__renegotiation_bit
          (read (memory :> bytes8
            (word_add (conn:int64)
              (word s2n_connection__handshake__renegotiation))) (s:armstate))`
     && hyp s2n_int_fresh = [] && frees(concl s2n_int_fresh) = []))
  "true";;

t159_check "3.56"
  "the KEM preferences of the policy are not NULL and have no TLS 1.3 group \
   (D1b-xiv, G5 of a204): two conjuncts of s2n_cfg_rel, and the 32 bytes of \
   the structure are among the regions of the policy (s2n_pol_regions, so \
   in s2n_pol_static)"
  (string_of_bool(
     has_sub (def_rhs s2n_cfg_rel)
       `~(read (memory :> bytes64
            (word_add (policy:int64)
              (word s2n_security_policy__kem_preferences))) (s:armstate) =
          word 0)` &&
     has_sub (def_rhs s2n_cfg_rel)
       `read (memory :> bytes8
          (word_add (read (memory :> bytes64
                      (word_add (policy:int64)
                        (word s2n_security_policy__kem_preferences)))
                      (s:armstate))
                    (word s2n_kem_preferences__tls13_kem_group_count)))
          s = word 0` &&
     not(has_sub (def_rhs s2n_cfg_rel)
       `read (memory :> bytes64
          (word_add (policy:int64)
            (word s2n_security_policy__kem_preferences))) (s:armstate) =
        word 0 \/ (b:bool)`) &&
     has_sub (def_rhs s2n_pol_regions)
       `s2n_fp_blk (kp:int64) s2n_kem_preferences_size` &&
     hyp s2n_cfg_rel = [] && frees(concl s2n_cfg_rel) = [] &&
     hyp s2n_pol_regions = [] && frees(concl s2n_pol_regions) = []))
  "true";;

t159_check "3.57"
  "the sizes of the blobs of the TLS 1.3 labels and the key sizes of the \
   three ciphers of TLS 1.3 (D1b-xiv, a205): the thirteen conjuncts of \
   s2n_lib_static before the last thirteen (3.72, 3.77)"
  (string_of_bool(
     let l = conjuncts(def_rhs s2n_lib_static) in
     let n = length l - 3 in
     let labs = ["client_early_traffic_secret","c e traffic";
                 "client_handshake_traffic_secret","c hs traffic";
                 "server_handshake_traffic_secret","s hs traffic";
                 "client_application_traffic_secret","c ap traffic";
                 "server_application_traffic_secret","s ap traffic";
                 "finished","finished"; "exporter_master_secret","exp master";
                 "resumption_master_secret","res master";
                 "traffic_secret_key","key"; "traffic_secret_iv","iv"] in
     let lab_tm (nm,st) = parse_term
        ("read (memory :> bytes32(word(pc + data_s2n_tls13_label_" ^ nm ^
         " + s2n_blob__size))) (s:armstate) = word(LENGTH \"" ^ st ^
         "\")") in
     let kms = ["data_s2n_tls13_aes128_gcm",16; "data_s2n_tls13_aes256_gcm",32;
                "data_s2n_chacha20_poly1305",32] in
     let kms_tm (nm,v) = parse_term
        ("read (memory :> bytes8(word(pc + " ^ nm ^ " + 48))) " ^
         "(s:armstate) = word " ^ string_of_int v) in
     n >= 23 &&
     forall (fun (i,tm) -> aconv (el (n - 23 + i) l) tm)
       (zip (0--12) (map lab_tm labs @ map kms_tm kms)) &&
     hyp s2n_lib_static = [] && frees(concl s2n_lib_static) = []))
  "true";;

t159_check "3.58"
  "the share sizes of the four static curves (D1b-xiv, a238 and a198): the \
   last four conjuncts of s2n_lib_static_tab"
  (string_of_bool(
     let l = conjuncts(def_rhs s2n_lib_static_tab) in
     let n = length l in
     let cu_tm (nm,v) = parse_term
        ("read (memory :> bytes8(word(pc + data_s2n_ecc_curve_" ^ nm ^
         " + 16))) (s:armstate) = word " ^ string_of_int v) in
     n >= 5 &&
     forall (fun (i,tm) -> aconv (el (n - 5 + i) l) tm)
       (zip (0--3) (map cu_tm ["x25519",32; "secp256r1",65; "secp384r1",97;
                               "secp521r1",133])) &&
     hyp s2n_lib_static_tab = [] && frees(concl s2n_lib_static_tab) = []))
  "true";;

t159_check "3.59"
  "a partial header has its bytes in buffer_in (D1b-xiv, D-U of a228): the \
   last but one conjunct of s2n_srv_in_rel"
  (string_of_bool(
     (let l = conjuncts(t159_let_body(def_rhs s2n_srv_in_rel)) in
      aconv (el (length l - 2) l)
       `(hwc:num) < 5 ==> (brc:num) = hwc`) &&
     hyp s2n_srv_in_rel = [] && frees(concl s2n_srv_in_rel) = []))
  "true";;

t159_check "3.60"
  "the four contexts of the keyed HMAC of the initial parameters are apart \
   from the eight contexts of the handshake hashes (D1b-xiv, B2 of a205 and \
   a228): inside the existential of the last conjunct of s2n_int_hashes"
  (string_of_bool(
     has_sub (def_rhs s2n_int_hashes)
       `ALL (\q. ~MEM (q:int64) (s2n_handshake_hashes_ctxs_gcc13_O2
                                   (ctx:num->int64)))
            [ictx:int64; ikctx; octx; okctx]` &&
     t159_count `s2n_hmac_keyed_gcc13_O2` (def_rhs s2n_int_hashes) = 1 &&
     hyp s2n_int_hashes = [] && frees(concl s2n_int_hashes) = []))
  "true";;

t159_check "3.61"
  "the digests of the algorithms 1 to 7 have the lengths HL (D1b-xiv, a205): \
   s2n_hfr_hlaw, a conjunct of the environment next to s2n_hash_sizes_law"
  (string_of_bool(
     aconv (def_rhs s2n_hfr_hlaw)
       `!a x. 1 <= a /\ a <= 7
              ==> LENGTH ((H:tls_hashf) a x) = (HL:num->num) a` &&
     has_sub (def_rhs s2n_srv_env_lib) `s2n_hfr_hlaw (H:tls_hashf) HL` &&
     has_sub (def_rhs s2n_srv_env_lib) `s2n_hash_sizes_law (HL:num->num)` &&
     hyp s2n_hfr_hlaw = [] && frees(concl s2n_hfr_hlaw) = []))
  "true";;

t159_check "3.62"
  "the table entry of the dispatch (D1b-xiv, (b) of a196 and a205): the \
   precondition of s2n_hs_recv_contract_rep says that the entry of the row \
   of the handshake type at the message number has the writer 67, the \
   record type TLS_HANDSHAKE and the message type of the message"
  (string_of_bool(
     has_sub (def_rhs s2n_hs_recv_contract_rep)
       `tls13_sm_writer_gcc13_O2
          (EL (mn:num) (tls13_handshake_row_gcc13_O2 (t:num))) = 67` &&
     has_sub (def_rhs s2n_hs_recv_contract_rep)
       `tls13_sm_record_type_gcc13_O2
          (EL (mn:num) (tls13_handshake_row_gcc13_O2 (t:num))) =
        TLS_HANDSHAKE` &&
     has_sub (def_rhs s2n_hs_recv_contract_rep)
       `(mt:byte) = word(tls13_sm_message_type_gcc13_O2
          (EL (mn:num) (tls13_handshake_row_gcc13_O2 (t:num))))` &&
     t159_count `s2n_srv_fl_pos` (def_rhs s2n_hs_recv_contract_rep) = 1 &&
     hyp s2n_hs_recv_contract_rep = [] &&
     frees(concl s2n_hs_recv_contract_rep) = []))
  "true";;

t159_check "3.63"
  "the post of the change_cipher_spec sender has the byte 1 in handshake.io \
   with the read cursor 0 (D1b-xiv, D23 of a207): s2n_srv_io_msg conn \
   [word 1] s in place of s2n_srv_io_ccs"
  (string_of_bool(
     has_sub (def_rhs s2n_hs_ccs_send_contract_rep)
       `s2n_srv_io_msg (conn:int64) [word 1:byte] (s:armstate)` &&
     not(can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "s2n_srv_io_ccs"))
              (def_rhs s2n_hs_ccs_send_contract_rep)) &&
     hyp s2n_hs_ccs_send_contract_rep = [] &&
     frees(concl s2n_hs_ccs_send_contract_rep) = []))
  "true";;

t159_check "3.64"
  "the null record algorithm belongs to the null suite only (D1b-xiv, \
   a228): the conjunct of s2n_lib_init before the last two (3.73)"
  (string_of_bool(
     (let m0 = conjuncts(def_rhs s2n_lib_init) in
      aconv (el (length m0 - 3) m0)
       `ALL (\t. ~(FST t = data_s2n_null_cipher_suite)
                 ==> ~(read (memory :> bytes64(word(pc + FST t +
                              s2n_cipher_suite__record_alg))) (s:armstate) =
                       word(pc + data_s2n_record_alg_null)))
            s2n_static_suites_gcc13_O2`) &&
     hyp s2n_lib_init = [] && frees(concl s2n_lib_init) = []))
  "true";;

t159_check "3.65"
  "a complete header means the view `in` with read cursor 0 (D1b-xiv, \
   a228): the last conjunct of s2n_srv_in_rel"
  (string_of_bool(
     aconv (last(conjuncts(t159_let_body(def_rhs s2n_srv_in_rel))))
       `(hwc:num) = 5 ==> ~((ind:int64) = word 0) /\ (irc:num) = 0` &&
     hyp s2n_srv_in_rel = [] && frees(concl s2n_srv_in_rel) = []))
  "true";;

t159_check "3.66"
  "a block of buffer_in has 16384 bytes (D1b-xiv, a228): the last conjunct \
   of s2n_int_bufs and of its copy s2n_hsl_int_bufs_nohio"
  (string_of_bool(
     (let last_of th =
        last(conjuncts(t159_let_body(rand(def_rhs th)))) in
      forall (fun th ->
                aconv (last_of th)
                  `~((bd:int64) = word 0) ==> (bsz:num) = 16384`)
             [s2n_int_bufs; s2n_hsl_int_bufs_nohio]) &&
     hyp s2n_int_bufs = [] && frees(concl s2n_int_bufs) = []))
  "true";;

t159_check "3.67"
  "the protocol version is not set before the first hello (D1b-xiv, a204): \
   in the first conjunct of s2n_int_fresh, the byte actual_protocol_version \
   is 0 when there is no ClientHello in the trace and the flight"
  (string_of_bool(
     has_sub (def_rhs s2n_int_fresh)
       `read (memory :> bytes8
          (word_add (conn:int64)
            (word s2n_connection__actual_protocol_version))) (s:armstate) =
        word 0` &&
     hyp s2n_int_fresh = [] && frees(concl s2n_int_fresh) = []))
  "true";;

t159_check "3.68"
  "the cipher of a static record algorithm other than the null one is not \
   the null cipher (D1b-xiv, a228): the last conjunct of s2n_lib_static_tab"
  (string_of_bool(
     aconv (last(conjuncts(def_rhs s2n_lib_static_tab)))
       `ALL (\r. ~(FST r = data_s2n_record_alg_null)
                 ==> ~(read (memory :> bytes64(word(pc + FST r)))
                         (s:armstate) = word(pc + data_s2n_null_cipher)))
            s2n_static_ras_gcc13_O2` &&
     hyp s2n_lib_static_tab = [] && frees(concl s2n_lib_static_tab) = []))
  "true";;

t159_check "3.69"
  "H-NOFAIL (D1b-xiv, a238): the conjunct s2n_lib_vcs of the library part of \
   the environment, just before s2n_lib_small, is s2n_lib_vc at the window \
   s2n_skw with the verdict ptv and the share sizes tls_nid_share_size; \
   s2n_lib_vc has seven conjuncts that are ensures statements (the contracts \
   of the decoder with no failure of the library); it is not part of \
   s2n_lib_ks, which is in the second witness of the satisfiability of the \
   environment"
  (string_of_bool(
     let envc = conjuncts(def_rhs s2n_srv_env_lib)
     and vc = conjuncts(def_rhs s2n_lib_vc) in
     length vc = 7 &&
     (let h,args = strip_comb(el (length envc - 3) envc) in
      fst(dest_const h) = "s2n_lib_vcs" &&
      map (fun a -> fst(dest_var a)) args =
        ["imp"; "ea"; "el"; "ev"; "ka"; "kl"; "kv"; "kko"; "pt"; "ptv"]) &&
     aconv (def_rhs s2n_lib_vcs)
       (subst [mk_small_numeral s2n_skw, `skw:num`]
          `s2n_lib_vc (imp:string->int64) (ea:int64) (el:num) (ev:num) skw
             (ka:int64) (kl:num) (kv:num->int64->kex_obj option) (kko:num->M)
             (pt:tls_ptf) (ptv:num->byte list->bool) tls_nid_share_size`) &&
     not(can (find_term (fun t -> is_const t &&
                           fst(dest_const t) = "s2n_lib_vc"))
              (def_rhs s2n_lib_ks)) &&
     forall (fun th -> hyp th = [] && frees(concl th) = [])
       [s2n_lib_vc; s2n_lib_vcs; s2n_lib_ks; s2n_lib_small]))
  "true";;

(* the body of a definition with its lets removed (the conjuncts of a let   *)
(* body are the conjuncts of the term under the lambdas)                     *)
let rec t159_unlet tm =
  try let (f,x) = dest_comb tm in
      if is_const f && fst(dest_const f) = "LET_END" then t159_unlet x else
      let (l,fa) = dest_comb f in
      if is_const l && fst(dest_const l) = "LET"
      then t159_unlet (snd(dest_abs fa)) else tm
  with Failure _ -> tm;;

t159_check "3.70"
  "the KEM blobs of the server and of the client and the key slots of the \
   curves of the two KEM groups (conn + 760 and conn + 864) are zero while \
   no ServerHello is in the trace (D1b-xv, a238, a204, a258; before: the \
   client's blobs and slot while no ClientHello is): the four conclusions \
   of the last conjunct of s2n_int_fresh, whose premise is ~tls_sent_sh \
   (BUTLAST ms): the message in flight, a ServerHello, is not in the trace; \
   the blobs and the client's slot occur nowhere else"
  (string_of_bool(
     (let c0 = last(conjuncts(t159_unlet(def_rhs s2n_int_fresh))) in
      let (pr,cn) = dest_imp c0 in
      aconv pr `~tls_sent_sh (BUTLAST (ms:(byte list)list))` &&
      let its = conjuncts cn in
      length its = 4 &&
      aconv (el 0 its)
       `read (memory :> bytes
          (word_add (conn:int64)
            (word (s2n_connection__kex_params__server_kem_group_params +
                   16)),72)) (s:armstate) = 0` &&
      aconv (el 1 its)
       `read (memory :> bytes64
          (word_add (conn:int64) (word s2n_kem_srv_pkey))) (s:armstate) =
        word 0` &&
      aconv (el 2 its)
       `read (memory :> bytes
          (word_add (conn:int64)
            (word (s2n_connection__kex_params__client_kem_group_params +
                   16)),72)) (s:armstate) = 0` &&
      aconv (el 3 its)
       `read (memory :> bytes64
          (word_add (conn:int64)
            (word (s2n_connection__kex_params__client_kem_group_params +
                   96)))) (s:armstate) = word 0`) &&
     t159_count
       `read (memory :> bytes64
          (word_add (conn:int64)
            (word (s2n_connection__kex_params__client_kem_group_params +
                   96)))) (s:armstate) = word 0`
       (def_rhs s2n_int_fresh) = 1 &&
     t159_count
       `read (memory :> bytes
          (word_add (conn:int64)
            (word (s2n_connection__kex_params__client_kem_group_params +
                   16)),72)) (s:armstate) = 0`
       (def_rhs s2n_int_fresh) = 1 &&
     layout "s2n_connection__kex_params__client_kem_group_params" + 16 =
       layout ("s2n_connection__kex_params__client_kem_group_params__" ^
               "kem_params__public_key") &&
     layout "s2n_connection__kex_params__client_kem_group_params" + 96 =
       layout ("s2n_connection__kex_params__client_kem_group_params__" ^
               "ecc_params__evp_pkey")))
  "true";;


t159_check "3.71"
  "the key object of the curve of the server's KEM group (conn + 760) is NULL \
   at the entries of the two hellos (D1b-xv, a198 and a210): the last \
   conclusion of the conjunct of s2n_int_fresh that has the bit \
   client_hello_received clear, and the slot is in the read set of s2n_int_\
   fresh and no longer in that of s2n_cfg_ok"
  (string_of_bool(
     has_sub (def_rhs s2n_int_fresh)
       `~bit s2n_connection__handshake__renegotiation_bit
          (read (memory :> bytes8
            (word_add (conn:int64)
              (word s2n_connection__handshake__renegotiation))) (s:armstate))
        /\ read (memory :> bytes64
                  (word_add conn (word s2n_kem_srv_pkey))) s = word 0` &&
     t159_count `read (memory :> bytes64
                  (word_add (conn:int64) (word s2n_kem_srv_pkey)))
                  (s:armstate) = word 0` (def_rhs s2n_int_fresh) = 2 &&
     hyp s2n_int_fresh = [] && frees(concl s2n_int_fresh) = []))
  "true";;

t159_check "3.72"
  "the bytes of the strings of the ten labels of TLS 1.3 (D1b-xv, a205): \
   the ten conjuncts of s2n_lib_static before the last three (3.77)"
  (string_of_bool(
     let l = conjuncts(def_rhs s2n_lib_static) in
     let n = length l - 3 in
     let labs = ["client_early_traffic_secret","c e traffic";
                 "client_handshake_traffic_secret","c hs traffic";
                 "server_handshake_traffic_secret","s hs traffic";
                 "client_application_traffic_secret","c ap traffic";
                 "server_application_traffic_secret","s ap traffic";
                 "finished","finished"; "exporter_master_secret","exp master";
                 "resumption_master_secret","res master";
                 "traffic_secret_key","key"; "traffic_secret_iv","iv"] in
     let str_tm (nm,st) = parse_term
        ("read (memory :> bytelist(word(pc + data_s2n_tls13_label_" ^ nm ^
         "_data),LENGTH \"" ^ st ^ "\")) (s:armstate) = tls_ascii \"" ^
         st ^ "\"") in
     n >= 10 &&
     forall (fun (i,tm) -> aconv (el (n - 10 + i) l) tm)
       (zip (0--9) (map str_tm labs)) &&
     hyp s2n_lib_static = [] && frees(concl s2n_lib_static) = []))
  "true";;

t159_check "3.73"
  "the digests of the empty string in the data of the image after s2n_init \
   (D1b-xv, a205): the last two conjuncts of s2n_lib_init, with the \
   constants of 32 and 48 bytes; the environment says that H has them at \
   the algorithms 4 and 5 (s2n_hfr_empty_digests, the conjunct of \
   s2n_srv_env_lib after s2n_hfr_hlaw)"
  (string_of_bool(
     (let l = conjuncts(def_rhs s2n_lib_init) in
      let n = length l in
      n >= 2 &&
      aconv (el (n - 2) l)
       `read (memory :> bytelist(word(pc + data_sha256_empty_digest),32))
          (s:armstate) = s2n_empty_digest_sha256` &&
      aconv (el (n - 1) l)
       `read (memory :> bytelist(word(pc + data_sha384_empty_digest),48))
          (s:armstate) = s2n_empty_digest_sha384`) &&
     can prove(`LENGTH s2n_empty_digest_sha256 = 32`,
               REWRITE_TAC[s2n_empty_digest_sha256; LENGTH] THEN
               CONV_TAC NUM_REDUCE_CONV) &&
     can prove(`LENGTH s2n_empty_digest_sha384 = 48`,
               REWRITE_TAC[s2n_empty_digest_sha384; LENGTH] THEN
               CONV_TAC NUM_REDUCE_CONV) &&
     (let l = conjuncts(def_rhs s2n_srv_env_lib) in
      exists (fun (a,b) ->
               aconv a `s2n_hfr_hlaw (H:tls_hashf) (HL:num->num)` &&
               aconv b `s2n_hfr_empty_digests (H:tls_hashf)`)
             (zip (butlast l) (tl l))) &&
     aconv (def_rhs s2n_hfr_empty_digests)
       `(H:tls_hashf) 4 [] = s2n_empty_digest_sha256 /\
        H 5 [] = s2n_empty_digest_sha384` &&
     hyp s2n_lib_init = [] && frees(concl s2n_lib_init) = [] &&
     hyp s2n_hfr_empty_digests = [] &&
     frees(concl s2n_hfr_empty_digests) = []))
  "true";;

t159_check "3.74"
  "the clause on the HelloRetryRequest of the flight (D1b-xv, a247): \
   s2n_srv_fl_nc has the three clauses (nothing in flight, a message of the \
   server: no cookie in the trace with it if it is the only event, a \
   record of change_cipher_spec: nothing) and is the second conjunct of \
   the consequent of s2n_srv_fl_pos (not a conjunct of s2n_srv_inv_send_in)"
  (string_of_bool(
     (let cs = map (snd o strip_forall) (conjuncts(concl s2n_srv_fl_nc)) in
      length cs = 3 &&
      aconv (el 0 cs) `s2n_srv_fl_nc (tr:tls_ev list) ([]:tls_ev list) <=> T`
      && aconv (el 1 cs)
       `s2n_srv_fl_nc (tr:tls_ev list) (CONS (EvMsg b m) rest) <=>
        (b = F /\ rest = []
         ==> tls_hrr_nocookie (tls_ev_msgs (APPEND tr [EvMsg b m])))` &&
      aconv (el 2 cs)
       `s2n_srv_fl_nc (tr:tls_ev list) (CONS (EvCcs b) rest) <=> T`) &&
     has_sub (def_rhs s2n_srv_fl_pos)
       `s2n_rel_progress (sm:num) (t:num) ((mn:num) + 1)
          (APPEND (tr:tls_ev list) (fl:tls_ev list)) /\
        s2n_srv_fl_nc tr fl` &&
     t159_count `s2n_srv_fl_nc` (def_rhs s2n_srv_fl_pos) = 1 &&
     not(has_sub (def_rhs s2n_srv_inv_send_in)
           `s2n_srv_fl_nc (tr:tls_ev list) (fl:tls_ev list)`) &&
     hyp s2n_srv_fl_nc = [] &&
     hyp s2n_srv_fl_pos = [] && frees(concl s2n_srv_fl_pos) = [] &&
     hyp S2N_SRV_FL_POS_NIL = [] && frees(concl S2N_SRV_FL_POS_NIL) = []))
  "true";;

t159_check "3.75"
  "the success part of the send contract of a handler ends with F5 (D1b-xv, \
   a247): the trace with the message in flight has no HelloRetryRequest \
   with a cookie, right after the event of the sender (F4); the receive \
   contract has no such conjunct"
  (string_of_bool(
     has_sub (def_rhs s2n_hs_send_contract_rep)
       `tls_ev_event (EvMsg F (tls_handshake (mt:byte,body:byte list))) =
        SOME (s2n_hsl_send_ev mt (sh:bool)) /\
        tls_hrr_nocookie
          (tls_ev_msgs (APPEND (tls_g_tr (g:tls_ghost))
                               [EvMsg F (tls_handshake (mt,body))]))` &&
     t159_count `tls_hrr_nocookie` (def_rhs s2n_hs_send_contract_rep) = 1 &&
     t159_count `tls_hrr_nocookie` (def_rhs s2n_hs_recv_contract_rep) = 0 &&
     hyp s2n_hs_send_contract_rep = [] &&
     frees(concl s2n_hs_send_contract_rep) = []))
  "true";;

t159_check "3.76"
  "no protected record is among the records read while the trace has no \
   Finished message (D1b-xv, a249): the new predicate s2n_int_noprot, a pure \
   predicate of the ghost state, is the last conjunct of s2n_int_misc"
  (string_of_bool(
     aconv (def_rhs s2n_int_noprot)
       `tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = 0
        ==> FILTER tls_rec_prot (tls_g_ri g) = []` &&
     aconv (last(conjuncts(t159_let_body(def_rhs s2n_int_misc))))
       `s2n_int_noprot (g:tls_ghost)` &&
     t159_count `s2n_int_noprot` (def_rhs s2n_int_misc) = 1 &&
     hyp s2n_int_noprot = [] && frees(concl s2n_int_noprot) = [] &&
     hyp s2n_int_misc = [] && frees(concl s2n_int_misc) = []))
  "true";;

t159_check "3.77"
  "the label derived and the zero bytes of the library (D1b-xv-b, a249, \
   a258): the last three conjuncts of s2n_lib_static: the size of the blob \
   of the label (7), its string, and the 48 bytes of zero_value_bytes, \
   which the secrets update reads"
  (string_of_bool(
     let l = conjuncts(def_rhs s2n_lib_static) in
     let n = length l in
     n >= 3 &&
     aconv (el (n - 3) l)
       `read (memory :> bytes32(word(pc +
          data_s2n_tls13_label_derived_secret + s2n_blob__size)))
          (s:armstate) = word(LENGTH "derived")` &&
     aconv (el (n - 2) l)
       `read (memory :> bytelist(word(pc +
          data_s2n_tls13_label_derived_secret_data),LENGTH "derived"))
          (s:armstate) = tls_ascii "derived"` &&
     aconv (el (n - 1) l)
       `read (memory :> bytes(word(pc + data_zero_value_bytes),48))
          (s:armstate) = 0` &&
     hyp s2n_lib_static = [] && frees(concl s2n_lib_static) = []))
  "true";;

Printf.printf "TOPLEVEL CHECKS DONE\n%!";;
