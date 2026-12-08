(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_conn_find_name_matching_certs(conn) in the image, with the 66 bytes   *)
(* that the function leaves at s2n_fnmc_exact described exactly, and the     *)
(* map of domain names given by its pieces. The function is that of          *)
(* s2n_conn_find_name_matching_certs_spec.ml, whose header describes it:     *)
(* the name that the client sent is looked up (in lower case) in the         *)
(* configuration's map of domain names, the 4 certificate pointers of the    *)
(* value are copied to the array of exact matches and the byte               *)
(* exact_sni_match_exists is set; if that gave nothing and the name has a    *)
(* dot, the name with its first label replaced by * is looked up and the     *)
(* wildcard array and byte are written in the same way; bit 5 of the first   *)
(* word of the connection is set if a match exists. The theorem is assumed   *)
(* here, as the others of this directory; it is proved in                    *)
(* s2n_conn_find_name_matching_certs_keep_proof.ml.                          *)
(*                                                                           *)
(* WHAT IS ADDED to the committed statement. (a) The map is given by its     *)
(* pieces as in s2n_map_lookup_regs_spec.ml (the ghosts ma, ml and mv by     *)
(* cap, tbl, keys, kp and mvr in the same place of the list of variables;    *)
(* the representation, the contents fact and the apartness conjuncts as      *)
(* there): the committed one-region form is satisfied by no state of an      *)
(* application. (b) The 66 bytes at the offset s2n_fnmc_exact of the         *)
(* connection (the 4 pointers of the exact matches, the 4 of the wildcard    *)
(* matches, and the two bytes exact_sni_match_exists and                     *)
(* wc_sni_match_exists) are read as one number win0 before the call,         *)
(* instead of the two bytes e0 and wc0 (which stay as ghosts, tied to        *)
(* win0). (c) For the result 0 the postcondition says what the window and    *)
(* the first word of the connection hold afterwards: S2N_CHV2_FNMC_WIN sn    *)
(* mfound mval win0 and S2N_CHV2_FNMC_W0 sn mfound w0 win0, defined below.   *)
(* The new content is that the window keeps its contents where the lookup    *)
(* finds nothing: the committed statement allows any contents there.         *)
(*                                                                           *)
(* WHY. The invariant of the top-level statement says that every pointer of  *)
(* the matches is NULL or a default certificate of the configuration; a      *)
(* ClientHello whose server name is not in the map must leave the pointers   *)
(* as they were (zero for a first ClientHello). The statement of             *)
(* s2n_process_client_hello_gen_spec.ml uses the two definitions below in    *)
(* its postcondition.                                                        *)
(*                                                                           *)
(* THE PROOF (s2n_conn_find_name_matching_certs_keep_proof.ml) follows that  *)
(* of s2n_conn_find_name_matching_certs_proof.ml path by path: the empty     *)
(* name; the exact key found; the exact key absent, with the flag of the     *)
(* exact match set before or with a name without a dot; the wildcard name    *)
(* found; the wildcard name absent; and the failures of the lookups, which   *)
(* claim nothing about the window. The callee is s2n_find_cert_matches of    *)
(* s2n_find_cert_matches_regs_spec.ml; it has a conditional frame (it        *)
(* writes the 32 bytes at matches and the byte only if the key is found),    *)
(* so the window is untouched on the paths where a lookup finds nothing.     *)
(* The proof carries the window as one fact there, and splits it into the    *)
(* two arrays and the two flag bytes (S2N_FNMK_WIN_FIELDS) where a lookup    *)
(* writes or a flag is loaded; after a key is found the lemmas               *)
(* S2N_FNMK_WIN_EXACT and S2N_FNMK_WIN_WILD put the pieces together as       *)
(* S2N_CHV2_FNMC_WIN says. The first word keeps the pattern of the           *)
(* committed proof. The pieces of the map are carried as the predicate       *)
(* s2n_map_in_gcc13_O2, kept to each lookup by the frame of the steps        *)
(* before it (s2n_map_in_frame.ml).                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_find_name_matching_certs_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_find_cert_matches_regs_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_fnmc_exact"; "s2n_fnmc_exists"; "s2n_fnmc_wcexists";
   "s2n_conn_find_name_matching_certs"];;

(* ------------------------------------------------------------------------- *)
(* What s2n_conn_find_name_matching_certs leaves in the 66 bytes at conn +   *)
(* 1440 (the 4 pointers of the exact matches, those of the wildcard matches, *)
(* the flags exact_sni_match_exists and wc_sni_match_exists) and in the      *)
(* first word of the connection, from their contents win0 and w0 before the  *)
(* call: for an empty name nothing; otherwise the value of the key found in  *)
(* the domain-name map is copied (mval gives the 32 bytes of the value of a  *)
(* key that is in the map, mfound whether it is) and its flag set; the       *)
(* wildcard name is looked up only if there is no exact match and no exact   *)
(* match was there before, and if the name has a dot. Bit 5 of the first     *)
(* word (server_name_used) is set if a match was found or was there.         *)
(* ------------------------------------------------------------------------- *)

(* the name has no dot: no wildcard name is looked up *)

let S2N_CHV2_NODOT = new_definition
 `S2N_CHV2_NODOT (key:byte list) <=>
    s2n_stc_index (word 46) key = LENGTH key`;;

let S2N_CHV2_FNMC_WIN = new_definition
 `S2N_CHV2_FNMC_WIN (sn:byte list) (mfound:byte list->bool)
    (mval:byte list->byte list) (win0:num) : num =
    let key = s2n_fnmc_key_gcc13_O2 sn in
    let wk = s2n_cwh_wildcard_gcc13_O2 key in
    let win1 = (if mfound key
                then s2n_prch_splice_gcc13_O2 win0 0 66
                      [(0,32,num_of_bytelist (mval key)); (64,1,1)]
                else win0) in
    if HD sn = word 0 then win0
    else if mfound key \/ ~(s2n_elp_bytes_gcc13_O2 win0 64 1 = 0) then win1
    else if S2N_CHV2_NODOT key then win1
    else if mfound wk
         then s2n_prch_splice_gcc13_O2 win1 0 66
               [(32,32,num_of_bytelist (mval wk)); (65,1,1)]
         else win1`;;

let S2N_CHV2_FNMC_W0 = new_definition
 `S2N_CHV2_FNMC_W0 (sn:byte list) (mfound:byte list->bool) (w0:int32)
    (win0:num) : int32 =
    let key = s2n_fnmc_key_gcc13_O2 sn in
    let wk = s2n_cwh_wildcard_gcc13_O2 key in
    if HD sn = word 0 then w0
    else if mfound key \/ ~(s2n_elp_bytes_gcc13_O2 win0 64 1 = 0)
         then word_or w0 (word 32)
    else if S2N_CHV2_NODOT key then w0
    else if mfound wk \/ ~(s2n_elp_bytes_gcc13_O2 win0 65 1 = 0)
         then word_or w0 (word 32)
    else w0`;;


let
S2N_CONN_FIND_NAME_MATCHING_CERTS_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sn w0 e0 wc0 config map pc returnaddress stackpointer tga mmf slf
   tlf tl tt tlsb ea el ev (cap:num) (tbl:int64) (keys:num->byte list)
   (kp:num->int64) (mvr:int64#num->num) mfound mdata mval mcf nwf dif mdf duf
   szf fnf xff fcf mds (H:num->byte list->byte list) ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) m win0.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     s2n_alpns_strlen_contract slf ea el ev /\
     s2n_bctl_tolower_loc_contract tlf ea el ev tl tt /\
     s2n_fcm_lookup_regs_contract_gcc13_O2 pc 4096 tga mcf nwf dif mdf duf szf
       fnf xff fcf mds H ka kl mdr ko tlsb ea el ev /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     (!k. mfound k
          ==> LENGTH(mval k) = 32 /\
              nonoverlapping (mdata k,32)
                             (word_add conn (word s2n_fnmc_exact),64)) /\
     (?i. i < 256 /\ EL i sn = word 0) /\
     word(s2n_elp_bytes_gcc13_O2 win0 64 1):byte = e0 /\
     word(s2n_elp_bytes_gcc13_O2 win0 65 1):byte = wc0 /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 4880),4880) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4880)) [word
     pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; word(pc +
     got_tls_get_addr),8; word(pc + got_memmove),8; word(pc + got_strlen),8;
     word(pc + got_ctype_tolower_loc),8; word(pc +
     data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el; ka,kl;
     conn,s2n_connection_size; config,s2n_config_size] /\ ALL (nonoverlapping
     (word_sub stackpointer (word 4880),4880)) (s2n_map_pieces_gcc13_O2 map cap
     tbl keys kp mdata mval) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word(pc
     + libs2n_data),libs2n_data_size; word(pc + got_tls_get_addr),8; word(pc +
     got_memmove),8; word(pc + got_strlen),8; word(pc +
     got_ctype_tolower_loc),8; word(pc + data_s_s2n_stack_traces_enabled),1;
     ea,el; ka,kl; conn,s2n_connection_size; config,s2n_config_size] /\ ALL
     (nonoverlapping (tlsb,libs2n_tls_size)) (s2n_map_pieces_gcc13_O2 map cap
     tbl keys kp mdata mval) /\
     ALL (nonoverlapping (ka,kl)) [word pc,libs2n_size; word(pc +
     libs2n_data),libs2n_data_size; word(pc + got_tls_get_addr),8; word(pc +
     got_memmove),8; word(pc + got_strlen),8; word(pc +
     got_ctype_tolower_loc),8; word(pc + data_s_s2n_stack_traces_enabled),1;
     ea,el; conn,s2n_connection_size; config,s2n_config_size] /\ ALL
     (nonoverlapping (ka,kl)) (s2n_map_pieces_gcc13_O2 map cap tbl keys kp
     mdata mval) /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word pc,libs2n_size;
     word(pc + libs2n_data),libs2n_data_size; word(pc + got_tls_get_addr),8;
     word(pc + got_memmove),8; word(pc + got_strlen),8; word(pc +
     got_ctype_tolower_loc),8; word(pc + data_s_s2n_stack_traces_enabled),1;
     ea,el] /\ ALL (nonoverlapping (conn,s2n_connection_size))
     (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_conn_find_name_matching_certs) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__server_name),256)) s = sn /\
               read (memory :> bytes32 conn) s = w0 /\
               read (memory :> bytes(word_add conn
                      (word s2n_fnmc_exact),66)) s = win0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               read (memory :> bytes64(word_add config
                      (word s2n_config__domain_name_to_cert_map))) s = map /\
               s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_strlen))) s = slf /\
               read (memory :> bytes64(word(pc + got_ctype_tolower_loc))) s =
               tlf /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if HD sn = word 0
                then read X0 s = word 0
                else read X0 s = word 0xffffffff \/ read X0 s = word 0) /\
               (read X0 s = word 0
                ==> read (memory :> bytes(word_add conn
                           (word s2n_fnmc_exact),66)) s =
                    S2N_CHV2_FNMC_WIN sn mfound mval win0 /\
                    read (memory :> bytes32 conn) s =
                    S2N_CHV2_FNMC_W0 sn mfound w0 win0) /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    evp_md_ctx_frame mdr ko m (word 0) m')
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),
                                      4880)] ,,
           (if HD sn = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),
                                            4880)]
            else MAYCHANGE [memory :> bytes(conn,4);
                            memory :> bytes(word_add conn
                                             (word s2n_fnmc_exact),66);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(ka,kl)]))`;;

let S2N_CONN_FIND_NAME_MATCHING_CERTS_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
S2N_CONN_FIND_NAME_MATCHING_CERTS_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
