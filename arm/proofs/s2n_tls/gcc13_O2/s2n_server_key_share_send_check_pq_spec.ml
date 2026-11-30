(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_key_share_send_check_pq(conn) in the image: the check, by the  *)
(* server before it sends the key_share entry of its ServerHello for a KEM   *)
(* group (RFC 8446, 4.2.8), that the struct s2n_connection at conn has what  *)
(* that entry needs: the KEM group skg chosen for the server                 *)
(* (kex_params.server_kem_group_params.kem_group) with its KEM skem          *)
(* (kem_params.kem of the same parameters), and the client's share for the   *)
(* same group (the group ckg of kex_params.client_kem_group_params and the   *)
(* KEM ckem and public key, with data cpkdata and 32-bit size cpksz, of its  *)
(* kem_params).                                                              *)
(*                                                                           *)
(* For a NULL conn, skg or skem the error S2N_ERR_NULL is reported (the code *)
(* first checks that post-quantum key exchange is enabled, which             *)
(* s2n_pq_is_enabled always says in this build). Then the KEM preferences of *)
(* the connection's security policy are obtained with                        *)
(* s2n_connection_get_kem_preferences (as in its statement, with config,     *)
(* override, cpolicy and prefs; its errors are those of the result -1        *)
(* below), and s2n_kem_preferences_includes_tls13_kem_group checks that they *)
(* include the 16-bit IANA identifier iana of skg (at s2n_kem_group__iana_id *)
(* of the struct s2n_kem_group): as in its statement, with the cnt groups of *)
(* prefs at groups, the group j at g j and its identifier ids j; if not, the *)
(* error S2N_ERR_KEM_UNSUPPORTED_PARAMS is reported. Then the error          *)
(* S2N_ERR_BAD_KEY_SHARE is reported if ckg is not skg, ckem is not the KEM  *)
(* kgkem of skg (at s2n_kem_group__kem), cpksz is not the 16-bit public key  *)
(* length pklen of ckem (at s2n_kem__public_key_length) or cpkdata is NULL.  *)
(* The result is 0 if all the checks pass and -1 after an error.             *)
(*                                                                           *)
(* The function writes no memory but the stack and s2n-tls's thread-local    *)
(* variables: it uses 48 bytes of stack for its frame and 16 more for its    *)
(* callee, which the connection, the configuration, the policy, the KEM      *)
(* preferences and the data it reads (the groups, their identifiers and the  *)
(* KEM's length) must not overlap, nor the thread-local block, and which     *)
(* must not contain the address 0 (the address of the callee's output in the *)
(* frame is then not NULL).                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pq_is_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_kem_preferences_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_preferences_includes_tls13_kem_group_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Short names for the fields of the KEM group parameters of the server and  *)
(* of the client in the connection.                                          *)
(* ------------------------------------------------------------------------- *)

install_layout
 ["s2n_kss_pq_skg",
  layout "s2n_connection__kex_params__server_kem_group_params__kem_group";
  "s2n_kss_pq_skem",
  layout("s2n_connection__kex_params__server_kem_group_params__kem_params" ^
         "__kem");
  "s2n_kss_pq_ckg",
  layout "s2n_connection__kex_params__client_kem_group_params__kem_group";
  "s2n_kss_pq_ckem",
  layout("s2n_connection__kex_params__client_kem_group_params__kem_params" ^
         "__kem");
  "s2n_kss_pq_cpkdata",
  layout("s2n_connection__kex_params__client_kem_group_params__kem_params" ^
         "__public_key__data");
  "s2n_kss_pq_cpksz",
  layout("s2n_connection__kex_params__client_kem_group_params__kem_params" ^
         "__public_key__size")];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_key_share_send_check_pq"; "s2n_pq_is_enabled";
   "s2n_connection_get_kem_preferences";
   "s2n_kem_preferences_includes_tls13_kem_group"; "s2n_connection__config";
   "s2n_connection__security_policy_override"; "s2n_config__security_policy";
   "s2n_security_policy__kem_preferences";
   "s2n_kem_preferences__tls13_kem_group_count";
   "s2n_kem_preferences__tls13_kem_groups"; "s2n_kem_group__iana_id";
   "s2n_kem_group__kem"; "s2n_kem__public_key_length"; "s2n_connection_size";
   "s2n_config_size"; "s2n_security_policy_size"; "s2n_kem_group_size";
   "S2N_ERR_NULL"; "S2N_ERR_INVALID_KEM_PREFERENCES";
   "S2N_ERR_KEM_UNSUPPORTED_PARAMS"; "S2N_ERR_BAD_KEY_SHARE"];;

let () = assert (layout "s2n_kss_pq_skg" = 664 &&
                 layout "s2n_kss_pq_skem" = 672 &&
                 layout "s2n_kss_pq_ckg" = 768 &&
                 layout "s2n_kss_pq_ckem" = 776 &&
                 layout "s2n_kss_pq_cpkdata" = 784 &&
                 layout "s2n_kss_pq_cpksz" = 792 &&
                 layout "s2n_kem_group__iana_id" = 8 &&
                 layout "s2n_kem_group__kem" = 24 &&
                 layout "s2n_kem_preferences__tls13_kem_group_count" = 16 &&
                 layout "s2n_kem_preferences__tls13_kem_groups" = 24);;

let S2N_SERVER_KEY_SHARE_SEND_CHECK_PQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn skg skem config override cpolicy prefs cnt groups g ids iana kgkem
   ckg ckem pklen cpkdata cpksz pc returnaddress stackpointer tga tlsb ea el
   ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
              [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size] /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                              (word_sub stackpointer (word 64),64) /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> nonoverlapping
                     ((if override = word 0 then cpolicy else override),
                      s2n_security_policy_size)
                     (word_sub stackpointer (word 64),64))) /\
          (~(skg = word 0)
           ==> ALL (nonoverlapping (skg,s2n_kem_group_size))
                [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size]) /\
          ALL (nonoverlapping
                (word_add ckem (word s2n_kem__public_key_length),2))
              [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size] /\
          (~(prefs = word 0)
           ==> ALL (nonoverlapping (prefs,32))
                [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size] /\
               (!j. j < val(cnt:byte)
                    ==> ALL (nonoverlapping
                              (word_add groups (word(8 * j)),8))
                         [word_sub stackpointer (word 64),64;
                          tlsb,libs2n_tls_size] /\
                        ALL (nonoverlapping
                              (word_add (g j) (word s2n_kem_group__iana_id),
                               2))
                         [word_sub stackpointer (word 64),64;
                          tlsb,libs2n_tls_size])))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_key_share_send_check_pq) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_kss_pq_skg))) s = skg /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_pq_skem))) s = skem /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__security_policy_override)))
                         s = override /\
                    (~(config = word 0)
                     ==> read (memory :> bytes64(word_add config
                                (word s2n_config__security_policy))) s =
                         cpolicy /\
                         (~(override = word 0 /\ cpolicy = word 0)
                          ==> read (memory :> bytes64(word_add
                                     (if override = word 0 then cpolicy
                                      else override)
                                     (word
                                      s2n_security_policy__kem_preferences)))
                                    s = prefs)) /\
                    (~(skg = word 0)
                     ==> read (memory :> bytes16(word_add skg
                                (word s2n_kem_group__iana_id))) s = iana /\
                         read (memory :> bytes64(word_add skg
                                (word s2n_kem_group__kem))) s = kgkem) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_pq_ckg))) s = ckg /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_pq_ckem))) s = ckem /\
                    read (memory :> bytes16(word_add ckem
                           (word s2n_kem__public_key_length))) s = pklen /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_pq_cpkdata))) s = cpkdata /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_kss_pq_cpksz))) s = cpksz) /\
               (~(prefs = word 0)
                ==> read (memory :> bytes8(word_add prefs
                       (word s2n_kem_preferences__tls13_kem_group_count))) s =
                    cnt /\
                    read (memory :> bytes64(word_add prefs
                       (word s2n_kem_preferences__tls13_kem_groups))) s =
                    groups /\
                    (!j. j < val cnt
                         ==> read (memory :> bytes64
                                    (word_add groups (word(8 * j)))) s =
                             g j /\
                             read (memory :> bytes16(word_add (g j)
                                    (word s2n_kem_group__iana_id))) s =
                             ids j)) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ skg = word 0 \/ skem = word 0 \/
                   config = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if override = word 0 /\ cpolicy = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_KEM_PREFERENCES
                else if prefs = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(?j. j < val cnt /\ ids j = (iana:int16)) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_KEM_UNSUPPORTED_PARAMS
                else if ~(ckg = skg) \/ ~(ckem = kgkem) \/
                        ~(cpksz = word_zx pklen) \/ cpkdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_KEY_SHARE
                else read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SERVER_KEY_SHARE_SEND_CHECK_PQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_KEY_SHARE_SEND_CHECK_PQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
