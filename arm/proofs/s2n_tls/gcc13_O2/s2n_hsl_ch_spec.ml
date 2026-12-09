(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The statement of the lift of the handler of the ClientHello,              *)
(* s2n_establish_session (message type 1 of the state machine), to the       *)
(* contract s2n_hs_recv_contract_rep of s2n_hsl_defs.ml (TO BE PROVED: the   *)
(* statement is assumed; the lemma has the shape of the lemmas of            *)
(* s2n_contracts_discharged_hsfin.ml and the plan of its proof is in the     *)
(* report of its author). It is the last of the receive handlers to be       *)
(* lifted (the lifts of the change_cipher_spec records and of the Finished   *)
(* messages are those of the file named).                                    *)
(*                                                                           *)
(* WHAT THE LEMMA SAYS, in words: for every environment of the top-level     *)
(* statement (the library contracts, the allocator and AWS-LC's region, the  *)
(* callbacks of the transport) and every state of a server connection in     *)
(* which the invariant of the pending ClientHello holds                      *)
(* (s2n_srv_inv_pend_in) and the abstract machine expects the ClientHello, a *)
(* call of s2n_establish_session returns with the new heap and either fails  *)
(* (-1) or returns 0 with the invariant of a connection that has received    *)
(* the ClientHello (s2n_srv_inv_send_in): the suite, the group and the key   *)
(* share, the signature scheme and the certificate that the code chose are   *)
(* those that the abstract machine can choose (the bridge of the files       *)
(* s2n_ch_bridge_*.ml), the new handshake type and state, the stored         *)
(* message. A ClientHello that is in an exit class of the machine            *)
(* (tls_exit_msg) is excluded by the antecedent of the contract. The frame   *)
(* is that of the contract: the window of the stack, the thread-local block, *)
(* AWS-LC's region, the regions of the allocator.                            *)
(*                                                                           *)
(* THE NUMERIC ANTECEDENT: 1360 <= n and 65888 <= sk + n. The               *)
(* window of the contract is the sk + n bytes below the stack pointer at the *)
(* entry. The function uses 32 bytes of stack for its frame,                 *)
(* s2n_client_hello_recv 32 and s2n_process_client_hello 64, and the         *)
(* callbacks of the extensions 65536 below that: N = 65856 below the entry   *)
(* of s2n_client_hello_recv, so 65888 <= sk + n (the window of               *)
(* s2n_client_hello_recv_gen_spec.ml); the allocator is called by            *)
(* s2n_parse_client_hello at the depth 32 + 32 + 1296 (its frame 944 and 352 *)
(* for its callees), and its own window of sk bytes is below that: 1360 <=   *)
(* n. The bound sk of the stack that the library functions use is a          *)
(* parameter of the environment (sk <= s2n_skmax = 24576), and the contracts *)
(* that the chain takes at a window of its own come from the small class of  *)
(* the environment, s2n_lib_small, at the window s2n_skw = 3072 whatever sk  *)
(* is (H-SK in toplevel_env.ml): the statement of the key share callback     *)
(* (s2n_client_key_share_recv_gen_spec.ml) takes the contracts of AWS-LC and *)
(* of the allocator at that window, and the lookup in the domain-name map    *)
(* (s2n_fcm_lookup_regs_contract_gcc13_O2, the window 4096) takes the        *)
(* digest functions at a window with sk + 352 <= 4096. The chain itself      *)
(* needs sk + 1296 <= 65824 (the window of s2n_client_hello_recv). The       *)
(* bundles of s2n_drv_hyps_{mp,rio,impl} state the conjunct for the          *)
(* ClientHello with the antecedent above, as for the other handlers          *)
(* (n = 130624 there).                                                       *)
(*                                                                           *)
(* THE FOOT ft_ch is trivial, (\sp h g body s. T). The foot of the other     *)
(* receive handlers is the blindness of the rest of the invariant            *)
(* (s2n_hsl_rest) to the regions that the handler writes. For this handler   *)
(* that blindness is false: the chain writes fields that parts of the rest   *)
(* read (the early data state at 4120 in s2n_int_misc, which is 0 before the *)
(* first hello and 2 after it; the state machine, the handshake type and the *)
(* protocol version in s2n_srv_fields_in; the required hash algorithms in    *)
(* s2n_int_hashes; the session id, the stored hello, the choices and the key *)
(* exchange state in s2n_int_sid, _ch, _choice and _kex; the owned blocks in *)
(* s2n_int_heap), so that a state that agrees with the entry outside the     *)
(* regions written need not satisfy the rest. The parts that the chain keeps *)
(* are shown to hold at the end by lemmas of their own from the list         *)
(* S2N_CHV2_TOUCHED_LIST below; every fact that the chain needs and that the *)
(* invariant does not give is a gap of the invariant, not of the foot (the   *)
(* list of the gaps is in the plan).                                         *)
(*                                                                           *)
(* WHERE THE PROOF COMES FROM. The hypotheses of the lemma are the three     *)
(* assumed theorems of s2n_establish_session_gen_spec.ml (the handler,       *)
(* relative to a contract for s2n_client_hello_recv),                        *)
(* s2n_client_hello_recv_gen_spec.ml and                                     *)
(* s2n_process_client_hello_gen_spec.ml (the chain, for any allocator model  *)
(* with the connection apart from its regions), with the statements of       *)
(* s2n_conn_find_name_matching_certs_keep_spec.ml,                           *)
(* s2n_parse_client_hello_keep_spec.ml and                                   *)
(* s2n_client_hello_parse_raw_keep_spec.ml (the strengthened callees), and   *)
(* the contracts of the callbacks of the extensions that the environment     *)
(* must meet (CONTRACT_AUDIT.md).                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let () = ignore(layout "s2n_establish_session");;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection that the chain of the handler may change, as  *)
(* (offset,length) pieces: the union of what the statements of the three     *)
(* functions allow, that is the complement of the bytes that they keep:      *)
(* s2n_parse_client_hello (the session id and its length with the client     *)
(* protocol version, the read cursor of handshake.io, the struct             *)
(* client_hello), the receive callbacks of the extensions and their missing  *)
(* handlers (the complement of S2N_CHV2_KEEPS_LIST), s2n_process_client_     *)
(* hello (the first word, the versions, the curve slots, the choice of the   *)
(* cipher suite, which stores the group of the key exchange at 904, the      *)
(* signature scheme and the certificate chosen, the matches of the server    *)
(* name) and s2n_establish_session (the required hash algorithms, the        *)
(* handshake type, the flags byte, the state machine, the early data state   *)
(* and its async state). 2033 bytes. It is a list of the statements, not of  *)
(* the scope: the bytes 162 and 163 are only written if the policy does not  *)
(* support TLS 1.3 and the bytes 2048 to 2055 only if early data was         *)
(* requested, which the scope excludes. Every byte that changes between the  *)
(* entry and the exit of s2n_establish_session in 62 states of the           *)
(* regression is in it. The foot of the lemma below does not use it; the     *)
(* lemma of the plan (D4) that the connection outside the list is that of    *)
(* the entry state does.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_TOUCHED_LIST = new_definition
 `S2N_CHV2_TOUCHED_LIST : (num#num)list =
    [(0,4); (83,6); (128,36); (600,8); (616,64); (752,8); (768,144);
     (1008,12); (1156,257); (1416,90); (1586,2); (1600,4); (1857,1);
     (1896,4); (1920,9); (2028,4); (2048,9); (2060,6); (2088,1); (2128,516);
     (2672,4); (2752,840); (4120,4)]`;;

let S2N_CHV2_TOUCHED = new_definition
 `S2N_CHV2_TOUCHED (conn:int64) : (int64#num)list =
    MAP (\(k,l). (word_add conn (word k),l)) S2N_CHV2_TOUCHED_LIST`;;

(* the lemma: the contract of s2n_establish_session (message type 1)        *)

let S2N_HSL_CH_RECV_CONTRACT_STMT =
 `!(n:num) (cbw:num) (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
   (sk:num) (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
   (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
   (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
   (sctx:int64) (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
   (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
   (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
   (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
   (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
   (dh:tls_dhf) (ptv:num->byte list->bool)
   (kct:num->byte list->num->byte list) (kss:num->byte list->num->byte list)
   (pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
   (mpc:num->int64->int64) (ksz:num->int32) (sko:num->N)
   (SIGN:evp_sign_ctx->byte list->num->byte list) (dps:num->int32#int32)
   (xv:num->int64->x509_obj option) (xo:num->X) (dhv:num->int64->bool)
   (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64) (tt:int64) (P:tls_prims)
   (cfg:tls_cfg).
     1360 <= n /\ 65888 <= sk + n
     ==> s2n_hs_recv_contract_rep s2n_establish_session
         (word 1)
         n cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol
         eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions
         align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
         aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
         dps xv xo dhv dho rko ro tl tt P cfg
         (\sp h g body s. T)`;;

let S2N_HSL_CH_RECV_CONTRACT =
  assume_spec S2N_HSL_CH_RECV_CONTRACT_STMT;;
