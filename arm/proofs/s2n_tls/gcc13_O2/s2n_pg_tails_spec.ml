(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The tails of the proof of s2n_process_client_hello_gen_spec.ml: the       *)
(* interface between the three parts of that proof (the skeleton).           *)
(*                                                                           *)
(* The proof goes backwards through the code, as that of                     *)
(* s2n_process_client_hello_proof.ml. A tail T_X is the theorem of the code  *)
(* from a label L_X, at which paths meet, to the return of the function,     *)
(* for the state at L_X that its precondition describes: the memory facts    *)
(* that the code from L_X on reads (as in the committed tails: facts of the  *)
(* form read (memory :> bytesN a) s = v for ghosts v, so that the            *)
(* simulation can use them), the pure facts about the ghosts, a              *)
(* postcondition that is what the statement of the function says from that   *)
(* label on, and a frame that is that of the code from L_X on. The label     *)
(* of each tail, the call it makes, and the group that proves it:            *)
(*                                                                           *)
(*   A2  0x51828  s2n_select_certs_for_server_auth            group C        *)
(*   A1  0x5181c  s2n_signature_algorithm_select              group C        *)
(*   B   0x51794  the test of the chosen PSK                  group C        *)
(*   C   0x5177c  s2n_is_hello_retry_handshake, the check of  group C        *)
(*                the suite of the second ClientHello                        *)
(*   D   0x5175c  s2n_set_cipher_as_tls_server                group B        *)
(*   E   0x51738  s2n_ensure_memmove_trace (the IANA value)   group B        *)
(*   F   0x5172c  s2n_conn_find_name_matching_certs           group B        *)
(*   G   0x51704  the minimum version, s2n_connection_is_quic_enabled        *)
(*                and G' (G with the pieces of the connection) group B       *)
(*   H   0x516e4  the actual version, s2n_extensions_server_key_share_select *)
(*                                                            group B        *)
(*   I   0x516cc  the store of the curve and the call of      group A        *)
(*                s2n_extension_list_process (its gen theorem)               *)
(*   P3  0x516a4  the ECC preferences and the curve           group A        *)
(*   P1  0x51640  the entry (the statement of the function)   group A        *)
(*                                                                           *)
(* What each tail fixes. T_E to T_A2 are the committed tails of the same     *)
(* names with the ghosts that the function changes at F renamed (fex6, fwc6, *)
(* fem6, fwm6 and flg6 for the match pointers, the two match flags and the   *)
(* first word of the connection after the call of F), and the pure facts of  *)
(* the committed tails stated for one window of the stack, the 65760 bytes   *)
(* below the frame, and for the frame with it (65824 bytes): the callees     *)
(* need sub-windows of these, which NONOVERLAPPING_TAC derives from them.    *)
(* T_F calls the keeping statement of s2n_conn_find_name_matching_certs      *)
(* (the server name may be non-empty): the 66 bytes at conn + 1440 are the   *)
(* number win0, and win2 = S2N_CHV2_FNMC_WIN sn mfound mval win0 after the   *)
(* call; its postcondition says that AWS-LC's region keeps the decoders ko   *)
(* and kv (the ghost mk is its contents before the call, ko mk = ko m): the  *)
(* lookup contract of the statement is that of the callee for the pair       *)
(* decoder (\m. (ko m,kv m)), so the keeping theorem is used at the type     *)
(* instance K := K # (int64 -> kex_obj option) (INST_TYPE), and the second   *)
(* conjunct of its evp_md_ctx_frame gives ko m1 = ko mk and kv m1 = kv mk    *)
(* for the contents m1 afterwards. T_G and                                   *)
(* T_H are those of the committed proof for an actual version above TLS 1.2  *)
(* (33 < val av0: the statement of the function gives val av0 = 34), with    *)
(* the same changes; T_G' adds the pieces S2N_CHV2_PIECES of the connection  *)
(* that the code keeps, as the committed T_G'. The postconditions of H, G,   *)
(* G' and F are the corresponding parts of the postcondition of the function *)
(* (its case tree after the extensions) and the keeping of AWS-LC's region;  *)
(* those of E to A2 the committed ones. The pure facts of H, G, F are the    *)
(* facts of the statement of the function that the code from there on needs  *)
(* with the equations of the ghosts (the ghost block of the postcondition,   *)
(* with win0 for the 66 bytes before the call of F): the proof of T_I        *)
(* derives them from the antecedent of the statement, the heap, and the     *)
(* reachable state (m',ccp) of the callbacks of the extensions.              *)
(*                                                                           *)
(* T_I and T_P3 are built from the statement of the function (the same       *)
(* variables, the same antecedent, the same frame): their precondition is    *)
(* that of the statement with the registers of the label, the saved          *)
(* registers and the policy pointer on the stack, and the connection with    *)
(* the version splice done (the number cci); the postcondition of T_P3 is    *)
(* that of the statement, that of T_I without the case of ECC preferences    *)
(* that are NULL. The heap facts (the model, the blocks, the decoder of      *)
(* AWS-LC's region) are carried by the proof of T_I over the tails H to A2   *)
(* with ENSURES_FRAME_INVARIANT: those tails have no heap atoms.             *)
(*                                                                           *)
(* In a proof of T_X, the next tail is used as an assumed theorem            *)
(* (S2N_PGG_TAIL_<Y> := assume_spec S2N_PGG_TAIL_<Y>_STMT below); the files  *)
(* that prove the tails rebind the names, and are loaded in the order of the *)
(* tails from the last.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_gen_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The tails A2 to H.                                                        *)
(* ------------------------------------------------------------------------- *)

(* tail A2 *)
let S2N_PGG_TAIL_A2_STMT =
 `!(conn:int64) (scheme:int64) (alg:int32) (ex:byte) (wc:byte) (em:num->int64)
 (wm:num->int64) (config:int64) (dc:num->int64) (pc:num) (returnaddress:int64)
 (stackpointer:int64) (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num)
 (x29_init:int64) (x19_init:int64) (x20_init:int64).
     aligned 4096 (word pc:int64) /\
     pc + 846976 <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     65760 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 65760),65760) /\
     nonoverlapping (word 0,1) (stackpointer,64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc + 1047856),8;
       word (pc + 1048104),8; word (pc + 1147304),1; ea,el] /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760))
       [conn,4280; config,552] /\
     ALL (nonoverlapping (stackpointer,64)) [conn,4280; config,552] /\
     (~(scheme = word 0) ==> nonoverlapping (word_sub stackpointer (word
       65760),65760) (word_add scheme (word 20),4) /\ ALL (nonoverlapping
       (word_add conn (word 1432),8)) [word pc,846976; word (pc + 1047856),8;
       word (pc + 1147304),1; word_sub stackpointer (word 65760),65760;
       tlsb,36; ea,el]) /\
     (~(scheme = word 0) ==> nonoverlapping (stackpointer,64) (word_add scheme
       (word 20),4) /\ ALL (nonoverlapping (word_add conn (word 1432),8)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1147304),1;
       stackpointer,64; tlsb,36; ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + 333864) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
                 x20_init /\
               read (memory :> bytes64 (word_add conn (word 1416))) s = scheme
                 /\
               read (memory :> bytes32 (word_add scheme (word 20))) s = alg /\
               read (memory :> bytes8 (word_add conn (word 1504))) s = ex /\
               read (memory :> bytes8 (word_add conn (word 1505))) s = wc /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add conn
                 (word (1440 + 8 * t)))) s = em t /\ read (memory :> bytes64
                 (word_add conn (word (1472 + 8 * t)))) s = wm t) /\
               read (memory :> bytes64 (word_add conn (word 8))) s = config /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add config
                 (word (24 + 8 * t)))) s = dc t) /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes64 (word (pc + 1048104))) s = word (pc +
                 1027256) /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read SP s = word_add stackpointer (word 64) /\
               read X30 s = returnaddress /\
               read X19 s = x19_init /\
               read X20 s = x20_init /\
               read X29 s = x29_init /\
               s2n_prch_sc_post_gcc13_O2 pc conn scheme alg ex wc em wm dc tlsb
                 s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
           X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes (word_sub
           stackpointer (word 64),64)] ,, (if scheme = word 0 \/ 4 <=
           s2n_scfsa_cert_type_gcc13_O2 pc scheme alg then MAYCHANGE [memory :>
           bytes (tlsb,36)] else if s2n_compatible_cert_gcc13_O2 ex wc (em
           (s2n_scfsa_cert_type_gcc13_O2 pc scheme alg)) (wm
           (s2n_scfsa_cert_type_gcc13_O2 pc scheme alg)) (dc
           (s2n_scfsa_cert_type_gcc13_O2 pc scheme alg)) = word 0 then
           MAYCHANGE [memory :> bytes (word_add conn (word 1432),8); memory :>
           bytes (tlsb,36)] else MAYCHANGE [memory :> bytes (word_add conn
           (word 1432),8)]))`;;

(* tail A1 *)
let S2N_PGG_TAIL_A1_STMT =
 `!(conn:int64) (sec:int64) (a_cs:int64) (mode:int32) (a_v:byte) (a_kex:int64)
 (a_auth:int32) (a_eph:byte) (a_cur:int64) (a_ptype:int32) (config:int64)
 (override:int64) (cpolicy:int64) (a_prefs:int64) (a_count:num) (a_sarr:int64)
 (a_sch:num->int64) (a_iana:num->int16) (a_hash:num->int32) (a_alg:num->int32)
 (a_minv:num->byte) (a_maxv:num->byte) (a_lnid:num->int16) (a_curve:num->int64)
 (a_cnid:num->int32) (a_cflags:byte) (fflags:byte) (fex6:byte) (fwc6:byte)
 (fem6:num->int64) (fwm6:num->int64) (dc:num->int64) (a_pk:num->int64)
 (a_ch:num->int64) (a_hd:num->int64) (a_hpt:num->int32) (a_hnid:num->int32)
 (a_ss:(int16)list) (a_ok:num->bool) (pc:num) (returnaddress:int64)
 (stackpointer:int64) (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num)
 (x29_init:int64) (x19_init:int64) (x20_init:int64).
     aligned 4096 (word pc:int64) /\
     pc + 846976 <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     (forall i. a_ok i <=> s2n_sig_scheme_ok_gcc13_O2 a_v (bit 2 a_cflags \/
       ~(config = word 0) /\ bit 1 fflags) mode a_auth a_kex a_eph (\t.
       s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t)) a_pk
       a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv i) (a_maxv i) (a_hash i) (a_alg
       i) (a_lnid i) (a_cnid i)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(sec = word 0)
       ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\ (~(a_cs = word 0) ==> ALL (nonoverlapping
       (a_cs,104)) [word_sub stackpointer (word 65760),65760; tlsb,36] /\
       (~(a_kex = word 0) ==> ALL (nonoverlapping (a_kex,1)) [word_sub
       stackpointer (word 65760),65760; tlsb,36]))) /\ (~(config = word 0) ==>
       ALL (nonoverlapping (config,552)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\ (~(override = word 0 /\ cpolicy = word 0) ==>
       ALL (nonoverlapping ((if override = word 0 then cpolicy else
       override),72)) [word_sub stackpointer (word 65760),65760; tlsb,36] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ ALL (nonoverlapping
       (a_sarr,8 * a_count)) [word_sub stackpointer (word 65760),65760;
       tlsb,36] /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==> ALL
       (nonoverlapping (a_sch i,56)) [word_sub stackpointer (word 65760),65760;
       tlsb,36] /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4))
       [word_sub stackpointer (word 65760),65760; tlsb,36]))))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(a_ch t = word
       0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word 65760),65760;
       tlsb,36]))) /\
     65760 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     ~(conn = word 0) /\
     ~(sec = word 0) /\
     ~(a_cs = word 0) /\
     ~(config = word 0) /\
     ~(mode = word 1) /\
     ~(a_kex = word (pc + 1030584)) /\
     val conn + 4280 <= 2 EXP 64 /\
     pc + 1016080 + 205832 <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36] /\
     ALL (nonoverlapping (conn,4280)) [word (pc + 1016080),205832; ea,el;
       config,552] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 65760),65760) /\
     nonoverlapping (word 0,1) (stackpointer,64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word (pc + 1047856),8; word (pc +
       1048104),8; word (pc + 1147304),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + 333852) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
                 x20_init /\
               (~(conn = word 0) ==> read (memory :> bytes64 (word_add conn
                 (word 176))) s = sec /\ read (memory :> bytes32 (word_add conn
                 (word 92))) s = mode /\ read (memory :> bytes8 (word_add conn
                 (word 163))) s = a_v /\ read (memory :> bytes64 (word_add conn
                 (word 1416))) s = a_cur /\ read (memory :> bytes32 (word_add
                 conn (word 1152))) s = a_ptype /\ read (memory :> bytes64
                 (word_add conn (word 8))) s = config /\ read (memory :>
                 bytes64 (word_add conn (word 16))) s = override /\ read
                 (memory :> bytes8 conn) s = a_cflags /\ read (memory :> bytes8
                 (word_add conn (word 1504))) s = fex6 /\ read (memory :>
                 bytes8 (word_add conn (word 1505))) s = fwc6 /\ (forall t. t <
                 4 ==> read (memory :> bytes64 (word_add conn (word (1440 + 8 *
                 t)))) s = fem6 t /\ read (memory :> bytes64 (word_add conn
                 (word (1472 + 8 * t)))) s = fwm6 t) /\
                 s2n_sig_scheme_list_gcc13_O2 (word_add conn (word 1156)) a_ss
                 s /\ (~(sec = word 0) ==> read (memory :> bytes64 sec) s =
                 a_cs /\ (~(a_cs = word 0) ==> read (memory :> bytes64
                 (word_add a_cs (word 32))) s = a_kex /\ read (memory :>
                 bytes32 (word_add a_cs (word 40))) s = a_auth /\ (~(a_kex =
                 word 0) ==> read (memory :> bytes8 a_kex) s = a_eph))) /\
                 (~(config = word 0) ==> read (memory :> bytes64 (word_add
                 config (word 96))) s = cpolicy /\ read (memory :> bytes8
                 config) s = fflags /\ (forall t. t < 4 ==> read (memory :>
                 bytes64 (word_add config (word (24 + 8 * t)))) s = dc t) /\
                 (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
                 bytes64 (word_add (if override = word 0 then cpolicy else
                 override) (word 24))) s = a_prefs /\ (~(a_prefs = word 0) ==>
                 read (memory :> bytes8 a_prefs) s = word a_count /\ read
                 (memory :> bytes64 (word_add a_prefs (word 8))) s = a_sarr /\
                 (forall i. i < a_count ==> read (memory :> bytes64 (word_add
                 a_sarr (word (8 * i)))) s = a_sch i /\ (~(a_sch i = word 0)
                 ==> read (memory :> bytes16 (a_sch i)) s = a_iana i /\ read
                 (memory :> bytes32 (word_add (a_sch i) (word 16))) s = a_hash
                 i /\ read (memory :> bytes32 (word_add (a_sch i) (word 20))) s
                 = a_alg i /\ read (memory :> bytes8 (word_add (a_sch i) (word
                 24))) s = a_minv i /\ read (memory :> bytes8 (word_add (a_sch
                 i) (word 25))) s = a_maxv i /\ read (memory :> bytes16
                 (word_add (a_sch i) (word 26))) s = a_lnid i /\ read (memory
                 :> bytes64 (word_add (a_sch i) (word 32))) s = a_curve i /\
                 read (memory :> bytes32 (word_add (a_curve i) (word 4))) s =
                 a_cnid i)))))) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t))) s = a_ch t /\ read (memory :> bytes64 (word_add
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t)) (word 8))) s = a_pk t /\ (~(a_ch t = word 0) ==> read
                 (memory :> bytes64 (word_add (a_ch t) (word 8))) s = a_hd t /\
                 (~(a_hd t = word 0) ==> read (memory :> bytes32 (a_hd t)) s =
                 a_hpt t /\ read (memory :> bytes32 (word_add (a_hd t) (word
                 64))) s = a_hnid t))) /\
               read (memory :> bytes64 (word (pc + 1048568))) s = word (pc +
                 1030584) /\
               read (memory :> bytes64 (word (pc + 1048104))) s = word (pc +
                 1027256) /\
               read (memory :> bytes64 (word (pc + 1048464))) s = word (pc +
                 1027200) /\
               read (memory :> bytes64 (word (pc + 1048280))) s = word (pc +
                 1026864) /\
               read (memory :> bytes64 (word (pc + 1048184))) s = word (pc +
                 1027144) /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read SP s = word_add stackpointer (word 64) /\
               read X30 s = returnaddress /\
               read X19 s = x19_init /\
               read X20 s = x20_init /\
               read X29 s = x29_init /\
               (if ~(s2n_prch_sa_err_gcc13_O2 pc a_v mode a_ptype config
                 override cpolicy a_prefs a_count a_iana a_ok a_ss = NONE) then
                 read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word (s2n_prch_code_gcc13_O2
                 (s2n_prch_sa_err_gcc13_O2 pc a_v mode a_ptype config override
                 cpolicy a_prefs a_count a_iana a_ok a_ss)) else
                 s2n_prch_sa_stored_gcc13_O2 pc a_v a_auth mode a_ptype a_count
                 a_sch a_iana a_ok a_ss (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read
                 (memory :> bytes64 (word_add conn (word 1416))) s) (read
                 (memory :> bytes32 (word_add (read (memory :> bytes64
                 (word_add conn (word 1416))) s) (word 20))) s) fex6 fwc6 fem6
                 fwm6 dc tlsb s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
           X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes (word_sub
           stackpointer (word 208),208); memory :> bytes (word_add conn (word
           1416),24); memory :> bytes (tlsb,36)])`;;

(* tail B *)
let S2N_PGG_TAIL_B_STMT =
 `!(conn:int64) (sec:int64) (a_cs:int64) (mode:int32) (a_v:byte) (a_kex:int64)
 (a_auth:int32) (a_eph:byte) (a_cur:int64) (a_ptype:int32) (config:int64)
 (override:int64) (cpolicy:int64) (a_prefs:int64) (a_count:num) (a_sarr:int64)
 (a_sch:num->int64) (a_iana:num->int16) (a_hash:num->int32) (a_alg:num->int32)
 (a_minv:num->byte) (a_maxv:num->byte) (a_lnid:num->int16) (a_curve:num->int64)
 (a_cnid:num->int32) (a_cflags:byte) (fflags:byte) (fex6:byte) (fwc6:byte)
 (fem6:num->int64) (fwm6:num->int64) (dc:num->int64) (a_pk:num->int64)
 (a_ch:num->int64) (a_hd:num->int64) (a_hpt:num->int32) (a_hnid:num->int32)
 (a_ss:(int16)list) (a_ok:num->bool) (pc:num) (returnaddress:int64)
 (stackpointer:int64) (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num)
 (x29_init:int64) (x19_init:int64) (x20_init:int64) (psk:int64).
     aligned 4096 (word pc:int64) /\
     pc + 846976 <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     (forall i. a_ok i <=> s2n_sig_scheme_ok_gcc13_O2 a_v (bit 2 a_cflags \/
       ~(config = word 0) /\ bit 1 fflags) mode a_auth a_kex a_eph (\t.
       s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t)) a_pk
       a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv i) (a_maxv i) (a_hash i) (a_alg
       i) (a_lnid i) (a_cnid i)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(sec = word 0)
       ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\ (~(a_cs = word 0) ==> ALL (nonoverlapping
       (a_cs,104)) [word_sub stackpointer (word 65760),65760; tlsb,36] /\
       (~(a_kex = word 0) ==> ALL (nonoverlapping (a_kex,1)) [word_sub
       stackpointer (word 65760),65760; tlsb,36]))) /\ (~(config = word 0) ==>
       ALL (nonoverlapping (config,552)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\ (~(override = word 0 /\ cpolicy = word 0) ==>
       ALL (nonoverlapping ((if override = word 0 then cpolicy else
       override),72)) [word_sub stackpointer (word 65760),65760; tlsb,36] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ ALL (nonoverlapping
       (a_sarr,8 * a_count)) [word_sub stackpointer (word 65760),65760;
       tlsb,36] /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==> ALL
       (nonoverlapping (a_sch i,56)) [word_sub stackpointer (word 65760),65760;
       tlsb,36] /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4))
       [word_sub stackpointer (word 65760),65760; tlsb,36]))))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(a_ch t = word
       0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word 65760),65760;
       tlsb,36]))) /\
     65760 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     ~(conn = word 0) /\
     ~(sec = word 0) /\
     ~(a_cs = word 0) /\
     ~(config = word 0) /\
     ~(mode = word 1) /\
     ~(a_kex = word (pc + 1030584)) /\
     val conn + 4280 <= 2 EXP 64 /\
     pc + 1016080 + 205832 <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36] /\
     ALL (nonoverlapping (conn,4280)) [word (pc + 1016080),205832; ea,el;
       config,552] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 65760),65760) /\
     nonoverlapping (word 0,1) (stackpointer,64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word (pc + 1047856),8; word (pc +
       1048104),8; word (pc + 1147304),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + 333716) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
                 x20_init /\
               read (memory :> bytes64 (word_add conn (word 1592))) s = psk /\
               (~(conn = word 0) ==> read (memory :> bytes64 (word_add conn
                 (word 176))) s = sec /\ read (memory :> bytes32 (word_add conn
                 (word 92))) s = mode /\ read (memory :> bytes8 (word_add conn
                 (word 163))) s = a_v /\ read (memory :> bytes64 (word_add conn
                 (word 1416))) s = a_cur /\ read (memory :> bytes32 (word_add
                 conn (word 1152))) s = a_ptype /\ read (memory :> bytes64
                 (word_add conn (word 8))) s = config /\ read (memory :>
                 bytes64 (word_add conn (word 16))) s = override /\ read
                 (memory :> bytes8 conn) s = a_cflags /\ read (memory :> bytes8
                 (word_add conn (word 1504))) s = fex6 /\ read (memory :>
                 bytes8 (word_add conn (word 1505))) s = fwc6 /\ (forall t. t <
                 4 ==> read (memory :> bytes64 (word_add conn (word (1440 + 8 *
                 t)))) s = fem6 t /\ read (memory :> bytes64 (word_add conn
                 (word (1472 + 8 * t)))) s = fwm6 t) /\
                 s2n_sig_scheme_list_gcc13_O2 (word_add conn (word 1156)) a_ss
                 s /\ (~(sec = word 0) ==> read (memory :> bytes64 sec) s =
                 a_cs /\ (~(a_cs = word 0) ==> read (memory :> bytes64
                 (word_add a_cs (word 32))) s = a_kex /\ read (memory :>
                 bytes32 (word_add a_cs (word 40))) s = a_auth /\ (~(a_kex =
                 word 0) ==> read (memory :> bytes8 a_kex) s = a_eph))) /\
                 (~(config = word 0) ==> read (memory :> bytes64 (word_add
                 config (word 96))) s = cpolicy /\ read (memory :> bytes8
                 config) s = fflags /\ (forall t. t < 4 ==> read (memory :>
                 bytes64 (word_add config (word (24 + 8 * t)))) s = dc t) /\
                 (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
                 bytes64 (word_add (if override = word 0 then cpolicy else
                 override) (word 24))) s = a_prefs /\ (~(a_prefs = word 0) ==>
                 read (memory :> bytes8 a_prefs) s = word a_count /\ read
                 (memory :> bytes64 (word_add a_prefs (word 8))) s = a_sarr /\
                 (forall i. i < a_count ==> read (memory :> bytes64 (word_add
                 a_sarr (word (8 * i)))) s = a_sch i /\ (~(a_sch i = word 0)
                 ==> read (memory :> bytes16 (a_sch i)) s = a_iana i /\ read
                 (memory :> bytes32 (word_add (a_sch i) (word 16))) s = a_hash
                 i /\ read (memory :> bytes32 (word_add (a_sch i) (word 20))) s
                 = a_alg i /\ read (memory :> bytes8 (word_add (a_sch i) (word
                 24))) s = a_minv i /\ read (memory :> bytes8 (word_add (a_sch
                 i) (word 25))) s = a_maxv i /\ read (memory :> bytes16
                 (word_add (a_sch i) (word 26))) s = a_lnid i /\ read (memory
                 :> bytes64 (word_add (a_sch i) (word 32))) s = a_curve i /\
                 read (memory :> bytes32 (word_add (a_curve i) (word 4))) s =
                 a_cnid i)))))) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t))) s = a_ch t /\ read (memory :> bytes64 (word_add
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t)) (word 8))) s = a_pk t /\ (~(a_ch t = word 0) ==> read
                 (memory :> bytes64 (word_add (a_ch t) (word 8))) s = a_hd t /\
                 (~(a_hd t = word 0) ==> read (memory :> bytes32 (a_hd t)) s =
                 a_hpt t /\ read (memory :> bytes32 (word_add (a_hd t) (word
                 64))) s = a_hnid t))) /\
               read (memory :> bytes64 (word (pc + 1048568))) s = word (pc +
                 1030584) /\
               read (memory :> bytes64 (word (pc + 1048104))) s = word (pc +
                 1027256) /\
               read (memory :> bytes64 (word (pc + 1048464))) s = word (pc +
                 1027200) /\
               read (memory :> bytes64 (word (pc + 1048280))) s = word (pc +
                 1026864) /\
               read (memory :> bytes64 (word (pc + 1048184))) s = word (pc +
                 1027144) /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read SP s = word_add stackpointer (word 64) /\
               read X30 s = returnaddress /\
               read X19 s = x19_init /\
               read X20 s = x20_init /\
               read X29 s = x29_init /\
               (if ~(psk = word 0) then read X0 s = word 0 else if
                 ~(s2n_prch_sa_err_gcc13_O2 pc a_v mode a_ptype config override
                 cpolicy a_prefs a_count a_iana a_ok a_ss = NONE) then read X0
                 s = word 4294967295 /\ read (memory :> bytes32 (word_add tlsb
                 (word 32))) s = word (s2n_prch_code_gcc13_O2
                 (s2n_prch_sa_err_gcc13_O2 pc a_v mode a_ptype config override
                 cpolicy a_prefs a_count a_iana a_ok a_ss)) else
                 s2n_prch_sa_stored_gcc13_O2 pc a_v a_auth mode a_ptype a_count
                 a_sch a_iana a_ok a_ss (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read
                 (memory :> bytes64 (word_add conn (word 1416))) s) (read
                 (memory :> bytes32 (word_add (read (memory :> bytes64
                 (word_add conn (word 1416))) s) (word 20))) s) fex6 fwc6 fem6
                 fwm6 dc tlsb s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
           X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes (word_sub
           stackpointer (word 208),208); memory :> bytes (word_add conn (word
           1416),24); memory :> bytes (tlsb,36)])`;;

(* tail C *)
let S2N_PGG_TAIL_C_STMT =
 `!(conn:int64) (sec:int64) (a_cs:int64) (mode:int32) (a_v:byte) (a_kex:int64)
 (a_auth:int32) (a_eph:byte) (a_cur:int64) (a_ptype:int32) (config:int64)
 (override:int64) (cpolicy:int64) (a_prefs:int64) (a_count:num) (a_sarr:int64)
 (a_sch:num->int64) (a_iana:num->int16) (a_hash:num->int32) (a_alg:num->int32)
 (a_minv:num->byte) (a_maxv:num->byte) (a_lnid:num->int16) (a_curve:num->int64)
 (a_cnid:num->int32) (a_cflags:byte) (fflags:byte) (fex6:byte) (fwc6:byte)
 (fem6:num->int64) (fwm6:num->int64) (dc:num->int64) (a_pk:num->int64)
 (a_ch:num->int64) (a_hd:num->int64) (a_hpt:num->int32) (a_hnid:num->int32)
 (a_ss:(int16)list) (a_ok:num->bool) (pc:num) (returnaddress:int64)
 (stackpointer:int64) (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num)
 (x29_init:int64) (x19_init:int64) (x20_init:int64) (psk:int64) (cv1:byte)
 (sv1:byte) (htype2:int32) (mn:int32) (la:(byte)list) (lb:(byte)list).
     aligned 4096 (word pc:int64) /\
     pc + 846976 <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     (forall i. a_ok i <=> s2n_sig_scheme_ok_gcc13_O2 a_v (bit 2 a_cflags \/
       ~(config = word 0) /\ bit 1 fflags) mode a_auth a_kex a_eph (\t.
       s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t)) a_pk
       a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv i) (a_maxv i) (a_hash i) (a_alg
       i) (a_lnid i) (a_cnid i)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(sec = word 0)
       ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\ (~(a_cs = word 0) ==> ALL (nonoverlapping
       (a_cs,104)) [word_sub stackpointer (word 65760),65760; tlsb,36] /\
       (~(a_kex = word 0) ==> ALL (nonoverlapping (a_kex,1)) [word_sub
       stackpointer (word 65760),65760; tlsb,36]))) /\ (~(config = word 0) ==>
       ALL (nonoverlapping (config,552)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\ (~(override = word 0 /\ cpolicy = word 0) ==>
       ALL (nonoverlapping ((if override = word 0 then cpolicy else
       override),72)) [word_sub stackpointer (word 65760),65760; tlsb,36] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ ALL (nonoverlapping
       (a_sarr,8 * a_count)) [word_sub stackpointer (word 65760),65760;
       tlsb,36] /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==> ALL
       (nonoverlapping (a_sch i,56)) [word_sub stackpointer (word 65760),65760;
       tlsb,36] /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4))
       [word_sub stackpointer (word 65760),65760; tlsb,36]))))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(a_ch t = word
       0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word 65760),65760;
       tlsb,36]))) /\
     65760 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     ~(conn = word 0) /\
     ~(sec = word 0) /\
     ~(a_cs = word 0) /\
     ~(config = word 0) /\
     ~(mode = word 1) /\
     ~(a_kex = word (pc + 1030584)) /\
     val conn + 4280 <= 2 EXP 64 /\
     pc + 1016080 + 205832 <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36] /\
     ALL (nonoverlapping (conn,4280)) [word (pc + 1016080),205832; ea,el;
       config,552] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 65760),65760) /\
     nonoverlapping (word 0,1) (stackpointer,64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word (pc + 1047856),8; word (pc +
       1048104),8; word (pc + 1147304),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36]) /\
     nonoverlapping (word_sub stackpointer (word 65760),65760) (word pc,846976)
       /\
     (~(conn = word 0) ==> nonoverlapping (conn,4280) (word_sub stackpointer
       (word 65760),65760)) /\
     nonoverlapping (word_add a_cs (word 24),2) (word_sub stackpointer (word
       65760),65760) /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; ea,el; word (pc +
       1016080),205832] /\
     val a_cs + 104 <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + 333692) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
                 x20_init /\
               read X20 s = word_add stackpointer (word 40) /\
               read (memory :> bytes8 (word_add conn (word 163))) s = a_v /\
               read (memory :> bytes32 (word_add conn (word 92))) s = mode /\
               read (memory :> bytes8 (word_add conn (word 161))) s = cv1 /\
               read (memory :> bytes8 (word_add conn (word 162))) s = sv1 /\
               read (memory :> bytes32 (word_add conn (word 2028))) s = htype2
                 /\
               read (memory :> bytes32 (word_add conn (word 2032))) s = mn /\
               read (memory :> bytelist (word_add stackpointer (word 40),2)) s
                 = la /\
               read (memory :> bytelist (word_add a_cs (word 24),2)) s = lb /\
               read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
               read (memory :> bytes64 sec) s = a_cs /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
                 x20_init /\
               read (memory :> bytes64 (word_add conn (word 1592))) s = psk /\
               (~(conn = word 0) ==> read (memory :> bytes64 (word_add conn
                 (word 176))) s = sec /\ read (memory :> bytes32 (word_add conn
                 (word 92))) s = mode /\ read (memory :> bytes8 (word_add conn
                 (word 163))) s = a_v /\ read (memory :> bytes64 (word_add conn
                 (word 1416))) s = a_cur /\ read (memory :> bytes32 (word_add
                 conn (word 1152))) s = a_ptype /\ read (memory :> bytes64
                 (word_add conn (word 8))) s = config /\ read (memory :>
                 bytes64 (word_add conn (word 16))) s = override /\ read
                 (memory :> bytes8 conn) s = a_cflags /\ read (memory :> bytes8
                 (word_add conn (word 1504))) s = fex6 /\ read (memory :>
                 bytes8 (word_add conn (word 1505))) s = fwc6 /\ (forall t. t <
                 4 ==> read (memory :> bytes64 (word_add conn (word (1440 + 8 *
                 t)))) s = fem6 t /\ read (memory :> bytes64 (word_add conn
                 (word (1472 + 8 * t)))) s = fwm6 t) /\
                 s2n_sig_scheme_list_gcc13_O2 (word_add conn (word 1156)) a_ss
                 s /\ (~(sec = word 0) ==> read (memory :> bytes64 sec) s =
                 a_cs /\ (~(a_cs = word 0) ==> read (memory :> bytes64
                 (word_add a_cs (word 32))) s = a_kex /\ read (memory :>
                 bytes32 (word_add a_cs (word 40))) s = a_auth /\ (~(a_kex =
                 word 0) ==> read (memory :> bytes8 a_kex) s = a_eph))) /\
                 (~(config = word 0) ==> read (memory :> bytes64 (word_add
                 config (word 96))) s = cpolicy /\ read (memory :> bytes8
                 config) s = fflags /\ (forall t. t < 4 ==> read (memory :>
                 bytes64 (word_add config (word (24 + 8 * t)))) s = dc t) /\
                 (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
                 bytes64 (word_add (if override = word 0 then cpolicy else
                 override) (word 24))) s = a_prefs /\ (~(a_prefs = word 0) ==>
                 read (memory :> bytes8 a_prefs) s = word a_count /\ read
                 (memory :> bytes64 (word_add a_prefs (word 8))) s = a_sarr /\
                 (forall i. i < a_count ==> read (memory :> bytes64 (word_add
                 a_sarr (word (8 * i)))) s = a_sch i /\ (~(a_sch i = word 0)
                 ==> read (memory :> bytes16 (a_sch i)) s = a_iana i /\ read
                 (memory :> bytes32 (word_add (a_sch i) (word 16))) s = a_hash
                 i /\ read (memory :> bytes32 (word_add (a_sch i) (word 20))) s
                 = a_alg i /\ read (memory :> bytes8 (word_add (a_sch i) (word
                 24))) s = a_minv i /\ read (memory :> bytes8 (word_add (a_sch
                 i) (word 25))) s = a_maxv i /\ read (memory :> bytes16
                 (word_add (a_sch i) (word 26))) s = a_lnid i /\ read (memory
                 :> bytes64 (word_add (a_sch i) (word 32))) s = a_curve i /\
                 read (memory :> bytes32 (word_add (a_curve i) (word 4))) s =
                 a_cnid i)))))) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t))) s = a_ch t /\ read (memory :> bytes64 (word_add
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t)) (word 8))) s = a_pk t /\ (~(a_ch t = word 0) ==> read
                 (memory :> bytes64 (word_add (a_ch t) (word 8))) s = a_hd t /\
                 (~(a_hd t = word 0) ==> read (memory :> bytes32 (a_hd t)) s =
                 a_hpt t /\ read (memory :> bytes32 (word_add (a_hd t) (word
                 64))) s = a_hnid t))) /\
               read (memory :> bytes64 (word (pc + 1048568))) s = word (pc +
                 1030584) /\
               read (memory :> bytes64 (word (pc + 1048104))) s = word (pc +
                 1027256) /\
               read (memory :> bytes64 (word (pc + 1048464))) s = word (pc +
                 1027200) /\
               read (memory :> bytes64 (word (pc + 1048280))) s = word (pc +
                 1026864) /\
               read (memory :> bytes64 (word (pc + 1048184))) s = word (pc +
                 1027144) /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read SP s = word_add stackpointer (word 64) /\
               read X30 s = returnaddress /\
               read X19 s = x19_init /\
               read X20 s = x20_init /\
               read X29 s = x29_init /\
               (if (33 < val (s2n_connection_protocol_version_gcc13_O2 a_v mode
                 cv1 sv1) /\ bit 4 htype2) /\ (0 < val mn /\ val mn < 2 EXP 31)
                 /\ ~(la = lb) then read X0 s = word 4294967295 /\ read (memory
                 :> bytes32 (word_add tlsb (word 32))) s = word 335544322 else
                 if ~(psk = word 0) then read X0 s = word 0 else if
                 ~(s2n_prch_sa_err_gcc13_O2 pc a_v mode a_ptype config override
                 cpolicy a_prefs a_count a_iana a_ok a_ss = NONE) then read X0
                 s = word 4294967295 /\ read (memory :> bytes32 (word_add tlsb
                 (word 32))) s = word (s2n_prch_code_gcc13_O2
                 (s2n_prch_sa_err_gcc13_O2 pc a_v mode a_ptype config override
                 cpolicy a_prefs a_count a_iana a_ok a_ss)) else
                 s2n_prch_sa_stored_gcc13_O2 pc a_v a_auth mode a_ptype a_count
                 a_sch a_iana a_ok a_ss (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read
                 (memory :> bytes64 (word_add conn (word 1416))) s) (read
                 (memory :> bytes32 (word_add (read (memory :> bytes64
                 (word_add conn (word 1416))) s) (word 20))) s) fex6 fwc6 fem6
                 fwm6 dc tlsb s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
           X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes (word_sub
           stackpointer (word 208),208); memory :> bytes (word_add conn (word
           1416),24); memory :> bytes (tlsb,36)])`;;

(* tail D *)
let S2N_PGG_TAIL_D_STMT =
 `!(conn:int64) (sec:int64) (mode:int32) (a_v:byte) (a_cur:int64)
 (a_ptype:int32) (config:int64) (override:int64) (cpolicy:int64)
 (a_prefs:int64) (a_count:num) (a_sarr:int64) (a_sch:num->int64)
 (a_iana:num->int16) (a_hash:num->int32) (a_alg:num->int32) (a_minv:num->byte)
 (a_maxv:num->byte) (a_lnid:num->int16) (a_curve:num->int64)
 (a_cnid:num->int32) (fflags:byte) (fex6:byte) (fwc6:byte) (fem6:num->int64)
 (fwm6:num->int64) (dc:num->int64) (a_pk:num->int64) (a_ch:num->int64)
 (a_hd:num->int64) (a_hpt:num->int32) (a_hnid:num->int32) (a_ss:(int16)list)
 (pc:num) (returnaddress:int64) (stackpointer:int64) (tga:int64) (tlsb:int64)
 (ea:int64) (el:num) (ev:num) (x29_init:int64) (x19_init:int64)
 (x20_init:int64) (psk:int64) (cv1:byte) (sv1:byte) (htype2:int32) (mn:int32)
 (la:(byte)list) (wire:int64) (flg6:int32) (rf:byte) (cp:int64) (ncs:int16)
 (suites:int64) (boost:byte) (v:int16) (e:num->int16) (cs:num->int64)
 (csv:num->num) (svv:num->num) (r:num->int32) (b:num->byte) (cr:num->int32)
 (fs:num->int64) (fc:num->int64) (ciph:num->int64) (rafn:num->int64)
 (cifn:num->int64) (hm:int32) (c1:num) (c2:num) (xa:int64) (xl:num) (xv:num)
 (mcf:int64) (fl8:byte) (csz:int32) (eph:num->byte).
     aligned 4096 (word pc:int64) /\
     pc + 846976 <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     pc + 1016080 + 205832 <= 2 EXP 64 /\
     (~((word_subword csz (1,16):int16) = word 0) ==> ~(wire = word 0)) /\
     (~(wire = word 0) ==> val wire + (val ((word_subword csz (1,16):int16)) +
       1) * 2 <= 2 EXP 64) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ~(config = word 0) /\ ~(override
       = word 0 /\ cpolicy = word 0) /\ ~(cp = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word 0,1;
       word pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; word pc,846976; word
       (pc + 1016080),205832; ea,el; xa,xl; conn,4280]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (config,552))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping (wire,(val ((word_subword csz (1,16):int16)) + 1) * 2))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])
       /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> contained (word_add (if override
       = word 0 then cpolicy else override) (word 8),8) (word (pc +
       1016080),205832) /\ contained (cp,24) (word (pc + 1016080),205832) /\
       contained (suites,8 * val ncs) (word (pc + 1016080),205832) /\ (forall
       i. i < val ncs ==> ~(cs i = word 0) /\ ~(s2n_sca_eff_gcc13_O2 a_v cs csv
       i = word 0) /\ contained (cs i,104) (word (pc + 1016080),205832) /\
       contained (s2n_sca_eff_gcc13_O2 a_v cs csv i,104) (word (pc +
       1016080),205832) /\ (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v
       csv svv i) = word 0) ==> contained (word_add (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 a_v csv svv i)) (word 24),16) (word (pc +
       1016080),205832)) /\ (~(s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v
       csv svv i) = word 0) ==> contained (s2n_sca_ra_gcc13_O2
       (s2n_sca_effv_gcc13_O2 a_v csv svv i),8) (word (pc + 1016080),205832)))
       /\ (forall i. i < 36 /\ ~(rafn i = word 0) ==> contained (rafn i,8)
       (word (pc + 1016080),205832))) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> (forall i. i < val ncs ==>
       (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv svv i) = word 0)
       /\ ~(fs i = word 0) ==> s2n_kex_supported_callback_contract_gcc13_O2 (fs
       i) 512 pc tga tlsb ea el ev (s2n_sca_eff_gcc13_O2 a_v cs csv i)
       (s2n_sca_effv_gcc13_O2 a_v csv svv i) conn c1 c2 xa xl xv (r i) (b i))
       /\ (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv svv i) = word
       0) /\ ~(fc i = word 0) ==> s2n_kex_configure_callback_contract_gcc13_O2
       (fc i) 512 pc tga tlsb ea el ev (s2n_sca_eff_gcc13_O2 a_v cs csv i)
       (s2n_sca_effv_gcc13_O2 a_v csv svv i) conn c1 c2 xa xl xv (cr i)))) /\
     ~(conn = word 0) /\
     ~(sec = word 0) /\
     ~bit 5 fl8 /\
     65760 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     val conn + 4280 <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; sec,8; tlsb,36] /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el] /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(a_ch t = word
       0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word 65760),65760;
       tlsb,36]))) /\
     ~(config = word 0) /\
     ~(mode = word 1) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36] /\
     ALL (nonoverlapping (conn,4280)) [word (pc + 1016080),205832; ea,el;
       config,552] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 65760),65760) /\
     nonoverlapping (word 0,1) (stackpointer,64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word (pc + 1047856),8; word (pc +
       1048104),8; word (pc + 1147304),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36]) /\
     nonoverlapping (word_sub stackpointer (word 65760),65760) (word pc,846976)
       /\
     (~(conn = word 0) ==> nonoverlapping (conn,4280) (word_sub stackpointer
       (word 65760),65760)) /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; ea,el; word (pc +
       1016080),205832] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(sec = word 0)
       ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36]) /\ (~(config = word 0) ==> ALL (nonoverlapping
       (config,552)) [word_sub stackpointer (word 65760),65760; tlsb,36] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_prefs = word 0) ==>
       ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36]))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\ ALL
       (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8] /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add (a_ch t) (word
       8),8)) [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280;
       sec,8] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])))
       /\
     ALL (nonoverlapping (sec,8)) [config,552] /\
     (forall i. i < val ncs ==> ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       a_v csv svv i) = word (pc + 1030584))) /\
     (forall i. i < val ncs /\ ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       a_v csv svv i) = word 0) ==> S2N_CHV2_STATIC pc (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 a_v csv svv i),1)) /\
     (forall i. i < val ncs ==> val (s2n_sca_eff_gcc13_O2 a_v cs csv i) + 104
       <= 2 EXP 64)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + 333660) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
                 x20_init /\
               read X20 s = word_add stackpointer (word 40) /\
               read (memory :> bytes8 (word_add conn (word 3586))) s = fl8 /\
               read (memory :> bytes64 (word_add conn (word 3512))) s = wire /\
               read (memory :> bytes32 (word_add conn (word 3520))) s = csz /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes64 (word (pc + 1047280))) s = mcf /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes64 (word (pc + 1048304))) s = word (pc +
                 1016528) /\
               read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
               read (memory :> bytes32 conn) s = flg6 /\
               read (memory :> bytes8 (word_add conn (word 161))) s = cv1 /\
               read (memory :> bytes8 (word_add conn (word 162))) s = sv1 /\
               read (memory :> bytes8 (word_add conn (word 163))) s = a_v /\
               read (memory :> bytes8 (word_add conn (word 2056))) s = rf /\
               read (memory :> bytes64 (word_add conn (word 8))) s = config /\
               read (memory :> bytes64 (word_add conn (word 16))) s = override
                 /\
               read (memory :> bytes64 (word_add config (word 96))) s = cpolicy
                 /\
               read (memory :> bytes64 (word_add conn (word 1592))) s = psk /\
               s2n_sca_wire_gcc13_O2 wire (word_zx ((word_subword csz
                 (1,16):int16))) (word 2) e s /\
               (~(wire = word 0) ==> read (memory :> bytelist (wire,2)) s =
                 tls_u16 v) /\
               read (memory :> bytes64 (word_add (if override = word 0 then
                 cpolicy else override) (word 8))) s = cp /\
               read (memory :> bytes16 cp) s = ncs /\
               read (memory :> bytes64 (word_add cp (word 8))) s = suites /\
               read (memory :> bytes8 (word_add cp (word 16))) s = boost /\
               (~(psk = word 0) ==> read (memory :> bytes32 (word_add psk (word
                 56))) s = hm) /\
               read (memory :> bytes (word_add conn (word 4),900)) s = c1 /\
               read (memory :> bytes (word_add conn (word 912),3368)) s = c2 /\
               read (memory :> bytes (xa,xl)) s = xv /\
               read (memory :> bytes8 (word_add conn (word 1504))) s = fex6 /\
               read (memory :> bytes8 (word_add conn (word 1505))) s = fwc6 /\
               (forall t. t < 3 ==> read (memory :> bytes64 (word_add conn
                 (word (1440 + 8 * t)))) s = fem6 t /\ read (memory :> bytes64
                 (word_add conn (word (1472 + 8 * t)))) s = fwm6 t /\ read
                 (memory :> bytes64 (word_add config (word (24 + 8 * t)))) s =
                 dc t) /\
               s2n_sca_data_gcc13_O2 pc (val ncs) suites a_v cs csv svv fs fc
                 ciph rafn cifn s /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
                 x20_init /\
               read (memory :> bytes8 (word_add conn (word 163))) s = a_v /\
               read (memory :> bytes32 (word_add conn (word 92))) s = mode /\
               read (memory :> bytes8 (word_add conn (word 161))) s = cv1 /\
               read (memory :> bytes8 (word_add conn (word 162))) s = sv1 /\
               read (memory :> bytes32 (word_add conn (word 2028))) s = htype2
                 /\
               read (memory :> bytes32 (word_add conn (word 2032))) s = mn /\
               read (memory :> bytelist (word_add stackpointer (word 40),2)) s
                 = la /\
               read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes64 (word_add conn (word 1592))) s = psk /\
               read (memory :> bytes64 (word_add conn (word 1416))) s = a_cur
                 /\
               read (memory :> bytes32 (word_add conn (word 1152))) s = a_ptype
                 /\
               read (memory :> bytes64 (word_add conn (word 8))) s = config /\
               read (memory :> bytes64 (word_add conn (word 16))) s = override
                 /\
               read (memory :> bytes8 (word_add conn (word 1504))) s = fex6 /\
               read (memory :> bytes8 (word_add conn (word 1505))) s = fwc6 /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add conn
                 (word (1440 + 8 * t)))) s = fem6 t /\ read (memory :> bytes64
                 (word_add conn (word (1472 + 8 * t)))) s = fwm6 t) /\
               s2n_sig_scheme_list_gcc13_O2 (word_add conn (word 1156)) a_ss s
                 /\
               read (memory :> bytes64 (word_add config (word 96))) s = cpolicy
                 /\
               read (memory :> bytes8 config) s = fflags /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add config
                 (word (24 + 8 * t)))) s = dc t) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
                 bytes64 (word_add (if override = word 0 then cpolicy else
                 override) (word 24))) s = a_prefs /\ (~(a_prefs = word 0) ==>
                 read (memory :> bytes8 a_prefs) s = word a_count /\ read
                 (memory :> bytes64 (word_add a_prefs (word 8))) s = a_sarr /\
                 (forall i. i < a_count ==> read (memory :> bytes64 (word_add
                 a_sarr (word (8 * i)))) s = a_sch i /\ (~(a_sch i = word 0)
                 ==> read (memory :> bytes16 (a_sch i)) s = a_iana i /\ read
                 (memory :> bytes32 (word_add (a_sch i) (word 16))) s = a_hash
                 i /\ read (memory :> bytes32 (word_add (a_sch i) (word 20))) s
                 = a_alg i /\ read (memory :> bytes8 (word_add (a_sch i) (word
                 24))) s = a_minv i /\ read (memory :> bytes8 (word_add (a_sch
                 i) (word 25))) s = a_maxv i /\ read (memory :> bytes16
                 (word_add (a_sch i) (word 26))) s = a_lnid i /\ read (memory
                 :> bytes64 (word_add (a_sch i) (word 32))) s = a_curve i /\
                 read (memory :> bytes32 (word_add (a_curve i) (word 4))) s =
                 a_cnid i)))) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t))) s = a_ch t /\ read (memory :> bytes64 (word_add
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t)) (word 8))) s = a_pk t /\ (~(a_ch t = word 0) ==> read
                 (memory :> bytes64 (word_add (a_ch t) (word 8))) s = a_hd t /\
                 (~(a_hd t = word 0) ==> read (memory :> bytes32 (a_hd t)) s =
                 a_hpt t /\ read (memory :> bytes32 (word_add (a_hd t) (word
                 64))) s = a_hnid t))) /\
               read (memory :> bytes64 (word (pc + 1048568))) s = word (pc +
                 1030584) /\
               read (memory :> bytes64 (word (pc + 1048104))) s = word (pc +
                 1027256) /\
               read (memory :> bytes64 (word (pc + 1048464))) s = word (pc +
                 1027200) /\
               read (memory :> bytes64 (word (pc + 1048280))) s = word (pc +
                 1026864) /\
               read (memory :> bytes64 (word (pc + 1048184))) s = word (pc +
                 1027144) /\
               (forall j. j < val ncs ==> read (memory :> bytes
                 (s2n_sca_eff_gcc13_O2 a_v cs csv j,104)) s =
                 s2n_sca_effv_gcc13_O2 a_v csv svv j) /\
               (forall j. j < val ncs /\ ~(s2n_sca_kex_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 a_v csv svv j) = word 0) ==> read
                 (memory :> bytes8 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
                 a_v csv svv j))) s = eph j))
          (\s. read PC s = returnaddress /\
               read SP s = word_add stackpointer (word 64) /\
               read X30 s = returnaddress /\
               read X19 s = x19_init /\
               read X20 s = x20_init /\
               read X29 s = x29_init /\
               (if val cv1 < val sv1 /\ s2n_sca_listed_gcc13_O2 e (val
                 ((word_subword csz (1,16):int16))) (word 22016) then read X0 s
                 = word 4294967295 /\ read (memory :> bytes32 (word_add tlsb
                 (word 32))) s = word 335544336 else if s2n_sca_listed_gcc13_O2
                 e (val ((word_subword csz (1,16):int16))) (word 255) /\ bit 3
                 rf then read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word 335544322 else if FST
                 (s2n_prch_res_gcc13_O2 pc wire ((word_subword csz
                 (1,16):int16)) ncs a_v psk hm fex6 fwc6 fem6 fwm6 dc cs csv
                 svv r b cr fs fc ciph boost v rafn cifn e) = 1 then read X0 s
                 = word 4294967295 /\ read (memory :> bytes32 (word_add tlsb
                 (word 32))) s = word 402653193 else if FST
                 (s2n_prch_res_gcc13_O2 pc wire ((word_subword csz
                 (1,16):int16)) ncs a_v psk hm fex6 fwc6 fem6 fwm6 dc cs csv
                 svv r b cr fs fc ciph boost v rafn cifn e) = 2 then read X0 s
                 = word 4294967295 else if FST (s2n_prch_res_gcc13_O2 pc wire
                 ((word_subword csz (1,16):int16)) ncs a_v psk hm fex6 fwc6
                 fem6 fwm6 dc cs csv svv r b cr fs fc ciph boost v rafn cifn e)
                 = 0 then exists j. j < val ncs /\ SND (s2n_prch_res_gcc13_O2
                 pc wire ((word_subword csz (1,16):int16)) ncs a_v psk hm fex6
                 fwc6 fem6 fwm6 dc cs csv svv r b cr fs fc ciph boost v rafn
                 cifn e) = s2n_sca_eff_gcc13_O2 a_v cs csv j /\ read (memory :>
                 bytes64 sec) s = SND (s2n_prch_res_gcc13_O2 pc wire
                 ((word_subword csz (1,16):int16)) ncs a_v psk hm fex6 fwc6
                 fem6 fwm6 dc cs csv svv r b cr fs fc ciph boost v rafn cifn e)
                 /\ read (memory :> bytes32 conn) s = (if
                 s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 255) then word_or flg6 (word 8) else
                 flg6) /\ (if (33 < val
                 (s2n_connection_protocol_version_gcc13_O2 a_v mode cv1 sv1) /\
                 bit 4 htype2) /\ (0 < val mn /\ val mn < 2 EXP 31) /\ ~(la =
                 tls_u16 (s2n_sca_iana_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv
                 svv j))) then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word 32))) s = word 335544322 else if
                 ~(psk = word 0) then read X0 s = word 0 else if
                 ~(s2n_prch_sa_err_gcc13_O2 pc a_v mode a_ptype config override
                 cpolicy a_prefs a_count a_iana (\i. s2n_sig_scheme_ok_gcc13_O2
                 a_v (bit 2 ((word_subword (if s2n_sca_listed_gcc13_O2 e (val
                 ((word_subword csz (1,16):int16))) (word 255) then word_or
                 flg6 (word 8) else flg6) (0,8):byte)) \/ ~(config = word 0) /\
                 bit 1 fflags) mode (word (s2n_sca_field_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 a_v csv svv j) 40 4))
                 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv svv j))
                 (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
                 (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv
                 i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid i)) a_ss
                 = NONE) then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word 32))) s = word
                 (s2n_prch_code_gcc13_O2 (s2n_prch_sa_err_gcc13_O2 pc a_v mode
                 a_ptype config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 a_v (bit 2 ((word_subword (if
                 s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 255) then word_or flg6 (word 8) else
                 flg6) (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv
                 svv j) 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v
                 csv svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6
                 fwc6 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid
                 (a_sch i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid
                 i) (a_cnid i)) a_ss)) else s2n_prch_sa_stored_gcc13_O2 pc a_v
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv
                 svv j) 40 4)) mode a_ptype a_count a_sch a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 a_v (bit 2 ((word_subword (if
                 s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 255) then word_or flg6 (word 8) else
                 flg6) (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv
                 svv j) 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v
                 csv svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6
                 fwc6 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid
                 (a_sch i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid
                 i) (a_cnid i)) a_ss (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read
                 (memory :> bytes64 (word_add conn (word 1416))) s) (read
                 (memory :> bytes32 (word_add (read (memory :> bytes64
                 (word_add conn (word 1416))) s) (word 20))) s) fex6 fwc6 fem6
                 fwm6 dc tlsb s) else read X0 s = word 4294967295 /\ read
                 (memory :> bytes32 (word_add tlsb (word 32))) s = word
                 335544334))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
           X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes (word_sub
           stackpointer (word 704),704); memory :> bytes (conn,4); memory :>
           bytes (word_add conn (word 904),8); memory :> bytes (sec,8); memory
           :> bytes (word_add conn (word 1416),24); memory :> bytes
           (tlsb,36)])`;;

(* tail E *)
let S2N_PGG_TAIL_E_STMT =
 `!(conn:int64) (sec:int64) (mode:int32) (a_v:byte) (a_cur:int64)
 (a_ptype:int32) (config:int64) (override:int64) (cpolicy:int64)
 (a_prefs:int64) (a_count:num) (a_sarr:int64) (a_sch:num->int64)
 (a_iana:num->int16) (a_hash:num->int32) (a_alg:num->int32) (a_minv:num->byte)
 (a_maxv:num->byte) (a_lnid:num->int16) (a_curve:num->int64)
 (a_cnid:num->int32) (fflags:byte) (fex6:byte) (fwc6:byte) (fem6:num->int64)
 (fwm6:num->int64) (dc:num->int64) (a_pk:num->int64) (a_ch:num->int64)
 (a_hd:num->int64) (a_hpt:num->int32) (a_hnid:num->int32) (a_ss:(int16)list)
 (pc:num) (returnaddress:int64) (stackpointer:int64) (tga:int64) (tlsb:int64)
 (ea:int64) (el:num) (ev:num) (x29_init:int64) (x19_init:int64)
 (x20_init:int64) (psk:int64) (cv1:byte) (sv1:byte) (htype2:int32) (mn:int32)
 (la:(byte)list) (wire:int64) (flg6:int32) (rf:byte) (cp:int64) (ncs:int16)
 (suites:int64) (boost:byte) (v:int16) (e:num->int16) (cs:num->int64)
 (csv:num->num) (svv:num->num) (r:num->int32) (b:num->byte) (cr:num->int32)
 (fs:num->int64) (fc:num->int64) (ciph:num->int64) (rafn:num->int64)
 (cifn:num->int64) (hm:int32) (c1:num) (c2:num) (xa:int64) (xv:num) (mcf:int64)
 (fl8:byte) (csz:int32) (eph:num->byte) (mmf:int64) (ocs:int64) (xl:num).
     aligned 4096 (word pc:int64) /\
     pc + 846976 <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     pc + 1016080 + 205832 <= 2 EXP 64 /\
     (~((word_subword csz (1,16):int16) = word 0) ==> ~(wire = word 0)) /\
     (~(wire = word 0) ==> val wire + (val ((word_subword csz (1,16):int16)) +
       1) * 2 <= 2 EXP 64) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ~(config = word 0) /\ ~(override
       = word 0 /\ cpolicy = word 0) /\ ~(cp = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word 0,1;
       word pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; word pc,846976; word
       (pc + 1016080),205832; ea,el; xa,xl; conn,4280]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (config,552))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping (wire,(val ((word_subword csz (1,16):int16)) + 1) * 2))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])
       /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> contained (word_add (if override
       = word 0 then cpolicy else override) (word 8),8) (word (pc +
       1016080),205832) /\ contained (cp,24) (word (pc + 1016080),205832) /\
       contained (suites,8 * val ncs) (word (pc + 1016080),205832) /\ (forall
       i. i < val ncs ==> ~(cs i = word 0) /\ ~(s2n_sca_eff_gcc13_O2 a_v cs csv
       i = word 0) /\ contained (cs i,104) (word (pc + 1016080),205832) /\
       contained (s2n_sca_eff_gcc13_O2 a_v cs csv i,104) (word (pc +
       1016080),205832) /\ (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v
       csv svv i) = word 0) ==> contained (word_add (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 a_v csv svv i)) (word 24),16) (word (pc +
       1016080),205832)) /\ (~(s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v
       csv svv i) = word 0) ==> contained (s2n_sca_ra_gcc13_O2
       (s2n_sca_effv_gcc13_O2 a_v csv svv i),8) (word (pc + 1016080),205832)))
       /\ (forall i. i < 36 /\ ~(rafn i = word 0) ==> contained (rafn i,8)
       (word (pc + 1016080),205832))) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> (forall i. i < val ncs ==>
       (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv svv i) = word 0)
       /\ ~(fs i = word 0) ==> s2n_kex_supported_callback_contract_gcc13_O2 (fs
       i) 512 pc tga tlsb ea el ev (s2n_sca_eff_gcc13_O2 a_v cs csv i)
       (s2n_sca_effv_gcc13_O2 a_v csv svv i) conn c1 c2 xa 0 0 (r i) (b i)) /\
       (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv svv i) = word 0)
       /\ ~(fc i = word 0) ==> s2n_kex_configure_callback_contract_gcc13_O2 (fc
       i) 512 pc tga tlsb ea el ev (s2n_sca_eff_gcc13_O2 a_v cs csv i)
       (s2n_sca_effv_gcc13_O2 a_v csv svv i) conn c1 c2 xa 0 0 (cr i)))) /\
     ~(conn = word 0) /\
     ~(sec = word 0) /\
     ~bit 5 fl8 /\
     65760 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     val conn + 4280 <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; sec,8; tlsb,36] /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el] /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(a_ch t = word
       0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word 65760),65760;
       tlsb,36]))) /\
     ~(config = word 0) /\
     ~(mode = word 1) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36] /\
     ALL (nonoverlapping (conn,4280)) [word (pc + 1016080),205832; ea,el;
       config,552] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 65760),65760) /\
     nonoverlapping (word 0,1) (stackpointer,64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word (pc + 1047856),8; word (pc +
       1048104),8; word (pc + 1147304),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36]) /\
     nonoverlapping (word_sub stackpointer (word 65760),65760) (word pc,846976)
       /\
     (~(conn = word 0) ==> nonoverlapping (conn,4280) (word_sub stackpointer
       (word 65760),65760)) /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; ea,el; word (pc +
       1016080),205832] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(sec = word 0)
       ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36]) /\ (~(config = word 0) ==> ALL (nonoverlapping
       (config,552)) [word_sub stackpointer (word 65760),65760; tlsb,36] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_prefs = word 0) ==>
       ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36]))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\ ALL
       (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8] /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add (a_ch t) (word
       8),8)) [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280;
       sec,8] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])))
       /\
     ALL (nonoverlapping (sec,8)) [config,552] /\
     (forall i. i < val ncs ==> ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       a_v csv svv i) = word (pc + 1030584))) /\
     (forall i. i < val ncs /\ ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       a_v csv svv i) = word 0) ==> S2N_CHV2_STATIC pc (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 a_v csv svv i),1)) /\
     (forall i. i < val ncs ==> val (s2n_sca_eff_gcc13_O2 a_v cs csv i) + 104
       <= 2 EXP 64) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1047848),8; word (pc +
       1147304),1; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc + 1047856),8;
       word (pc + 1047848),8; word (pc + 1147304),1; ea,el] /\
     (~(word_add stackpointer (word 40) = word 0) /\ ~(word_add ocs (word 24) =
       word 0) ==> nonoverlapping (word_add stackpointer (word 40),2) (word
       pc,846976) /\ nonoverlapping (word_add stackpointer (word 40),2) (ea,el)
       /\ nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer
       (word 65760),65760)) /\
     LENGTH la = 2 /\
     ~(word_add ocs (word 24) = word 0) /\
     ~(word_add stackpointer (word 40) = word 0) /\
     nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer (word
       65760),65760) /\
     nonoverlapping (word_add stackpointer (word 40),2) (word_sub stackpointer
       (word 65760),65760) /\
     ALL (nonoverlapping (word_add stackpointer (word 40),2)) [conn,4280;
       sec,8; word_add ocs (word 24),2; ea,el; tlsb,36; word (pc +
       1016080),205832; word pc,846976] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36] /\ (~(a_prefs = word 0) ==> ALL (nonoverlapping
       (a_prefs,16)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36] /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36] /\ (forall i. i < a_count /\ ~(a_sch
       i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add
       (a_ch t) (word 8),8)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36] /\ (~(a_hd t = word 0) ==>
       ALL (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word
       65760),65760; word_add stackpointer (word 40),2; tlsb,36]))) /\
     ALL (nonoverlapping (conn,4280)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760;
       tlsb,36] /\
     ALL (nonoverlapping (word (pc + 1016080),205832)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36] /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36]) /\
     (~(wire = word 0) ==> ALL (nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + 333624) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
               read (memory :> bytes64 sec) s = ocs /\
               read (memory :> bytelist (word_add ocs (word 24),2)) s = la /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes64 (word (pc + 1047848))) s = mmf /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
                 x20_init /\
               read (memory :> bytes8 (word_add conn (word 3586))) s = fl8 /\
               read (memory :> bytes64 (word_add conn (word 3512))) s = wire /\
               read (memory :> bytes32 (word_add conn (word 3520))) s = csz /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes64 (word (pc + 1047280))) s = mcf /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes64 (word (pc + 1048304))) s = word (pc +
                 1016528) /\
               read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
               read (memory :> bytes32 conn) s = flg6 /\
               read (memory :> bytes8 (word_add conn (word 161))) s = cv1 /\
               read (memory :> bytes8 (word_add conn (word 162))) s = sv1 /\
               read (memory :> bytes8 (word_add conn (word 163))) s = a_v /\
               read (memory :> bytes8 (word_add conn (word 2056))) s = rf /\
               read (memory :> bytes64 (word_add conn (word 8))) s = config /\
               read (memory :> bytes64 (word_add conn (word 16))) s = override
                 /\
               read (memory :> bytes64 (word_add config (word 96))) s = cpolicy
                 /\
               read (memory :> bytes64 (word_add conn (word 1592))) s = psk /\
               s2n_sca_wire_gcc13_O2 wire (word_zx ((word_subword csz
                 (1,16):int16))) (word 2) e s /\
               (~(wire = word 0) ==> read (memory :> bytelist (wire,2)) s =
                 tls_u16 v) /\
               read (memory :> bytes64 (word_add (if override = word 0 then
                 cpolicy else override) (word 8))) s = cp /\
               read (memory :> bytes16 cp) s = ncs /\
               read (memory :> bytes64 (word_add cp (word 8))) s = suites /\
               read (memory :> bytes8 (word_add cp (word 16))) s = boost /\
               (~(psk = word 0) ==> read (memory :> bytes32 (word_add psk (word
                 56))) s = hm) /\
               read (memory :> bytes (word_add conn (word 4),900)) s = c1 /\
               read (memory :> bytes (word_add conn (word 912),3368)) s = c2 /\
               read (memory :> bytes8 (word_add conn (word 1504))) s = fex6 /\
               read (memory :> bytes8 (word_add conn (word 1505))) s = fwc6 /\
               (forall t. t < 3 ==> read (memory :> bytes64 (word_add conn
                 (word (1440 + 8 * t)))) s = fem6 t /\ read (memory :> bytes64
                 (word_add conn (word (1472 + 8 * t)))) s = fwm6 t /\ read
                 (memory :> bytes64 (word_add config (word (24 + 8 * t)))) s =
                 dc t) /\
               s2n_sca_data_gcc13_O2 pc (val ncs) suites a_v cs csv svv fs fc
                 ciph rafn cifn s /\
               read (memory :> bytes32 (word_add conn (word 92))) s = mode /\
               read (memory :> bytes32 (word_add conn (word 2028))) s = htype2
                 /\
               read (memory :> bytes32 (word_add conn (word 2032))) s = mn /\
               read (memory :> bytes64 (word_add conn (word 1416))) s = a_cur
                 /\
               read (memory :> bytes32 (word_add conn (word 1152))) s = a_ptype
                 /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add conn
                 (word (1440 + 8 * t)))) s = fem6 t /\ read (memory :> bytes64
                 (word_add conn (word (1472 + 8 * t)))) s = fwm6 t) /\
               s2n_sig_scheme_list_gcc13_O2 (word_add conn (word 1156)) a_ss s
                 /\
               read (memory :> bytes8 config) s = fflags /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add config
                 (word (24 + 8 * t)))) s = dc t) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
                 bytes64 (word_add (if override = word 0 then cpolicy else
                 override) (word 24))) s = a_prefs /\ (~(a_prefs = word 0) ==>
                 read (memory :> bytes8 a_prefs) s = word a_count /\ read
                 (memory :> bytes64 (word_add a_prefs (word 8))) s = a_sarr /\
                 (forall i. i < a_count ==> read (memory :> bytes64 (word_add
                 a_sarr (word (8 * i)))) s = a_sch i /\ (~(a_sch i = word 0)
                 ==> read (memory :> bytes16 (a_sch i)) s = a_iana i /\ read
                 (memory :> bytes32 (word_add (a_sch i) (word 16))) s = a_hash
                 i /\ read (memory :> bytes32 (word_add (a_sch i) (word 20))) s
                 = a_alg i /\ read (memory :> bytes8 (word_add (a_sch i) (word
                 24))) s = a_minv i /\ read (memory :> bytes8 (word_add (a_sch
                 i) (word 25))) s = a_maxv i /\ read (memory :> bytes16
                 (word_add (a_sch i) (word 26))) s = a_lnid i /\ read (memory
                 :> bytes64 (word_add (a_sch i) (word 32))) s = a_curve i /\
                 read (memory :> bytes32 (word_add (a_curve i) (word 4))) s =
                 a_cnid i)))) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t))) s = a_ch t /\ read (memory :> bytes64 (word_add
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t)) (word 8))) s = a_pk t /\ (~(a_ch t = word 0) ==> read
                 (memory :> bytes64 (word_add (a_ch t) (word 8))) s = a_hd t /\
                 (~(a_hd t = word 0) ==> read (memory :> bytes32 (a_hd t)) s =
                 a_hpt t /\ read (memory :> bytes32 (word_add (a_hd t) (word
                 64))) s = a_hnid t))) /\
               read (memory :> bytes64 (word (pc + 1048568))) s = word (pc +
                 1030584) /\
               read (memory :> bytes64 (word (pc + 1048104))) s = word (pc +
                 1027256) /\
               read (memory :> bytes64 (word (pc + 1048464))) s = word (pc +
                 1027200) /\
               read (memory :> bytes64 (word (pc + 1048280))) s = word (pc +
                 1026864) /\
               read (memory :> bytes64 (word (pc + 1048184))) s = word (pc +
                 1027144) /\
               (forall j. j < val ncs ==> read (memory :> bytes
                 (s2n_sca_eff_gcc13_O2 a_v cs csv j,104)) s =
                 s2n_sca_effv_gcc13_O2 a_v csv svv j) /\
               (forall j. j < val ncs /\ ~(s2n_sca_kex_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 a_v csv svv j) = word 0) ==> read
                 (memory :> bytes8 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
                 a_v csv svv j))) s = eph j))
          (\s. read PC s = returnaddress /\
               read SP s = word_add stackpointer (word 64) /\
               read X30 s = returnaddress /\
               read X19 s = x19_init /\
               read X20 s = x20_init /\
               read X29 s = x29_init /\
               (if val cv1 < val sv1 /\ s2n_sca_listed_gcc13_O2 e (val
                 ((word_subword csz (1,16):int16))) (word 22016) then read X0 s
                 = word 4294967295 /\ read (memory :> bytes32 (word_add tlsb
                 (word 32))) s = word 335544336 else if s2n_sca_listed_gcc13_O2
                 e (val ((word_subword csz (1,16):int16))) (word 255) /\ bit 3
                 rf then read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word 335544322 else if FST
                 (s2n_prch_res_gcc13_O2 pc wire ((word_subword csz
                 (1,16):int16)) ncs a_v psk hm fex6 fwc6 fem6 fwm6 dc cs csv
                 svv r b cr fs fc ciph boost v rafn cifn e) = 1 then read X0 s
                 = word 4294967295 /\ read (memory :> bytes32 (word_add tlsb
                 (word 32))) s = word 402653193 else if FST
                 (s2n_prch_res_gcc13_O2 pc wire ((word_subword csz
                 (1,16):int16)) ncs a_v psk hm fex6 fwc6 fem6 fwm6 dc cs csv
                 svv r b cr fs fc ciph boost v rafn cifn e) = 2 then read X0 s
                 = word 4294967295 else if FST (s2n_prch_res_gcc13_O2 pc wire
                 ((word_subword csz (1,16):int16)) ncs a_v psk hm fex6 fwc6
                 fem6 fwm6 dc cs csv svv r b cr fs fc ciph boost v rafn cifn e)
                 = 0 then exists j. j < val ncs /\ SND (s2n_prch_res_gcc13_O2
                 pc wire ((word_subword csz (1,16):int16)) ncs a_v psk hm fex6
                 fwc6 fem6 fwm6 dc cs csv svv r b cr fs fc ciph boost v rafn
                 cifn e) = s2n_sca_eff_gcc13_O2 a_v cs csv j /\ read (memory :>
                 bytes64 sec) s = SND (s2n_prch_res_gcc13_O2 pc wire
                 ((word_subword csz (1,16):int16)) ncs a_v psk hm fex6 fwc6
                 fem6 fwm6 dc cs csv svv r b cr fs fc ciph boost v rafn cifn e)
                 /\ read (memory :> bytes32 conn) s = (if
                 s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 255) then word_or flg6 (word 8) else
                 flg6) /\ (if (33 < val
                 (s2n_connection_protocol_version_gcc13_O2 a_v mode cv1 sv1) /\
                 bit 4 htype2) /\ (0 < val mn /\ val mn < 2 EXP 31) /\ ~(la =
                 tls_u16 (s2n_sca_iana_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv
                 svv j))) then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word 32))) s = word 335544322 else if
                 ~(psk = word 0) then read X0 s = word 0 else if
                 ~(s2n_prch_sa_err_gcc13_O2 pc a_v mode a_ptype config override
                 cpolicy a_prefs a_count a_iana (\i. s2n_sig_scheme_ok_gcc13_O2
                 a_v (bit 2 ((word_subword (if s2n_sca_listed_gcc13_O2 e (val
                 ((word_subword csz (1,16):int16))) (word 255) then word_or
                 flg6 (word 8) else flg6) (0,8):byte)) \/ ~(config = word 0) /\
                 bit 1 fflags) mode (word (s2n_sca_field_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 a_v csv svv j) 40 4))
                 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv svv j))
                 (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
                 (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv
                 i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid i)) a_ss
                 = NONE) then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word 32))) s = word
                 (s2n_prch_code_gcc13_O2 (s2n_prch_sa_err_gcc13_O2 pc a_v mode
                 a_ptype config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 a_v (bit 2 ((word_subword (if
                 s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 255) then word_or flg6 (word 8) else
                 flg6) (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv
                 svv j) 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v
                 csv svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6
                 fwc6 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid
                 (a_sch i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid
                 i) (a_cnid i)) a_ss)) else s2n_prch_sa_stored_gcc13_O2 pc a_v
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv
                 svv j) 40 4)) mode a_ptype a_count a_sch a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 a_v (bit 2 ((word_subword (if
                 s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 255) then word_or flg6 (word 8) else
                 flg6) (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv
                 svv j) 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v
                 csv svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6
                 fwc6 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid
                 (a_sch i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid
                 i) (a_cnid i)) a_ss (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read
                 (memory :> bytes64 (word_add conn (word 1416))) s) (read
                 (memory :> bytes32 (word_add (read (memory :> bytes64
                 (word_add conn (word 1416))) s) (word 20))) s) fex6 fwc6 fem6
                 fwm6 dc tlsb s) else read X0 s = word 4294967295 /\ read
                 (memory :> bytes32 (word_add tlsb (word 32))) s = word
                 335544334))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
           X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes (word_sub
           stackpointer (word 704),704); memory :> bytes (word_add stackpointer
           (word 40),2); memory :> bytes (conn,4); memory :> bytes (word_add
           conn (word 904),8); memory :> bytes (sec,8); memory :> bytes
           (word_add conn (word 1416),24); memory :> bytes (tlsb,36)])`;;

(* tail F *)
let S2N_PGG_TAIL_F_STMT =
 `!(conn:int64) (sec:int64) (mode:int32) (av0:byte) (a_cur:int64)
 (a_ptype:int32) (config:int64) (override:int64) (cpolicy:int64)
 (a_prefs:int64) (a_count:num) (a_sarr:int64) (a_sch:num->int64)
 (a_iana:num->int16) (a_hash:num->int32) (a_alg:num->int32) (a_minv:num->byte)
 (a_maxv:num->byte) (a_lnid:num->int16) (a_curve:num->int64)
 (a_cnid:num->int32) (fflags:byte) (fex6:byte) (fwc6:byte) (fem6:num->int64)
 (fwm6:num->int64) (dc:num->int64) (a_pk:num->int64) (a_ch:num->int64)
 (a_hd:num->int64) (a_hpt:num->int32) (a_hnid:num->int32) (a_ss:(int16)list)
 (pc:num) (returnaddress:int64) (stackpointer:int64) (tga:int64) (tlsb:int64)
 (ea:int64) (el:num) (ev:num) (x29_init:int64) (x19_init:int64)
 (x20_init:int64) (psk:int64) (cv1:byte) (sv1:byte) (htype2:int32) (mn:int32)
 (la:(byte)list) (wire:int64) (flg:int32) (rf:byte) (cp:int64) (ncs:int16)
 (suites:int64) (boost:byte) (v:int16) (e:num->int16) (cs:num->int64)
 (csv:num->num) (svv:num->num) (r:num->int32) (b:num->byte) (cr:num->int32)
 (fs:num->int64) (fc:num->int64) (ciph:num->int64) (rafn:num->int64)
 (cifn:num->int64) (hm:int32) (c1:num) (c2:num) (xa:int64) (mcf:int64)
 (fl8:byte) (csz:int32) (eph:num->byte) (mmf:int64) (ocs:int64) (sn:(byte)list)
 (map:int64) (slf:int64) (tlf:int64) (tl:int64) (tt:int64)
 (mfound:(byte)list->bool) (mdata:(byte)list->int64)
 (mval:(byte)list->(byte)list) (nwf:int64) (dif:int64) (mdf:int64) (duf:int64)
 (szf:int64) (fnf:int64) (xff:int64) (fcf:int64) (mds:num->int64)
 (H:num->(byte)list->(byte)list) (ka:int64) (kl:num)
 (mdr:num->int64->num->(byte)list->bool) (ko:num->K) (mk:num) (xl:num)
 (cap:num) (tbl:int64) (keys:num->(byte)list) (kp:num->int64)
 (mvr:int64#num->num) (win0:num) (win2:num) (flg6:int32) (flg1:int32)
 (res_a:num#int64) (res_v:num#int64) (vmin:byte) (vact:byte) (m:num)
 (ecnt:byte) (ecv:num->int64) (eids:num->int16) (gp:int64) (cid:int16)
 (p0:int64) (p1:int64) (p2:int64) (p3:int64) (d0:int16) (d1:int16) (d2:int16)
 (d3:int16) (idv:num) (cnt:byte) (cc:int64) (x2:int64) (sc:int64) (ckg:int64)
 (skg:int64) (ckm:int64) (skm:int64) (ckc:int64) (scv:int64) (sm:int32)
 (eds:int32) (kd:num) (kv:num->int64->(kex_obj)option).
     aligned 4096 (word pc:int64) /\
     pc + 846976 <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     pc + 1016080 + 205832 <= 2 EXP 64 /\
     (~((word_subword csz (1,16):int16) = word 0) ==> ~(wire = word 0)) /\
     (~(wire = word 0) ==> val wire + (val ((word_subword csz (1,16):int16)) +
       1) * 2 <= 2 EXP 64) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ~(config = word 0) /\ ~(override
       = word 0 /\ cpolicy = word 0) /\ ~(cp = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word 0,1;
       word pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; word pc,846976; word
       (pc + 1016080),205832; ea,el; xa,xl; conn,4280]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (config,552))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping (wire,(val ((word_subword csz (1,16):int16)) + 1) * 2))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])
       /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> contained (word_add (if override
       = word 0 then cpolicy else override) (word 8),8) (word (pc +
       1016080),205832) /\ contained (cp,24) (word (pc + 1016080),205832) /\
       contained (suites,8 * val ncs) (word (pc + 1016080),205832) /\ (forall
       i. i < val ncs ==> ~(cs i = word 0) /\ ~(s2n_sca_eff_gcc13_O2 av0 cs csv
       i = word 0) /\ contained (cs i,104) (word (pc + 1016080),205832) /\
       contained (s2n_sca_eff_gcc13_O2 av0 cs csv i,104) (word (pc +
       1016080),205832) /\ (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
       csv svv i) = word 0) ==> contained (word_add (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 av0 csv svv i)) (word 24),16) (word (pc +
       1016080),205832)) /\ (~(s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
       csv svv i) = word 0) ==> contained (s2n_sca_ra_gcc13_O2
       (s2n_sca_effv_gcc13_O2 av0 csv svv i),8) (word (pc + 1016080),205832)))
       /\ (forall i. i < 36 /\ ~(rafn i = word 0) ==> contained (rafn i,8)
       (word (pc + 1016080),205832))) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> (forall i. i < val ncs ==>
       (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv i) = word 0)
       /\ ~(fs i = word 0) ==> s2n_kex_supported_callback_contract_gcc13_O2 (fs
       i) 512 pc tga tlsb ea el ev (s2n_sca_eff_gcc13_O2 av0 cs csv i)
       (s2n_sca_effv_gcc13_O2 av0 csv svv i) conn c1 (s2n_prch_splice_gcc13_O2
       c2 0 3368 [528,66,S2N_CHV2_FNMC_WIN sn mfound mval win0]) xa 0 0 (r i)
       (b i)) /\ (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv i)
       = word 0) /\ ~(fc i = word 0) ==>
       s2n_kex_configure_callback_contract_gcc13_O2 (fc i) 512 pc tga tlsb ea
       el ev (s2n_sca_eff_gcc13_O2 av0 cs csv i) (s2n_sca_effv_gcc13_O2 av0 csv
       svv i) conn c1 (s2n_prch_splice_gcc13_O2 c2 0 3368
       [528,66,S2N_CHV2_FNMC_WIN sn mfound mval win0]) xa 0 0 (cr i)))) /\
     ~(conn = word 0) /\
     ~(sec = word 0) /\
     ~bit 5 fl8 /\
     65760 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     val conn + 4280 <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; sec,8; tlsb,36] /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el] /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(a_ch t = word
       0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word 65760),65760;
       tlsb,36]))) /\
     ~(config = word 0) /\
     ~(mode = word 1) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36] /\
     ALL (nonoverlapping (conn,4280)) [word (pc + 1016080),205832; ea,el;
       config,552] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 65760),65760) /\
     nonoverlapping (word 0,1) (stackpointer,64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word (pc + 1047856),8; word (pc +
       1048104),8; word (pc + 1147304),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36]) /\
     nonoverlapping (word_sub stackpointer (word 65760),65760) (word pc,846976)
       /\
     (~(conn = word 0) ==> nonoverlapping (conn,4280) (word_sub stackpointer
       (word 65760),65760)) /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; ea,el; word (pc +
       1016080),205832] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(sec = word 0)
       ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36]) /\ (~(config = word 0) ==> ALL (nonoverlapping
       (config,552)) [word_sub stackpointer (word 65760),65760; tlsb,36] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_prefs = word 0) ==>
       ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36]))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\ ALL
       (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8] /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add (a_ch t) (word
       8),8)) [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280;
       sec,8] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])))
       /\
     ALL (nonoverlapping (sec,8)) [config,552] /\
     (forall i. i < val ncs ==> ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       av0 csv svv i) = word (pc + 1030584))) /\
     (forall i. i < val ncs /\ ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       av0 csv svv i) = word 0) ==> S2N_CHV2_STATIC pc (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 av0 csv svv i),1)) /\
     (forall i. i < val ncs ==> val (s2n_sca_eff_gcc13_O2 av0 cs csv i) + 104
       <= 2 EXP 64) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1047848),8; word (pc +
       1147304),1; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc + 1047856),8;
       word (pc + 1047848),8; word (pc + 1147304),1; ea,el] /\
     (~(word_add stackpointer (word 40) = word 0) /\ ~(word_add ocs (word 24) =
       word 0) ==> nonoverlapping (word_add stackpointer (word 40),2) (word
       pc,846976) /\ nonoverlapping (word_add stackpointer (word 40),2) (ea,el)
       /\ nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer
       (word 65760),65760)) /\
     LENGTH la = 2 /\
     ~(word_add ocs (word 24) = word 0) /\
     ~(word_add stackpointer (word 40) = word 0) /\
     nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer (word
       65760),65760) /\
     nonoverlapping (word_add stackpointer (word 40),2) (word_sub stackpointer
       (word 65760),65760) /\
     ALL (nonoverlapping (word_add stackpointer (word 40),2)) [conn,4280;
       sec,8; word_add ocs (word 24),2; ea,el; tlsb,36; word (pc +
       1016080),205832; word pc,846976] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36] /\ (~(a_prefs = word 0) ==> ALL (nonoverlapping
       (a_prefs,16)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36] /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36] /\ (forall i. i < a_count /\ ~(a_sch
       i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add
       (a_ch t) (word 8),8)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36] /\ (~(a_hd t = word 0) ==>
       ALL (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word
       65760),65760; word_add stackpointer (word 40),2; tlsb,36]))) /\
     ALL (nonoverlapping (conn,4280)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760;
       tlsb,36] /\
     ALL (nonoverlapping (word (pc + 1016080),205832)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36] /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36]) /\
     (~(wire = word 0) ==> ALL (nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36]) /\
     s2n_alpns_strlen_contract slf ea el ev /\
     s2n_bctl_tolower_loc_contract tlf ea el ev tl tt /\
     s2n_fcm_lookup_regs_contract_gcc13_O2 pc 4096 tga mcf nwf dif mdf duf szf
       fnf xff fcf mds H ka kl mdr (\m. (ko m,kv m)) tlsb ea el ev /\
     (forall k. mfound k ==> LENGTH (mval k) = 32 /\ nonoverlapping (mdata
       k,32) (word_add conn (word 1440),64)) /\
     (exists i. i < 256 /\ EL i sn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; word (pc + 1047856),8; word (pc +
       1047848),8; word (pc + 1047904),8; word (pc + 1047896),8; word (pc +
       1147304),1; tlsb,36; ea,el; ka,kl; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; word (pc + 1047856),8; word (pc + 1047848),8; word (pc
       + 1047904),8; word (pc + 1047896),8; word (pc + 1147304),1; ea,el;
       ka,kl; conn,4280; config,552] /\
     ALL (nonoverlapping (ka,kl)) [word pc,846976; word (pc + 1016080),205832;
       word (pc + 1047856),8; word (pc + 1047848),8; word (pc + 1047904),8;
       word (pc + 1047896),8; word (pc + 1147304),1; ea,el; conn,4280;
       config,552] /\
     ALL (nonoverlapping (conn,4280)) [word pc,846976; word (pc +
       1016080),205832; word (pc + 1047856),8; word (pc + 1047848),8; word (pc
       + 1047904),8; word (pc + 1047896),8; word (pc + 1147304),1; ea,el] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760] /\ (~(override = word 0 /\ cpolicy =
       word 0) ==> ALL (nonoverlapping ((if override = word 0 then cpolicy else
       override),72)) [word_sub stackpointer (word 65760),65760] /\ (~(a_prefs
       = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer
       (word 65760),65760] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 65760),65760] /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub
       stackpointer (word 65760),65760] /\ ALL (nonoverlapping (word_add
       (a_curve i) (word 4),4)) [word_sub stackpointer (word 65760),65760]))))
       /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760] /\ (~(a_ch t = word 0) ==>
       ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word
       65760),65760]))) /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760] /\
     (~(psk = word 0) ==> nonoverlapping (word_add psk (word 56),4) (word_sub
       stackpointer (word 65760),65760)) /\
     (~(wire = word 0) ==> nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2) (word_sub stackpointer (word 65760),65760)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word 0,1;
       word pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; xa,xl;
       ka,kl] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl; ka,kl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; word pc,846976; word
       (pc + 1016080),205832; ea,el; xa,xl; conn,4280; ka,kl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (config,552))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; ka,kl])
       /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping (wire,(val ((word_subword csz (1,16):int16)) + 1) * 2))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8; ka,kl]) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; sec,8; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; ka,kl] /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(a_ch t
       = word 0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(a_hd t
       = word 0) ==> ALL (nonoverlapping (a_hd t,68)) [word_sub stackpointer
       (word 65760),65760; tlsb,36; ka,kl]))) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552; ka,kl] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552; ka,kl] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el; ka,kl] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36; ka,kl]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36;
       ka,kl]) /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(sec =
       word 0) ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36; ka,kl]) /\ (~(config = word 0) ==> ALL
       (nonoverlapping (config,552)) [word_sub stackpointer (word 65760),65760;
       tlsb,36; ka,kl] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(a_prefs
       = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer
       (word 65760),65760; tlsb,36; ka,kl] /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\
       (forall i. i < a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping
       (a_sch i,56)) [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl]
       /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; ka,kl]))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\
       ALL (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl] /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add (a_ch t)
       (word 8),8)) [word_sub stackpointer (word 65760),65760; tlsb,36;
       conn,4280; sec,8; ka,kl] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping
       (a_hd t,68)) [word_sub stackpointer (word 65760),65760; tlsb,36;
       conn,4280; sec,8; ka,kl]))) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1047848),8; word (pc +
       1147304),1; tlsb,36; ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add stackpointer (word 40),2)) [conn,4280;
       sec,8; word_add ocs (word 24),2; ea,el; tlsb,36; word (pc +
       1016080),205832; word pc,846976; ka,kl] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36; ka,kl] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl] /\ (~(a_prefs = word 0) ==> ALL (nonoverlapping
       (a_prefs,16)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36; ka,kl] /\ ALL (nonoverlapping
       (a_sarr,8 * a_count)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36; ka,kl] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl] /\ ALL (nonoverlapping (word_add (a_curve i)
       (word 4),4)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36; ka,kl])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping
       (word_add (a_ch t) (word 8),8)) [word_sub stackpointer (word
       65760),65760; word_add stackpointer (word 40),2; tlsb,36; ka,kl] /\
       (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36; ka,kl]))) /\
     ALL (nonoverlapping (conn,4280)) [word_sub stackpointer (word
       65760),65760; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760;
       tlsb,36; ka,kl] /\
     ALL (nonoverlapping (word (pc + 1016080),205832)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36; ka,kl]
       /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl]) /\
     (~(wire = word 0) ==> ALL (nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36; ka,kl]) /\
     33 < val av0 /\
     ko mk = ko m /\
     mdr mk = mdr m /\
     vmin = (if val sv1 <= val cv1 then sv1 else cv1) /\
     vact = (if val av0 <= 33 then vmin else av0) /\
     d0 = S2N_CHV2_CURID ecnt ecv eids p0 /\
     d1 = S2N_CHV2_CURID ecnt ecv eids p1 /\
     d2 = S2N_CHV2_CURID ecnt ecv eids p2 /\
     d3 = S2N_CHV2_CURID ecnt ecv eids p3 /\
     cid = S2N_CHV2_CURID ecnt ecv eids cc /\
     s2n_sks_kind_gcc13_O2 ((sc = word 0 <=> skg = word 0) \/ config = word 0
       \/ override = word 0 /\ cpolicy = word 0) ckg ckm skg (~(gp = word 0) /\
       s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt) < val cnt)
       cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt))
       = kd /\
     s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 (s2n_sks_group_gcc13_O2 p0
       p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) = x2 /\
     win2 = S2N_CHV2_FNMC_WIN sn mfound mval win0 /\
     word (s2n_elp_bytes_gcc13_O2 win2 64 1) = fex6 /\
     word (s2n_elp_bytes_gcc13_O2 win2 65 1) = fwc6 /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win2 (8 * t) 8) = fem6
       t) /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win2 (32 + 8 * t) 8) =
       fwm6 t) /\
     flg6 = S2N_CHV2_FNMC_W0 sn mfound flg win0 /\
     flg1 = (if s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
       (1,16):int16))) (word 255) then word_or flg6 (word 8) else flg6) /\
     res_a = s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1,16):int16))
       ncs av0 psk hm fex6 fwc6 fem6 fwm6 dc cs csv svv r b cr fs fc ciph boost
       v rafn cifn e /\
     res_v = s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1,16):int16))
       ncs vmin psk hm fex6 fwc6 fem6 fwm6 dc cs csv svv r b cr fs fc ciph
       boost v rafn cifn e /\
     (forall t. t < 4 ==> (fem6 t = word 0 \/ fem6 t = dc t) /\ (fwm6 t = word
       0 \/ fwm6 t = dc t)) /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760))
       (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) /\
     ALL (nonoverlapping (tlsb,36)) (s2n_map_pieces_gcc13_O2 map cap tbl keys
       kp mdata mval) /\
     ALL (nonoverlapping (ka,kl)) (s2n_map_pieces_gcc13_O2 map cap tbl keys kp
       mdata mval) /\
     ALL (nonoverlapping (conn,4280)) (s2n_map_pieces_gcc13_O2 map cap tbl keys
       kp mdata mval) /\
     ALL (nonoverlapping (stackpointer,64)) [ka,kl] /\
     ALL (nonoverlapping (word_add ocs (word 24),2)) [ka,kl; conn,4280;
       tlsb,36] /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> nonoverlapping (sec,8) (ka,kl))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + 333612) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read (memory :> bytelist (word_add conn (word 2128),256)) s = sn
                 /\
               read (memory :> bytes32 conn) s = flg /\
               read (memory :> bytes64 (word_add conn (word 8))) s = config /\
               read (memory :> bytes64 (word_add config (word 16))) s = map /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes64 (word (pc + 1047848))) s = mmf /\
               read (memory :> bytes64 (word (pc + 1047904))) s = slf /\
               read (memory :> bytes64 (word (pc + 1047896))) s = tlf /\
               read (memory :> bytes64 (word (pc + 1017680 + 8))) s = word (pc
                 + 204304) /\
               read (memory :> bytes64 (word (pc + 1017680 + 16))) s = word (pc
                 + 203940) /\
               read (memory :> bytes64 (word (pc + 1017680 + 24))) s = word (pc
                 + 205392) /\
               read (memory :> bytes64 (word (pc + 1017680 + 48))) s = word (pc
                 + 203680) /\
               read (memory :> bytes (word (pc + 1147232),72)) s =
                 s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64 (word (pc + 1047280))) s = mcf /\
               read (memory :> bytes64 (word (pc + 1047712))) s = nwf /\
               read (memory :> bytes64 (word (pc + 1047704))) s = dif /\
               read (memory :> bytes64 (word (pc + 1046952))) s = mdf /\
               read (memory :> bytes64 (word (pc + 1047984))) s = duf /\
               read (memory :> bytes64 (word (pc + 1048032))) s = szf /\
               read (memory :> bytes64 (word (pc + 1047744))) s = fnf /\
               read (memory :> bytes64 (word (pc + 1047160))) s = xff /\
               read (memory :> bytes64 (word (pc + 1047288))) s = fcf /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes (ka,kl)) s = mk /\
               read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
               read (memory :> bytes64 sec) s = ocs /\
               read (memory :> bytelist (word_add ocs (word 24),2)) s = la /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes64 (word (pc + 1047848))) s = mmf /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
                 x20_init /\
               read (memory :> bytes8 (word_add conn (word 3586))) s = fl8 /\
               read (memory :> bytes64 (word_add conn (word 3512))) s = wire /\
               read (memory :> bytes32 (word_add conn (word 3520))) s = csz /\
               read (memory :> bytes64 (word (pc + 1047280))) s = mcf /\
               read (memory :> bytes64 (word (pc + 1048304))) s = word (pc +
                 1016528) /\
               read (memory :> bytes32 conn) s = flg /\
               read (memory :> bytes8 (word_add conn (word 161))) s = cv1 /\
               read (memory :> bytes8 (word_add conn (word 162))) s = sv1 /\
               read (memory :> bytes8 (word_add conn (word 163))) s = av0 /\
               read (memory :> bytes8 (word_add conn (word 2056))) s = rf /\
               read (memory :> bytes64 (word_add conn (word 8))) s = config /\
               read (memory :> bytes64 (word_add conn (word 16))) s = override
                 /\
               read (memory :> bytes64 (word_add config (word 96))) s = cpolicy
                 /\
               read (memory :> bytes64 (word_add conn (word 1592))) s = psk /\
               s2n_sca_wire_gcc13_O2 wire (word_zx ((word_subword csz
                 (1,16):int16))) (word 2) e s /\
               (~(wire = word 0) ==> read (memory :> bytelist (wire,2)) s =
                 tls_u16 v) /\
               read (memory :> bytes64 (word_add (if override = word 0 then
                 cpolicy else override) (word 8))) s = cp /\
               read (memory :> bytes16 cp) s = ncs /\
               read (memory :> bytes64 (word_add cp (word 8))) s = suites /\
               read (memory :> bytes8 (word_add cp (word 16))) s = boost /\
               (~(psk = word 0) ==> read (memory :> bytes32 (word_add psk (word
                 56))) s = hm) /\
               read (memory :> bytes (word_add conn (word 4),900)) s = c1 /\
               read (memory :> bytes (word_add conn (word 912),3368)) s = c2 /\
               s2n_sca_data_gcc13_O2 pc (val ncs) suites av0 cs csv svv fs fc
                 ciph rafn cifn s /\
               read (memory :> bytes32 (word_add conn (word 92))) s = mode /\
               read (memory :> bytes32 (word_add conn (word 2028))) s = htype2
                 /\
               read (memory :> bytes32 (word_add conn (word 2032))) s = mn /\
               read (memory :> bytes64 (word_add conn (word 1416))) s = a_cur
                 /\
               read (memory :> bytes32 (word_add conn (word 1152))) s = a_ptype
                 /\
               s2n_sig_scheme_list_gcc13_O2 (word_add conn (word 1156)) a_ss s
                 /\
               read (memory :> bytes8 config) s = fflags /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add config
                 (word (24 + 8 * t)))) s = dc t) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
                 bytes64 (word_add (if override = word 0 then cpolicy else
                 override) (word 24))) s = a_prefs /\ (~(a_prefs = word 0) ==>
                 read (memory :> bytes8 a_prefs) s = word a_count /\ read
                 (memory :> bytes64 (word_add a_prefs (word 8))) s = a_sarr /\
                 (forall i. i < a_count ==> read (memory :> bytes64 (word_add
                 a_sarr (word (8 * i)))) s = a_sch i /\ (~(a_sch i = word 0)
                 ==> read (memory :> bytes16 (a_sch i)) s = a_iana i /\ read
                 (memory :> bytes32 (word_add (a_sch i) (word 16))) s = a_hash
                 i /\ read (memory :> bytes32 (word_add (a_sch i) (word 20))) s
                 = a_alg i /\ read (memory :> bytes8 (word_add (a_sch i) (word
                 24))) s = a_minv i /\ read (memory :> bytes8 (word_add (a_sch
                 i) (word 25))) s = a_maxv i /\ read (memory :> bytes16
                 (word_add (a_sch i) (word 26))) s = a_lnid i /\ read (memory
                 :> bytes64 (word_add (a_sch i) (word 32))) s = a_curve i /\
                 read (memory :> bytes32 (word_add (a_curve i) (word 4))) s =
                 a_cnid i)))) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t))) s = a_ch t /\ read (memory :> bytes64 (word_add
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t)) (word 8))) s = a_pk t /\ (~(a_ch t = word 0) ==> read
                 (memory :> bytes64 (word_add (a_ch t) (word 8))) s = a_hd t /\
                 (~(a_hd t = word 0) ==> read (memory :> bytes32 (a_hd t)) s =
                 a_hpt t /\ read (memory :> bytes32 (word_add (a_hd t) (word
                 64))) s = a_hnid t))) /\
               read (memory :> bytes64 (word (pc + 1048568))) s = word (pc +
                 1030584) /\
               read (memory :> bytes64 (word (pc + 1048104))) s = word (pc +
                 1027256) /\
               read (memory :> bytes64 (word (pc + 1048464))) s = word (pc +
                 1027200) /\
               read (memory :> bytes64 (word (pc + 1048280))) s = word (pc +
                 1026864) /\
               read (memory :> bytes64 (word (pc + 1048184))) s = word (pc +
                 1027144) /\
               (forall j. j < val ncs ==> read (memory :> bytes
                 (s2n_sca_eff_gcc13_O2 av0 cs csv j,104)) s =
                 s2n_sca_effv_gcc13_O2 av0 csv svv j) /\
               (forall j. j < val ncs /\ ~(s2n_sca_kex_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 av0 csv svv j) = word 0) ==> read
                 (memory :> bytes8 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
                 av0 csv svv j))) s = eph j) /\
               read (memory :> bytes (word_add conn (word 1440),66)) s = win0
                 /\
               s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s)
          (\s. (exists m1. read (memory :> bytes (ka,kl)) s = m1 /\ ko m1 = ko
                 m) /\
               (exists m1. read (memory :> bytes (ka,kl)) s = m1 /\ kv m1 = kv
                 mk /\ (forall q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1
                 q a bs)) /\
               read PC s = returnaddress /\
               read SP s = word_add stackpointer (word 64) /\
               read X30 s = returnaddress /\
               read X19 s = x19_init /\
               read X20 s = x20_init /\
               read X29 s = x29_init /\
               ((~(HD sn = word 0) /\ read X0 s = word 4294967295) \/ (read
                 (memory :> bytes (word_add conn (word 1440),66)) s = win2 /\
                 (if val cv1 < val sv1 /\ s2n_sca_listed_gcc13_O2 e (val
                 ((word_subword csz (1,16):int16))) (word 22016) then read X0 s
                 = word 4294967295 /\ read (memory :> bytes32 (word_add tlsb
                 (word 32))) s = word 335544336 else if s2n_sca_listed_gcc13_O2
                 e (val ((word_subword csz (1,16):int16))) (word 255) /\ bit 3
                 rf then read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word 335544322 else if FST
                 res_a = 1 then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word 32))) s = word 402653193 else if
                 FST res_a = 2 then read X0 s = word 4294967295 else if FST
                 res_a = 0 then exists j. j < val ncs /\ SND res_a =
                 s2n_sca_eff_gcc13_O2 av0 cs csv j /\ read (memory :> bytes64
                 sec) s = SND res_a /\ read (memory :> bytes32 conn) s = flg1
                 /\ (if (33 < val (s2n_connection_protocol_version_gcc13_O2 av0
                 mode cv1 sv1) /\ bit 4 htype2) /\ (0 < val mn /\ val mn < 2
                 EXP 31) /\ ~(la = tls_u16 (s2n_sca_iana_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 av0 csv svv j))) then read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 32))) s = word 335544322 else if ~(psk = word 0) then read X0
                 s = word 0 else if ~(s2n_prch_sa_err_gcc13_O2 pc av0 mode
                 a_ptype config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss = NONE) then read X0 s = word 4294967295 /\
                 read (memory :> bytes32 (word_add tlsb (word 32))) s = word
                 (s2n_prch_code_gcc13_O2 (s2n_prch_sa_err_gcc13_O2 pc av0 mode
                 a_ptype config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss)) else s2n_prch_sa_stored_gcc13_O2 pc av0
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j) 40 4)) mode a_ptype a_count a_sch a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss (read (memory :> bytes64 (word_add conn (word
                 1416))) s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read (memory
                 :> bytes64 (word_add conn (word 1416))) s) (read (memory :>
                 bytes32 (word_add (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) (word 20))) s) fex6 fwc6 fem6 fwm6 dc tlsb s)
                 else read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word 335544334))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
           X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes (word_sub
           stackpointer (word 4880),4880); memory :> bytes (word_add
           stackpointer (word 40),2); memory :> bytes (conn,4); memory :> bytes
           (word_add conn (word 904),8); memory :> bytes (sec,8); memory :>
           bytes (word_add conn (word 1416),24); memory :> bytes (tlsb,36);
           memory :> bytes (ka,kl); memory :> bytes (word_add conn (word
           1440),66)])`;;

(* tail G *)
let S2N_PGG_TAIL_G_STMT =
 `!(conn:int64) (sec:int64) (mode:int32) (av0:byte) (a_cur:int64)
 (a_ptype:int32) (config:int64) (override:int64) (cpolicy:int64)
 (a_prefs:int64) (a_count:num) (a_sarr:int64) (a_sch:num->int64)
 (a_iana:num->int16) (a_hash:num->int32) (a_alg:num->int32) (a_minv:num->byte)
 (a_maxv:num->byte) (a_lnid:num->int16) (a_curve:num->int64)
 (a_cnid:num->int32) (fflags:byte) (fex6:byte) (fwc6:byte) (fem6:num->int64)
 (fwm6:num->int64) (dc:num->int64) (a_pk:num->int64) (a_ch:num->int64)
 (a_hd:num->int64) (a_hpt:num->int32) (a_hnid:num->int32) (a_ss:(int16)list)
 (pc:num) (returnaddress:int64) (stackpointer:int64) (tga:int64) (tlsb:int64)
 (ea:int64) (el:num) (ev:num) (x29_init:int64) (x19_init:int64)
 (x20_init:int64) (psk:int64) (cv1:byte) (sv1:byte) (htype2:int32) (mn:int32)
 (la:(byte)list) (wire:int64) (flg:int32) (rf:byte) (cp:int64) (ncs:int16)
 (suites:int64) (boost:byte) (v:int16) (e:num->int16) (cs:num->int64)
 (csv:num->num) (svv:num->num) (r:num->int32) (b:num->byte) (cr:num->int32)
 (fs:num->int64) (fc:num->int64) (ciph:num->int64) (rafn:num->int64)
 (cifn:num->int64) (hm:int32) (c1:num) (c2:num) (xa:int64) (mcf:int64)
 (fl8:byte) (csz:int32) (eph:num->byte) (mmf:int64) (ocs:int64) (sn:(byte)list)
 (map:int64) (slf:int64) (tlf:int64) (tl:int64) (tt:int64)
 (mfound:(byte)list->bool) (mdata:(byte)list->int64)
 (mval:(byte)list->(byte)list) (nwf:int64) (dif:int64) (mdf:int64) (duf:int64)
 (szf:int64) (fnf:int64) (xff:int64) (fcf:int64) (mds:num->int64)
 (H:num->(byte)list->(byte)list) (ka:int64) (kl:num)
 (mdr:num->int64->num->(byte)list->bool) (ko:num->K) (mk:num) (minb:byte)
 (xl:num) (cap:num) (tbl:int64) (keys:num->(byte)list) (kp:num->int64)
 (mvr:int64#num->num) (win0:num) (win2:num) (flg6:int32) (flg1:int32)
 (res_a:num#int64) (res_v:num#int64) (vmin:byte) (vact:byte) (m:num)
 (ecnt:byte) (ecv:num->int64) (eids:num->int16) (gp:int64) (cid:int16)
 (p0:int64) (p1:int64) (p2:int64) (p3:int64) (d0:int16) (d1:int16) (d2:int16)
 (d3:int16) (idv:num) (cnt:byte) (cc:int64) (x2:int64) (sc:int64) (ckg:int64)
 (skg:int64) (ckm:int64) (skm:int64) (ckc:int64) (scv:int64) (sm:int32)
 (eds:int32) (kd:num) (kv:num->int64->(kex_obj)option).
     aligned 4096 (word pc:int64) /\
     pc + 846976 <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     pc + 1016080 + 205832 <= 2 EXP 64 /\
     (~((word_subword csz (1,16):int16) = word 0) ==> ~(wire = word 0)) /\
     (~(wire = word 0) ==> val wire + (val ((word_subword csz (1,16):int16)) +
       1) * 2 <= 2 EXP 64) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ~(config = word 0) /\ ~(override
       = word 0 /\ cpolicy = word 0) /\ ~(cp = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word 0,1;
       word pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; word pc,846976; word
       (pc + 1016080),205832; ea,el; xa,xl; conn,4280]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (config,552))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping (wire,(val ((word_subword csz (1,16):int16)) + 1) * 2))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])
       /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> contained (word_add (if override
       = word 0 then cpolicy else override) (word 8),8) (word (pc +
       1016080),205832) /\ contained (cp,24) (word (pc + 1016080),205832) /\
       contained (suites,8 * val ncs) (word (pc + 1016080),205832) /\ (forall
       i. i < val ncs ==> ~(cs i = word 0) /\ ~(s2n_sca_eff_gcc13_O2 av0 cs csv
       i = word 0) /\ contained (cs i,104) (word (pc + 1016080),205832) /\
       contained (s2n_sca_eff_gcc13_O2 av0 cs csv i,104) (word (pc +
       1016080),205832) /\ (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
       csv svv i) = word 0) ==> contained (word_add (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 av0 csv svv i)) (word 24),16) (word (pc +
       1016080),205832)) /\ (~(s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
       csv svv i) = word 0) ==> contained (s2n_sca_ra_gcc13_O2
       (s2n_sca_effv_gcc13_O2 av0 csv svv i),8) (word (pc + 1016080),205832)))
       /\ (forall i. i < 36 /\ ~(rafn i = word 0) ==> contained (rafn i,8)
       (word (pc + 1016080),205832))) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> (forall i. i < val ncs ==>
       (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv i) = word 0)
       /\ ~(fs i = word 0) ==> s2n_kex_supported_callback_contract_gcc13_O2 (fs
       i) 512 pc tga tlsb ea el ev (s2n_sca_eff_gcc13_O2 av0 cs csv i)
       (s2n_sca_effv_gcc13_O2 av0 csv svv i) conn c1 (s2n_prch_splice_gcc13_O2
       c2 0 3368 [528,66,S2N_CHV2_FNMC_WIN sn mfound mval win0]) xa 0 0 (r i)
       (b i)) /\ (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv i)
       = word 0) /\ ~(fc i = word 0) ==>
       s2n_kex_configure_callback_contract_gcc13_O2 (fc i) 512 pc tga tlsb ea
       el ev (s2n_sca_eff_gcc13_O2 av0 cs csv i) (s2n_sca_effv_gcc13_O2 av0 csv
       svv i) conn c1 (s2n_prch_splice_gcc13_O2 c2 0 3368
       [528,66,S2N_CHV2_FNMC_WIN sn mfound mval win0]) xa 0 0 (cr i)))) /\
     ~(conn = word 0) /\
     ~(sec = word 0) /\
     ~bit 5 fl8 /\
     65760 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     val conn + 4280 <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; sec,8; tlsb,36] /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el] /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(a_ch t = word
       0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word 65760),65760;
       tlsb,36]))) /\
     ~(config = word 0) /\
     ~(mode = word 1) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36] /\
     ALL (nonoverlapping (conn,4280)) [word (pc + 1016080),205832; ea,el;
       config,552] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 65760),65760) /\
     nonoverlapping (word 0,1) (stackpointer,64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word (pc + 1047856),8; word (pc +
       1048104),8; word (pc + 1147304),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36]) /\
     nonoverlapping (word_sub stackpointer (word 65760),65760) (word pc,846976)
       /\
     (~(conn = word 0) ==> nonoverlapping (conn,4280) (word_sub stackpointer
       (word 65760),65760)) /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; ea,el; word (pc +
       1016080),205832] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(sec = word 0)
       ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36]) /\ (~(config = word 0) ==> ALL (nonoverlapping
       (config,552)) [word_sub stackpointer (word 65760),65760; tlsb,36] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_prefs = word 0) ==>
       ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36]))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\ ALL
       (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8] /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add (a_ch t) (word
       8),8)) [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280;
       sec,8] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])))
       /\
     ALL (nonoverlapping (sec,8)) [config,552] /\
     (forall i. i < val ncs ==> ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       av0 csv svv i) = word (pc + 1030584))) /\
     (forall i. i < val ncs /\ ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       av0 csv svv i) = word 0) ==> S2N_CHV2_STATIC pc (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 av0 csv svv i),1)) /\
     (forall i. i < val ncs ==> val (s2n_sca_eff_gcc13_O2 av0 cs csv i) + 104
       <= 2 EXP 64) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1047848),8; word (pc +
       1147304),1; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc + 1047856),8;
       word (pc + 1047848),8; word (pc + 1147304),1; ea,el] /\
     (~(word_add stackpointer (word 40) = word 0) /\ ~(word_add ocs (word 24) =
       word 0) ==> nonoverlapping (word_add stackpointer (word 40),2) (word
       pc,846976) /\ nonoverlapping (word_add stackpointer (word 40),2) (ea,el)
       /\ nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer
       (word 65760),65760)) /\
     LENGTH la = 2 /\
     ~(word_add ocs (word 24) = word 0) /\
     ~(word_add stackpointer (word 40) = word 0) /\
     nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer (word
       65760),65760) /\
     nonoverlapping (word_add stackpointer (word 40),2) (word_sub stackpointer
       (word 65760),65760) /\
     ALL (nonoverlapping (word_add stackpointer (word 40),2)) [conn,4280;
       sec,8; word_add ocs (word 24),2; ea,el; tlsb,36; word (pc +
       1016080),205832; word pc,846976] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36] /\ (~(a_prefs = word 0) ==> ALL (nonoverlapping
       (a_prefs,16)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36] /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36] /\ (forall i. i < a_count /\ ~(a_sch
       i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add
       (a_ch t) (word 8),8)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36] /\ (~(a_hd t = word 0) ==>
       ALL (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word
       65760),65760; word_add stackpointer (word 40),2; tlsb,36]))) /\
     ALL (nonoverlapping (conn,4280)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760;
       tlsb,36] /\
     ALL (nonoverlapping (word (pc + 1016080),205832)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36] /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36]) /\
     (~(wire = word 0) ==> ALL (nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36]) /\
     s2n_alpns_strlen_contract slf ea el ev /\
     s2n_bctl_tolower_loc_contract tlf ea el ev tl tt /\
     s2n_fcm_lookup_regs_contract_gcc13_O2 pc 4096 tga mcf nwf dif mdf duf szf
       fnf xff fcf mds H ka kl mdr (\m. (ko m,kv m)) tlsb ea el ev /\
     (forall k. mfound k ==> LENGTH (mval k) = 32 /\ nonoverlapping (mdata
       k,32) (word_add conn (word 1440),64)) /\
     (exists i. i < 256 /\ EL i sn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; word (pc + 1047856),8; word (pc +
       1047848),8; word (pc + 1047904),8; word (pc + 1047896),8; word (pc +
       1147304),1; tlsb,36; ea,el; ka,kl; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; word (pc + 1047856),8; word (pc + 1047848),8; word (pc
       + 1047904),8; word (pc + 1047896),8; word (pc + 1147304),1; ea,el;
       ka,kl; conn,4280; config,552] /\
     ALL (nonoverlapping (ka,kl)) [word pc,846976; word (pc + 1016080),205832;
       word (pc + 1047856),8; word (pc + 1047848),8; word (pc + 1047904),8;
       word (pc + 1047896),8; word (pc + 1147304),1; ea,el; conn,4280;
       config,552] /\
     ALL (nonoverlapping (conn,4280)) [word pc,846976; word (pc +
       1016080),205832; word (pc + 1047856),8; word (pc + 1047848),8; word (pc
       + 1047904),8; word (pc + 1047896),8; word (pc + 1147304),1; ea,el] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760] /\ (~(override = word 0 /\ cpolicy =
       word 0) ==> ALL (nonoverlapping ((if override = word 0 then cpolicy else
       override),72)) [word_sub stackpointer (word 65760),65760] /\ (~(a_prefs
       = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer
       (word 65760),65760] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 65760),65760] /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub
       stackpointer (word 65760),65760] /\ ALL (nonoverlapping (word_add
       (a_curve i) (word 4),4)) [word_sub stackpointer (word 65760),65760]))))
       /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760] /\ (~(a_ch t = word 0) ==>
       ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word
       65760),65760]))) /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760] /\
     (~(psk = word 0) ==> nonoverlapping (word_add psk (word 56),4) (word_sub
       stackpointer (word 65760),65760)) /\
     (~(wire = word 0) ==> nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2) (word_sub stackpointer (word 65760),65760)) /\
     nonoverlapping (word_add ocs (word 24),2) (tlsb,36) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word 0,1;
       word pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; xa,xl;
       ka,kl] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl; ka,kl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; word pc,846976; word
       (pc + 1016080),205832; ea,el; xa,xl; conn,4280; ka,kl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (config,552))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; ka,kl])
       /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping (wire,(val ((word_subword csz (1,16):int16)) + 1) * 2))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8; ka,kl]) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; sec,8; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; ka,kl] /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(a_ch t
       = word 0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(a_hd t
       = word 0) ==> ALL (nonoverlapping (a_hd t,68)) [word_sub stackpointer
       (word 65760),65760; tlsb,36; ka,kl]))) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552; ka,kl] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552; ka,kl] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el; ka,kl] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36; ka,kl]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36;
       ka,kl]) /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(sec =
       word 0) ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36; ka,kl]) /\ (~(config = word 0) ==> ALL
       (nonoverlapping (config,552)) [word_sub stackpointer (word 65760),65760;
       tlsb,36; ka,kl] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(a_prefs
       = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer
       (word 65760),65760; tlsb,36; ka,kl] /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\
       (forall i. i < a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping
       (a_sch i,56)) [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl]
       /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; ka,kl]))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\
       ALL (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl] /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add (a_ch t)
       (word 8),8)) [word_sub stackpointer (word 65760),65760; tlsb,36;
       conn,4280; sec,8; ka,kl] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping
       (a_hd t,68)) [word_sub stackpointer (word 65760),65760; tlsb,36;
       conn,4280; sec,8; ka,kl]))) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1047848),8; word (pc +
       1147304),1; tlsb,36; ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add stackpointer (word 40),2)) [conn,4280;
       sec,8; word_add ocs (word 24),2; ea,el; tlsb,36; word (pc +
       1016080),205832; word pc,846976; ka,kl] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36; ka,kl] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl] /\ (~(a_prefs = word 0) ==> ALL (nonoverlapping
       (a_prefs,16)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36; ka,kl] /\ ALL (nonoverlapping
       (a_sarr,8 * a_count)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36; ka,kl] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl] /\ ALL (nonoverlapping (word_add (a_curve i)
       (word 4),4)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36; ka,kl])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping
       (word_add (a_ch t) (word 8),8)) [word_sub stackpointer (word
       65760),65760; word_add stackpointer (word 40),2; tlsb,36; ka,kl] /\
       (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36; ka,kl]))) /\
     ALL (nonoverlapping (conn,4280)) [word_sub stackpointer (word
       65760),65760; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760;
       tlsb,36; ka,kl] /\
     ALL (nonoverlapping (word (pc + 1016080),205832)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36; ka,kl]
       /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl]) /\
     (~(wire = word 0) ==> ALL (nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36; ka,kl]) /\
     33 < val av0 /\
     ko mk = ko m /\
     mdr mk = mdr m /\
     vmin = (if val sv1 <= val cv1 then sv1 else cv1) /\
     vact = (if val av0 <= 33 then vmin else av0) /\
     d0 = S2N_CHV2_CURID ecnt ecv eids p0 /\
     d1 = S2N_CHV2_CURID ecnt ecv eids p1 /\
     d2 = S2N_CHV2_CURID ecnt ecv eids p2 /\
     d3 = S2N_CHV2_CURID ecnt ecv eids p3 /\
     cid = S2N_CHV2_CURID ecnt ecv eids cc /\
     s2n_sks_kind_gcc13_O2 ((sc = word 0 <=> skg = word 0) \/ config = word 0
       \/ override = word 0 /\ cpolicy = word 0) ckg ckm skg (~(gp = word 0) /\
       s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt) < val cnt)
       cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt))
       = kd /\
     s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 (s2n_sks_group_gcc13_O2 p0
       p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) = x2 /\
     win2 = S2N_CHV2_FNMC_WIN sn mfound mval win0 /\
     word (s2n_elp_bytes_gcc13_O2 win2 64 1) = fex6 /\
     word (s2n_elp_bytes_gcc13_O2 win2 65 1) = fwc6 /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win2 (8 * t) 8) = fem6
       t) /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win2 (32 + 8 * t) 8) =
       fwm6 t) /\
     flg6 = S2N_CHV2_FNMC_W0 sn mfound flg win0 /\
     flg1 = (if s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
       (1,16):int16))) (word 255) then word_or flg6 (word 8) else flg6) /\
     res_a = s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1,16):int16))
       ncs av0 psk hm fex6 fwc6 fem6 fwm6 dc cs csv svv r b cr fs fc ciph boost
       v rafn cifn e /\
     res_v = s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1,16):int16))
       ncs vmin psk hm fex6 fwc6 fem6 fwm6 dc cs csv svv r b cr fs fc ciph
       boost v rafn cifn e /\
     (forall t. t < 4 ==> (fem6 t = word 0 \/ fem6 t = dc t) /\ (fwm6 t = word
       0 \/ fwm6 t = dc t)) /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760))
       (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) /\
     ALL (nonoverlapping (tlsb,36)) (s2n_map_pieces_gcc13_O2 map cap tbl keys
       kp mdata mval) /\
     ALL (nonoverlapping (ka,kl)) (s2n_map_pieces_gcc13_O2 map cap tbl keys kp
       mdata mval) /\
     ALL (nonoverlapping (conn,4280)) (s2n_map_pieces_gcc13_O2 map cap tbl keys
       kp mdata mval) /\
     ALL (nonoverlapping (stackpointer,64)) [ka,kl] /\
     ALL (nonoverlapping (word_add ocs (word 24),2)) [ka,kl; conn,4280;
       tlsb,36] /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> nonoverlapping (sec,8) (ka,kl))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + 333572) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read X0 s = word_zx cv1 /\
               read (memory :> bytes64 (word_add stackpointer (word 48))) s =
                 (if override = word 0 then cpolicy else override) /\
               read (memory :> bytes8 (if override = word 0 then cpolicy else
                 override)) s = minb /\
               read (memory :> bytelist (word_add conn (word 2128),256)) s = sn
                 /\
               read (memory :> bytes32 conn) s = flg /\
               read (memory :> bytes64 (word_add conn (word 8))) s = config /\
               read (memory :> bytes64 (word_add config (word 16))) s = map /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes64 (word (pc + 1047848))) s = mmf /\
               read (memory :> bytes64 (word (pc + 1047904))) s = slf /\
               read (memory :> bytes64 (word (pc + 1047896))) s = tlf /\
               read (memory :> bytes64 (word (pc + 1017680 + 8))) s = word (pc
                 + 204304) /\
               read (memory :> bytes64 (word (pc + 1017680 + 16))) s = word (pc
                 + 203940) /\
               read (memory :> bytes64 (word (pc + 1017680 + 24))) s = word (pc
                 + 205392) /\
               read (memory :> bytes64 (word (pc + 1017680 + 48))) s = word (pc
                 + 203680) /\
               read (memory :> bytes (word (pc + 1147232),72)) s =
                 s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64 (word (pc + 1047280))) s = mcf /\
               read (memory :> bytes64 (word (pc + 1047712))) s = nwf /\
               read (memory :> bytes64 (word (pc + 1047704))) s = dif /\
               read (memory :> bytes64 (word (pc + 1046952))) s = mdf /\
               read (memory :> bytes64 (word (pc + 1047984))) s = duf /\
               read (memory :> bytes64 (word (pc + 1048032))) s = szf /\
               read (memory :> bytes64 (word (pc + 1047744))) s = fnf /\
               read (memory :> bytes64 (word (pc + 1047160))) s = xff /\
               read (memory :> bytes64 (word (pc + 1047288))) s = fcf /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes (ka,kl)) s = mk /\
               read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
               read (memory :> bytes64 sec) s = ocs /\
               read (memory :> bytelist (word_add ocs (word 24),2)) s = la /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
                 x20_init /\
               read (memory :> bytes8 (word_add conn (word 3586))) s = fl8 /\
               read (memory :> bytes64 (word_add conn (word 3512))) s = wire /\
               read (memory :> bytes32 (word_add conn (word 3520))) s = csz /\
               read (memory :> bytes64 (word (pc + 1048304))) s = word (pc +
                 1016528) /\
               read (memory :> bytes8 (word_add conn (word 161))) s = cv1 /\
               read (memory :> bytes8 (word_add conn (word 162))) s = sv1 /\
               read (memory :> bytes8 (word_add conn (word 163))) s = av0 /\
               read (memory :> bytes8 (word_add conn (word 2056))) s = rf /\
               read (memory :> bytes64 (word_add conn (word 16))) s = override
                 /\
               read (memory :> bytes64 (word_add config (word 96))) s = cpolicy
                 /\
               read (memory :> bytes64 (word_add conn (word 1592))) s = psk /\
               s2n_sca_wire_gcc13_O2 wire (word_zx ((word_subword csz
                 (1,16):int16))) (word 2) e s /\
               (~(wire = word 0) ==> read (memory :> bytelist (wire,2)) s =
                 tls_u16 v) /\
               read (memory :> bytes64 (word_add (if override = word 0 then
                 cpolicy else override) (word 8))) s = cp /\
               read (memory :> bytes16 cp) s = ncs /\
               read (memory :> bytes64 (word_add cp (word 8))) s = suites /\
               read (memory :> bytes8 (word_add cp (word 16))) s = boost /\
               (~(psk = word 0) ==> read (memory :> bytes32 (word_add psk (word
                 56))) s = hm) /\
               read (memory :> bytes (word_add conn (word 4),900)) s = c1 /\
               read (memory :> bytes (word_add conn (word 912),3368)) s = c2 /\
               s2n_sca_data_gcc13_O2 pc (val ncs) suites av0 cs csv svv fs fc
                 ciph rafn cifn s /\
               read (memory :> bytes32 (word_add conn (word 92))) s = mode /\
               read (memory :> bytes32 (word_add conn (word 2028))) s = htype2
                 /\
               read (memory :> bytes32 (word_add conn (word 2032))) s = mn /\
               read (memory :> bytes64 (word_add conn (word 1416))) s = a_cur
                 /\
               read (memory :> bytes32 (word_add conn (word 1152))) s = a_ptype
                 /\
               s2n_sig_scheme_list_gcc13_O2 (word_add conn (word 1156)) a_ss s
                 /\
               read (memory :> bytes8 config) s = fflags /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add config
                 (word (24 + 8 * t)))) s = dc t) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
                 bytes64 (word_add (if override = word 0 then cpolicy else
                 override) (word 24))) s = a_prefs /\ (~(a_prefs = word 0) ==>
                 read (memory :> bytes8 a_prefs) s = word a_count /\ read
                 (memory :> bytes64 (word_add a_prefs (word 8))) s = a_sarr /\
                 (forall i. i < a_count ==> read (memory :> bytes64 (word_add
                 a_sarr (word (8 * i)))) s = a_sch i /\ (~(a_sch i = word 0)
                 ==> read (memory :> bytes16 (a_sch i)) s = a_iana i /\ read
                 (memory :> bytes32 (word_add (a_sch i) (word 16))) s = a_hash
                 i /\ read (memory :> bytes32 (word_add (a_sch i) (word 20))) s
                 = a_alg i /\ read (memory :> bytes8 (word_add (a_sch i) (word
                 24))) s = a_minv i /\ read (memory :> bytes8 (word_add (a_sch
                 i) (word 25))) s = a_maxv i /\ read (memory :> bytes16
                 (word_add (a_sch i) (word 26))) s = a_lnid i /\ read (memory
                 :> bytes64 (word_add (a_sch i) (word 32))) s = a_curve i /\
                 read (memory :> bytes32 (word_add (a_curve i) (word 4))) s =
                 a_cnid i)))) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t))) s = a_ch t /\ read (memory :> bytes64 (word_add
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t)) (word 8))) s = a_pk t /\ (~(a_ch t = word 0) ==> read
                 (memory :> bytes64 (word_add (a_ch t) (word 8))) s = a_hd t /\
                 (~(a_hd t = word 0) ==> read (memory :> bytes32 (a_hd t)) s =
                 a_hpt t /\ read (memory :> bytes32 (word_add (a_hd t) (word
                 64))) s = a_hnid t))) /\
               read (memory :> bytes64 (word (pc + 1048568))) s = word (pc +
                 1030584) /\
               read (memory :> bytes64 (word (pc + 1048104))) s = word (pc +
                 1027256) /\
               read (memory :> bytes64 (word (pc + 1048464))) s = word (pc +
                 1027200) /\
               read (memory :> bytes64 (word (pc + 1048280))) s = word (pc +
                 1026864) /\
               read (memory :> bytes64 (word (pc + 1048184))) s = word (pc +
                 1027144) /\
               (forall j. j < val ncs ==> read (memory :> bytes
                 (s2n_sca_eff_gcc13_O2 av0 cs csv j,104)) s =
                 s2n_sca_effv_gcc13_O2 av0 csv svv j) /\
               (forall j. j < val ncs /\ ~(s2n_sca_kex_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 av0 csv svv j) = word 0) ==> read
                 (memory :> bytes8 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
                 av0 csv svv j))) s = eph j) /\
               read (memory :> bytes (word_add conn (word 1440),66)) s = win0
                 /\
               s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s)
          (\s. (exists m1. read (memory :> bytes (ka,kl)) s = m1 /\ ko m1 = ko
                 m) /\
               (exists m1. read (memory :> bytes (ka,kl)) s = m1 /\ kv m1 = kv
                 mk /\ (forall q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1
                 q a bs)) /\
               (if val cv1 < val minb then read PC s = returnaddress /\ read SP
                 s = word_add stackpointer (word 64) /\ read X30 s =
                 returnaddress /\ read X19 s = x19_init /\ read X20 s =
                 x20_init /\ read X29 s = x29_init /\ read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 32))) s = word 335544386 else if s2n_prch_quic_gcc13_O2 flg
                 config fflags /\ val av0 <= 33 then read PC s = returnaddress
                 /\ read SP s = word_add stackpointer (word 64) /\ read X30 s =
                 returnaddress /\ read X19 s = x19_init /\ read X20 s =
                 x20_init /\ read X29 s = x29_init /\ read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 32))) s = word 335544386 else (read PC s = returnaddress /\
                 read SP s = word_add stackpointer (word 64) /\ read X30 s =
                 returnaddress /\ read X19 s = x19_init /\ read X20 s =
                 x20_init /\ read X29 s = x29_init) /\ ((~(HD sn = word 0) /\
                 read X0 s = word 4294967295) \/ (read (memory :> bytes
                 (word_add conn (word 1440),66)) s = win2 /\ (if val cv1 < val
                 sv1 /\ s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 22016) then read X0 s = word 4294967295
                 /\ read (memory :> bytes32 (word_add tlsb (word 32))) s = word
                 335544336 else if s2n_sca_listed_gcc13_O2 e (val
                 ((word_subword csz (1,16):int16))) (word 255) /\ bit 3 rf then
                 read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word 335544322 else if FST
                 res_a = 1 then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word 32))) s = word 402653193 else if
                 FST res_a = 2 then read X0 s = word 4294967295 else if FST
                 res_a = 0 then exists j. j < val ncs /\ SND res_a =
                 s2n_sca_eff_gcc13_O2 av0 cs csv j /\ read (memory :> bytes64
                 sec) s = SND res_a /\ read (memory :> bytes32 conn) s = flg1
                 /\ (if (33 < val (s2n_connection_protocol_version_gcc13_O2 av0
                 mode cv1 sv1) /\ bit 4 htype2) /\ (0 < val mn /\ val mn < 2
                 EXP 31) /\ ~(la = tls_u16 (s2n_sca_iana_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 av0 csv svv j))) then read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 32))) s = word 335544322 else if ~(psk = word 0) then read X0
                 s = word 0 else if ~(s2n_prch_sa_err_gcc13_O2 pc av0 mode
                 a_ptype config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss = NONE) then read X0 s = word 4294967295 /\
                 read (memory :> bytes32 (word_add tlsb (word 32))) s = word
                 (s2n_prch_code_gcc13_O2 (s2n_prch_sa_err_gcc13_O2 pc av0 mode
                 a_ptype config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss)) else s2n_prch_sa_stored_gcc13_O2 pc av0
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j) 40 4)) mode a_ptype a_count a_sch a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss (read (memory :> bytes64 (word_add conn (word
                 1416))) s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read (memory
                 :> bytes64 (word_add conn (word 1416))) s) (read (memory :>
                 bytes32 (word_add (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) (word 20))) s) fex6 fwc6 fem6 fwm6 dc tlsb s)
                 else read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word 335544334)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
           X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes (word_sub
           stackpointer (word 4880),4880); memory :> bytes (word_add
           stackpointer (word 40),2); memory :> bytes (conn,4); memory :> bytes
           (word_add conn (word 904),8); memory :> bytes (sec,8); memory :>
           bytes (word_add conn (word 1416),24); memory :> bytes (word_add conn
           (word 1857),1); memory :> bytes (tlsb,36); memory :> bytes (ka,kl);
           memory :> bytes (word_add conn (word 1440),66)])`;;

(* tail Gp *)
let S2N_PGG_TAIL_GP_STMT =
 `!(conn:int64) (sec:int64) (mode:int32) (av0:byte) (a_cur:int64)
 (a_ptype:int32) (config:int64) (override:int64) (cpolicy:int64)
 (a_prefs:int64) (a_count:num) (a_sarr:int64) (a_sch:num->int64)
 (a_iana:num->int16) (a_hash:num->int32) (a_alg:num->int32) (a_minv:num->byte)
 (a_maxv:num->byte) (a_lnid:num->int16) (a_curve:num->int64)
 (a_cnid:num->int32) (fflags:byte) (fex6:byte) (fwc6:byte) (fem6:num->int64)
 (fwm6:num->int64) (dc:num->int64) (a_pk:num->int64) (a_ch:num->int64)
 (a_hd:num->int64) (a_hpt:num->int32) (a_hnid:num->int32) (a_ss:(int16)list)
 (pc:num) (returnaddress:int64) (stackpointer:int64) (tga:int64) (tlsb:int64)
 (ea:int64) (el:num) (ev:num) (x29_init:int64) (x19_init:int64)
 (x20_init:int64) (psk:int64) (cv1:byte) (sv1:byte) (htype2:int32) (mn:int32)
 (la:(byte)list) (wire:int64) (flg:int32) (rf:byte) (cp:int64) (ncs:int16)
 (suites:int64) (boost:byte) (v:int16) (e:num->int16) (cs:num->int64)
 (csv:num->num) (svv:num->num) (r:num->int32) (b:num->byte) (cr:num->int32)
 (fs:num->int64) (fc:num->int64) (ciph:num->int64) (rafn:num->int64)
 (cifn:num->int64) (hm:int32) (c1:num) (c2:num) (xa:int64) (mcf:int64)
 (fl8:byte) (csz:int32) (eph:num->byte) (mmf:int64) (ocs:int64) (sn:(byte)list)
 (map:int64) (slf:int64) (tlf:int64) (tl:int64) (tt:int64)
 (mfound:(byte)list->bool) (mdata:(byte)list->int64)
 (mval:(byte)list->(byte)list) (nwf:int64) (dif:int64) (mdf:int64) (duf:int64)
 (szf:int64) (fnf:int64) (xff:int64) (fcf:int64) (mds:num->int64)
 (H:num->(byte)list->(byte)list) (ka:int64) (kl:num)
 (mdr:num->int64->num->(byte)list->bool) (ko:num->K) (mk:num) (minb:byte)
 (xl:num) (cap:num) (tbl:int64) (keys:num->(byte)list) (kp:num->int64)
 (mvr:int64#num->num) (win0:num) (win2:num) (flg6:int32) (flg1:int32)
 (res_a:num#int64) (res_v:num#int64) (vmin:byte) (vact:byte) (m:num)
 (ecnt:byte) (ecv:num->int64) (eids:num->int16) (gp:int64) (cid:int16)
 (p0:int64) (p1:int64) (p2:int64) (p3:int64) (d0:int16) (d1:int16) (d2:int16)
 (d3:int16) (idv:num) (cnt:byte) (cc:int64) (x2:int64) (sc:int64) (ckg:int64)
 (skg:int64) (ckm:int64) (skm:int64) (ckc:int64) (scv:int64) (sm:int32)
 (eds:int32) (kd:num) (kv:num->int64->(kex_obj)option).
     aligned 4096 (word pc:int64) /\
     pc + 846976 <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     pc + 1016080 + 205832 <= 2 EXP 64 /\
     (~((word_subword csz (1,16):int16) = word 0) ==> ~(wire = word 0)) /\
     (~(wire = word 0) ==> val wire + (val ((word_subword csz (1,16):int16)) +
       1) * 2 <= 2 EXP 64) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ~(config = word 0) /\ ~(override
       = word 0 /\ cpolicy = word 0) /\ ~(cp = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word 0,1;
       word pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; word pc,846976; word
       (pc + 1016080),205832; ea,el; xa,xl; conn,4280]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (config,552))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping (wire,(val ((word_subword csz (1,16):int16)) + 1) * 2))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])
       /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> contained (word_add (if override
       = word 0 then cpolicy else override) (word 8),8) (word (pc +
       1016080),205832) /\ contained (cp,24) (word (pc + 1016080),205832) /\
       contained (suites,8 * val ncs) (word (pc + 1016080),205832) /\ (forall
       i. i < val ncs ==> ~(cs i = word 0) /\ ~(s2n_sca_eff_gcc13_O2 av0 cs csv
       i = word 0) /\ contained (cs i,104) (word (pc + 1016080),205832) /\
       contained (s2n_sca_eff_gcc13_O2 av0 cs csv i,104) (word (pc +
       1016080),205832) /\ (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
       csv svv i) = word 0) ==> contained (word_add (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 av0 csv svv i)) (word 24),16) (word (pc +
       1016080),205832)) /\ (~(s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
       csv svv i) = word 0) ==> contained (s2n_sca_ra_gcc13_O2
       (s2n_sca_effv_gcc13_O2 av0 csv svv i),8) (word (pc + 1016080),205832)))
       /\ (forall i. i < 36 /\ ~(rafn i = word 0) ==> contained (rafn i,8)
       (word (pc + 1016080),205832))) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> (forall i. i < val ncs ==>
       (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv i) = word 0)
       /\ ~(fs i = word 0) ==> s2n_kex_supported_callback_contract_gcc13_O2 (fs
       i) 512 pc tga tlsb ea el ev (s2n_sca_eff_gcc13_O2 av0 cs csv i)
       (s2n_sca_effv_gcc13_O2 av0 csv svv i) conn c1 (s2n_prch_splice_gcc13_O2
       c2 0 3368 [528,66,S2N_CHV2_FNMC_WIN sn mfound mval win0]) xa 0 0 (r i)
       (b i)) /\ (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv i)
       = word 0) /\ ~(fc i = word 0) ==>
       s2n_kex_configure_callback_contract_gcc13_O2 (fc i) 512 pc tga tlsb ea
       el ev (s2n_sca_eff_gcc13_O2 av0 cs csv i) (s2n_sca_effv_gcc13_O2 av0 csv
       svv i) conn c1 (s2n_prch_splice_gcc13_O2 c2 0 3368
       [528,66,S2N_CHV2_FNMC_WIN sn mfound mval win0]) xa 0 0 (cr i)))) /\
     ~(conn = word 0) /\
     ~(sec = word 0) /\
     ~bit 5 fl8 /\
     65760 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     val conn + 4280 <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; sec,8; tlsb,36] /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el] /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(a_ch t = word
       0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word 65760),65760;
       tlsb,36]))) /\
     ~(config = word 0) /\
     ~(mode = word 1) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36] /\
     ALL (nonoverlapping (conn,4280)) [word (pc + 1016080),205832; ea,el;
       config,552] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 65760),65760) /\
     nonoverlapping (word 0,1) (stackpointer,64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word (pc + 1047856),8; word (pc +
       1048104),8; word (pc + 1147304),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36]) /\
     nonoverlapping (word_sub stackpointer (word 65760),65760) (word pc,846976)
       /\
     (~(conn = word 0) ==> nonoverlapping (conn,4280) (word_sub stackpointer
       (word 65760),65760)) /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; ea,el; word (pc +
       1016080),205832] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(sec = word 0)
       ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36]) /\ (~(config = word 0) ==> ALL (nonoverlapping
       (config,552)) [word_sub stackpointer (word 65760),65760; tlsb,36] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_prefs = word 0) ==>
       ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36]))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\ ALL
       (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8] /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add (a_ch t) (word
       8),8)) [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280;
       sec,8] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])))
       /\
     ALL (nonoverlapping (sec,8)) [config,552] /\
     (forall i. i < val ncs ==> ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       av0 csv svv i) = word (pc + 1030584))) /\
     (forall i. i < val ncs /\ ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       av0 csv svv i) = word 0) ==> S2N_CHV2_STATIC pc (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 av0 csv svv i),1)) /\
     (forall i. i < val ncs ==> val (s2n_sca_eff_gcc13_O2 av0 cs csv i) + 104
       <= 2 EXP 64) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1047848),8; word (pc +
       1147304),1; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc + 1047856),8;
       word (pc + 1047848),8; word (pc + 1147304),1; ea,el] /\
     (~(word_add stackpointer (word 40) = word 0) /\ ~(word_add ocs (word 24) =
       word 0) ==> nonoverlapping (word_add stackpointer (word 40),2) (word
       pc,846976) /\ nonoverlapping (word_add stackpointer (word 40),2) (ea,el)
       /\ nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer
       (word 65760),65760)) /\
     LENGTH la = 2 /\
     ~(word_add ocs (word 24) = word 0) /\
     ~(word_add stackpointer (word 40) = word 0) /\
     nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer (word
       65760),65760) /\
     nonoverlapping (word_add stackpointer (word 40),2) (word_sub stackpointer
       (word 65760),65760) /\
     ALL (nonoverlapping (word_add stackpointer (word 40),2)) [conn,4280;
       sec,8; word_add ocs (word 24),2; ea,el; tlsb,36; word (pc +
       1016080),205832; word pc,846976] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36] /\ (~(a_prefs = word 0) ==> ALL (nonoverlapping
       (a_prefs,16)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36] /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36] /\ (forall i. i < a_count /\ ~(a_sch
       i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add
       (a_ch t) (word 8),8)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36] /\ (~(a_hd t = word 0) ==>
       ALL (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word
       65760),65760; word_add stackpointer (word 40),2; tlsb,36]))) /\
     ALL (nonoverlapping (conn,4280)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760;
       tlsb,36] /\
     ALL (nonoverlapping (word (pc + 1016080),205832)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36] /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36]) /\
     (~(wire = word 0) ==> ALL (nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36]) /\
     s2n_alpns_strlen_contract slf ea el ev /\
     s2n_bctl_tolower_loc_contract tlf ea el ev tl tt /\
     s2n_fcm_lookup_regs_contract_gcc13_O2 pc 4096 tga mcf nwf dif mdf duf szf
       fnf xff fcf mds H ka kl mdr (\m. (ko m,kv m)) tlsb ea el ev /\
     (forall k. mfound k ==> LENGTH (mval k) = 32 /\ nonoverlapping (mdata
       k,32) (word_add conn (word 1440),64)) /\
     (exists i. i < 256 /\ EL i sn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; word (pc + 1047856),8; word (pc +
       1047848),8; word (pc + 1047904),8; word (pc + 1047896),8; word (pc +
       1147304),1; tlsb,36; ea,el; ka,kl; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; word (pc + 1047856),8; word (pc + 1047848),8; word (pc
       + 1047904),8; word (pc + 1047896),8; word (pc + 1147304),1; ea,el;
       ka,kl; conn,4280; config,552] /\
     ALL (nonoverlapping (ka,kl)) [word pc,846976; word (pc + 1016080),205832;
       word (pc + 1047856),8; word (pc + 1047848),8; word (pc + 1047904),8;
       word (pc + 1047896),8; word (pc + 1147304),1; ea,el; conn,4280;
       config,552] /\
     ALL (nonoverlapping (conn,4280)) [word pc,846976; word (pc +
       1016080),205832; word (pc + 1047856),8; word (pc + 1047848),8; word (pc
       + 1047904),8; word (pc + 1047896),8; word (pc + 1147304),1; ea,el] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760] /\ (~(override = word 0 /\ cpolicy =
       word 0) ==> ALL (nonoverlapping ((if override = word 0 then cpolicy else
       override),72)) [word_sub stackpointer (word 65760),65760] /\ (~(a_prefs
       = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer
       (word 65760),65760] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 65760),65760] /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub
       stackpointer (word 65760),65760] /\ ALL (nonoverlapping (word_add
       (a_curve i) (word 4),4)) [word_sub stackpointer (word 65760),65760]))))
       /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760] /\ (~(a_ch t = word 0) ==>
       ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word
       65760),65760]))) /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760] /\
     (~(psk = word 0) ==> nonoverlapping (word_add psk (word 56),4) (word_sub
       stackpointer (word 65760),65760)) /\
     (~(wire = word 0) ==> nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2) (word_sub stackpointer (word 65760),65760)) /\
     nonoverlapping (word_add ocs (word 24),2) (tlsb,36) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word 0,1;
       word pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; xa,xl;
       ka,kl] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl; ka,kl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; word pc,846976; word
       (pc + 1016080),205832; ea,el; xa,xl; conn,4280; ka,kl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (config,552))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; ka,kl])
       /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping (wire,(val ((word_subword csz (1,16):int16)) + 1) * 2))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8; ka,kl]) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; sec,8; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; ka,kl] /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(a_ch t
       = word 0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(a_hd t
       = word 0) ==> ALL (nonoverlapping (a_hd t,68)) [word_sub stackpointer
       (word 65760),65760; tlsb,36; ka,kl]))) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552; ka,kl] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552; ka,kl] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el; ka,kl] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36; ka,kl]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36;
       ka,kl]) /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(sec =
       word 0) ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36; ka,kl]) /\ (~(config = word 0) ==> ALL
       (nonoverlapping (config,552)) [word_sub stackpointer (word 65760),65760;
       tlsb,36; ka,kl] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(a_prefs
       = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer
       (word 65760),65760; tlsb,36; ka,kl] /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\
       (forall i. i < a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping
       (a_sch i,56)) [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl]
       /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; ka,kl]))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\
       ALL (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl] /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add (a_ch t)
       (word 8),8)) [word_sub stackpointer (word 65760),65760; tlsb,36;
       conn,4280; sec,8; ka,kl] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping
       (a_hd t,68)) [word_sub stackpointer (word 65760),65760; tlsb,36;
       conn,4280; sec,8; ka,kl]))) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1047848),8; word (pc +
       1147304),1; tlsb,36; ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add stackpointer (word 40),2)) [conn,4280;
       sec,8; word_add ocs (word 24),2; ea,el; tlsb,36; word (pc +
       1016080),205832; word pc,846976; ka,kl] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36; ka,kl] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl] /\ (~(a_prefs = word 0) ==> ALL (nonoverlapping
       (a_prefs,16)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36; ka,kl] /\ ALL (nonoverlapping
       (a_sarr,8 * a_count)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36; ka,kl] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl] /\ ALL (nonoverlapping (word_add (a_curve i)
       (word 4),4)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36; ka,kl])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping
       (word_add (a_ch t) (word 8),8)) [word_sub stackpointer (word
       65760),65760; word_add stackpointer (word 40),2; tlsb,36; ka,kl] /\
       (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36; ka,kl]))) /\
     ALL (nonoverlapping (conn,4280)) [word_sub stackpointer (word
       65760),65760; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760;
       tlsb,36; ka,kl] /\
     ALL (nonoverlapping (word (pc + 1016080),205832)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36; ka,kl]
       /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl]) /\
     (~(wire = word 0) ==> ALL (nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36; ka,kl]) /\
     33 < val av0 /\
     ko mk = ko m /\
     mdr mk = mdr m /\
     vmin = (if val sv1 <= val cv1 then sv1 else cv1) /\
     vact = (if val av0 <= 33 then vmin else av0) /\
     d0 = S2N_CHV2_CURID ecnt ecv eids p0 /\
     d1 = S2N_CHV2_CURID ecnt ecv eids p1 /\
     d2 = S2N_CHV2_CURID ecnt ecv eids p2 /\
     d3 = S2N_CHV2_CURID ecnt ecv eids p3 /\
     cid = S2N_CHV2_CURID ecnt ecv eids cc /\
     s2n_sks_kind_gcc13_O2 ((sc = word 0 <=> skg = word 0) \/ config = word 0
       \/ override = word 0 /\ cpolicy = word 0) ckg ckm skg (~(gp = word 0) /\
       s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt) < val cnt)
       cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt))
       = kd /\
     s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 (s2n_sks_group_gcc13_O2 p0
       p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) = x2 /\
     win2 = S2N_CHV2_FNMC_WIN sn mfound mval win0 /\
     word (s2n_elp_bytes_gcc13_O2 win2 64 1) = fex6 /\
     word (s2n_elp_bytes_gcc13_O2 win2 65 1) = fwc6 /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win2 (8 * t) 8) = fem6
       t) /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win2 (32 + 8 * t) 8) =
       fwm6 t) /\
     flg6 = S2N_CHV2_FNMC_W0 sn mfound flg win0 /\
     flg1 = (if s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
       (1,16):int16))) (word 255) then word_or flg6 (word 8) else flg6) /\
     res_a = s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1,16):int16))
       ncs av0 psk hm fex6 fwc6 fem6 fwm6 dc cs csv svv r b cr fs fc ciph boost
       v rafn cifn e /\
     res_v = s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1,16):int16))
       ncs vmin psk hm fex6 fwc6 fem6 fwm6 dc cs csv svv r b cr fs fc ciph
       boost v rafn cifn e /\
     (forall t. t < 4 ==> (fem6 t = word 0 \/ fem6 t = dc t) /\ (fwm6 t = word
       0 \/ fwm6 t = dc t)) /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760))
       (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) /\
     ALL (nonoverlapping (tlsb,36)) (s2n_map_pieces_gcc13_O2 map cap tbl keys
       kp mdata mval) /\
     ALL (nonoverlapping (ka,kl)) (s2n_map_pieces_gcc13_O2 map cap tbl keys kp
       mdata mval) /\
     ALL (nonoverlapping (conn,4280)) (s2n_map_pieces_gcc13_O2 map cap tbl keys
       kp mdata mval) /\
     ALL (nonoverlapping (stackpointer,64)) [ka,kl] /\
     ALL (nonoverlapping (word_add ocs (word 24),2)) [ka,kl; conn,4280;
       tlsb,36] /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> nonoverlapping (sec,8) (ka,kl))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + 333572) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read X0 s = word_zx cv1 /\
               read (memory :> bytes64 (word_add stackpointer (word 48))) s =
                 (if override = word 0 then cpolicy else override) /\
               read (memory :> bytes8 (if override = word 0 then cpolicy else
                 override)) s = minb /\
               read (memory :> bytelist (word_add conn (word 2128),256)) s = sn
                 /\
               read (memory :> bytes32 conn) s = flg /\
               read (memory :> bytes64 (word_add conn (word 8))) s = config /\
               read (memory :> bytes64 (word_add config (word 16))) s = map /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes64 (word (pc + 1047848))) s = mmf /\
               read (memory :> bytes64 (word (pc + 1047904))) s = slf /\
               read (memory :> bytes64 (word (pc + 1047896))) s = tlf /\
               read (memory :> bytes64 (word (pc + 1017680 + 8))) s = word (pc
                 + 204304) /\
               read (memory :> bytes64 (word (pc + 1017680 + 16))) s = word (pc
                 + 203940) /\
               read (memory :> bytes64 (word (pc + 1017680 + 24))) s = word (pc
                 + 205392) /\
               read (memory :> bytes64 (word (pc + 1017680 + 48))) s = word (pc
                 + 203680) /\
               read (memory :> bytes (word (pc + 1147232),72)) s =
                 s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64 (word (pc + 1047280))) s = mcf /\
               read (memory :> bytes64 (word (pc + 1047712))) s = nwf /\
               read (memory :> bytes64 (word (pc + 1047704))) s = dif /\
               read (memory :> bytes64 (word (pc + 1046952))) s = mdf /\
               read (memory :> bytes64 (word (pc + 1047984))) s = duf /\
               read (memory :> bytes64 (word (pc + 1048032))) s = szf /\
               read (memory :> bytes64 (word (pc + 1047744))) s = fnf /\
               read (memory :> bytes64 (word (pc + 1047160))) s = xff /\
               read (memory :> bytes64 (word (pc + 1047288))) s = fcf /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes (ka,kl)) s = mk /\
               read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
               read (memory :> bytes64 sec) s = ocs /\
               read (memory :> bytelist (word_add ocs (word 24),2)) s = la /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
                 x20_init /\
               read (memory :> bytes8 (word_add conn (word 3586))) s = fl8 /\
               read (memory :> bytes64 (word_add conn (word 3512))) s = wire /\
               read (memory :> bytes32 (word_add conn (word 3520))) s = csz /\
               read (memory :> bytes64 (word (pc + 1048304))) s = word (pc +
                 1016528) /\
               read (memory :> bytes8 (word_add conn (word 161))) s = cv1 /\
               read (memory :> bytes8 (word_add conn (word 162))) s = sv1 /\
               read (memory :> bytes8 (word_add conn (word 163))) s = av0 /\
               read (memory :> bytes8 (word_add conn (word 2056))) s = rf /\
               read (memory :> bytes64 (word_add conn (word 16))) s = override
                 /\
               read (memory :> bytes64 (word_add config (word 96))) s = cpolicy
                 /\
               read (memory :> bytes64 (word_add conn (word 1592))) s = psk /\
               s2n_sca_wire_gcc13_O2 wire (word_zx ((word_subword csz
                 (1,16):int16))) (word 2) e s /\
               (~(wire = word 0) ==> read (memory :> bytelist (wire,2)) s =
                 tls_u16 v) /\
               read (memory :> bytes64 (word_add (if override = word 0 then
                 cpolicy else override) (word 8))) s = cp /\
               read (memory :> bytes16 cp) s = ncs /\
               read (memory :> bytes64 (word_add cp (word 8))) s = suites /\
               read (memory :> bytes8 (word_add cp (word 16))) s = boost /\
               (~(psk = word 0) ==> read (memory :> bytes32 (word_add psk (word
                 56))) s = hm) /\
               read (memory :> bytes (word_add conn (word 4),900)) s = c1 /\
               read (memory :> bytes (word_add conn (word 912),3368)) s = c2 /\
               s2n_sca_data_gcc13_O2 pc (val ncs) suites av0 cs csv svv fs fc
                 ciph rafn cifn s /\
               read (memory :> bytes32 (word_add conn (word 92))) s = mode /\
               read (memory :> bytes32 (word_add conn (word 2028))) s = htype2
                 /\
               read (memory :> bytes32 (word_add conn (word 2032))) s = mn /\
               read (memory :> bytes64 (word_add conn (word 1416))) s = a_cur
                 /\
               read (memory :> bytes32 (word_add conn (word 1152))) s = a_ptype
                 /\
               s2n_sig_scheme_list_gcc13_O2 (word_add conn (word 1156)) a_ss s
                 /\
               read (memory :> bytes8 config) s = fflags /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add config
                 (word (24 + 8 * t)))) s = dc t) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
                 bytes64 (word_add (if override = word 0 then cpolicy else
                 override) (word 24))) s = a_prefs /\ (~(a_prefs = word 0) ==>
                 read (memory :> bytes8 a_prefs) s = word a_count /\ read
                 (memory :> bytes64 (word_add a_prefs (word 8))) s = a_sarr /\
                 (forall i. i < a_count ==> read (memory :> bytes64 (word_add
                 a_sarr (word (8 * i)))) s = a_sch i /\ (~(a_sch i = word 0)
                 ==> read (memory :> bytes16 (a_sch i)) s = a_iana i /\ read
                 (memory :> bytes32 (word_add (a_sch i) (word 16))) s = a_hash
                 i /\ read (memory :> bytes32 (word_add (a_sch i) (word 20))) s
                 = a_alg i /\ read (memory :> bytes8 (word_add (a_sch i) (word
                 24))) s = a_minv i /\ read (memory :> bytes8 (word_add (a_sch
                 i) (word 25))) s = a_maxv i /\ read (memory :> bytes16
                 (word_add (a_sch i) (word 26))) s = a_lnid i /\ read (memory
                 :> bytes64 (word_add (a_sch i) (word 32))) s = a_curve i /\
                 read (memory :> bytes32 (word_add (a_curve i) (word 4))) s =
                 a_cnid i)))) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t))) s = a_ch t /\ read (memory :> bytes64 (word_add
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t)) (word 8))) s = a_pk t /\ (~(a_ch t = word 0) ==> read
                 (memory :> bytes64 (word_add (a_ch t) (word 8))) s = a_hd t /\
                 (~(a_hd t = word 0) ==> read (memory :> bytes32 (a_hd t)) s =
                 a_hpt t /\ read (memory :> bytes32 (word_add (a_hd t) (word
                 64))) s = a_hnid t))) /\
               read (memory :> bytes64 (word (pc + 1048568))) s = word (pc +
                 1030584) /\
               read (memory :> bytes64 (word (pc + 1048104))) s = word (pc +
                 1027256) /\
               read (memory :> bytes64 (word (pc + 1048464))) s = word (pc +
                 1027200) /\
               read (memory :> bytes64 (word (pc + 1048280))) s = word (pc +
                 1026864) /\
               read (memory :> bytes64 (word (pc + 1048184))) s = word (pc +
                 1027144) /\
               (forall j. j < val ncs ==> read (memory :> bytes
                 (s2n_sca_eff_gcc13_O2 av0 cs csv j,104)) s =
                 s2n_sca_effv_gcc13_O2 av0 csv svv j) /\
               (forall j. j < val ncs /\ ~(s2n_sca_kex_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 av0 csv svv j) = word 0) ==> read
                 (memory :> bytes8 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
                 av0 csv svv j))) s = eph j) /\
               read (memory :> bytes (word_add conn (word 1440),66)) s = win0
                 /\
               s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s)
          (\s. (exists m1. read (memory :> bytes (ka,kl)) s = m1 /\ ko m1 = ko
                 m) /\
               (exists m1. read (memory :> bytes (ka,kl)) s = m1 /\ kv m1 = kv
                 mk /\ (forall q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1
                 q a bs)) /\
               (if val cv1 < val minb then read PC s = returnaddress /\ read SP
                 s = word_add stackpointer (word 64) /\ read X30 s =
                 returnaddress /\ read X19 s = x19_init /\ read X20 s =
                 x20_init /\ read X29 s = x29_init /\ read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 32))) s = word 335544386 else if s2n_prch_quic_gcc13_O2 flg
                 config fflags /\ val av0 <= 33 then read PC s = returnaddress
                 /\ read SP s = word_add stackpointer (word 64) /\ read X30 s =
                 returnaddress /\ read X19 s = x19_init /\ read X20 s =
                 x20_init /\ read X29 s = x29_init /\ read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 32))) s = word 335544386 else (read PC s = returnaddress /\
                 read SP s = word_add stackpointer (word 64) /\ read X30 s =
                 returnaddress /\ read X19 s = x19_init /\ read X20 s =
                 x20_init /\ read X29 s = x29_init) /\ S2N_CHV2_PIECES conn c1
                 c2 s /\ (~(HD sn = word 0) /\ read X0 s = word 4294967295 \/
                 read (memory :> bytes (word_add conn (word 1440),66)) s = win2
                 /\ (if val cv1 < val sv1 /\ s2n_sca_listed_gcc13_O2 e (val
                 ((word_subword csz (1,16):int16))) (word 22016) then read X0 s
                 = word 4294967295 /\ read (memory :> bytes32 (word_add tlsb
                 (word 32))) s = word 335544336 else if s2n_sca_listed_gcc13_O2
                 e (val ((word_subword csz (1,16):int16))) (word 255) /\ bit 3
                 rf then read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word 335544322 else if FST
                 res_a = 1 then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word 32))) s = word 402653193 else if
                 FST res_a = 2 then read X0 s = word 4294967295 else if FST
                 res_a = 0 then exists j. j < val ncs /\ SND res_a =
                 s2n_sca_eff_gcc13_O2 av0 cs csv j /\ read (memory :> bytes64
                 sec) s = SND res_a /\ read (memory :> bytes32 conn) s = flg1
                 /\ (if (33 < val (s2n_connection_protocol_version_gcc13_O2 av0
                 mode cv1 sv1) /\ bit 4 htype2) /\ (0 < val mn /\ val mn < 2
                 EXP 31) /\ ~(la = tls_u16 (s2n_sca_iana_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 av0 csv svv j))) then read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 32))) s = word 335544322 else if ~(psk = word 0) then read X0
                 s = word 0 else if ~(s2n_prch_sa_err_gcc13_O2 pc av0 mode
                 a_ptype config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss = NONE) then read X0 s = word 4294967295 /\
                 read (memory :> bytes32 (word_add tlsb (word 32))) s = word
                 (s2n_prch_code_gcc13_O2 (s2n_prch_sa_err_gcc13_O2 pc av0 mode
                 a_ptype config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss)) else s2n_prch_sa_stored_gcc13_O2 pc av0
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j) 40 4)) mode a_ptype a_count a_sch a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss (read (memory :> bytes64 (word_add conn (word
                 1416))) s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read (memory
                 :> bytes64 (word_add conn (word 1416))) s) (read (memory :>
                 bytes32 (word_add (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) (word 20))) s) fex6 fwc6 fem6 fwm6 dc tlsb s)
                 else read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word 335544334))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
           X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes (word_sub
           stackpointer (word 4880),4880); memory :> bytes (word_add
           stackpointer (word 40),2); memory :> bytes (conn,4); memory :> bytes
           (word_add conn (word 904),8); memory :> bytes (sec,8); memory :>
           bytes (word_add conn (word 1416),24); memory :> bytes (word_add conn
           (word 1857),1); memory :> bytes (tlsb,36); memory :> bytes (ka,kl);
           memory :> bytes (word_add conn (word 1440),66)])`;;

(* tail H *)
let S2N_PGG_TAIL_H_STMT =
 `!(conn:int64) (sec:int64) (mode:int32) (a_cur:int64) (a_ptype:int32)
 (config:int64) (override:int64) (cpolicy:int64) (a_prefs:int64) (a_count:num)
 (a_sarr:int64) (a_sch:num->int64) (a_iana:num->int16) (a_hash:num->int32)
 (a_alg:num->int32) (a_minv:num->byte) (a_maxv:num->byte) (a_lnid:num->int16)
 (a_curve:num->int64) (a_cnid:num->int32) (fflags:byte) (fex6:byte) (fwc6:byte)
 (fem6:num->int64) (fwm6:num->int64) (dc:num->int64) (a_pk:num->int64)
 (a_ch:num->int64) (a_hd:num->int64) (a_hpt:num->int32) (a_hnid:num->int32)
 (a_ss:(int16)list) (pc:num) (returnaddress:int64) (stackpointer:int64)
 (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num) (x29_init:int64)
 (x19_init:int64) (x20_init:int64) (psk:int64) (cv1:byte) (sv1:byte)
 (htype2:int32) (mn:int32) (la:(byte)list) (wire:int64) (flg:int32) (rf:byte)
 (cp:int64) (ncs:int16) (suites:int64) (boost:byte) (v:int16) (e:num->int16)
 (cs:num->int64) (csv:num->num) (svv:num->num) (r:num->int32) (b:num->byte)
 (cr:num->int32) (fs:num->int64) (fc:num->int64) (ciph:num->int64)
 (rafn:num->int64) (cifn:num->int64) (hm:int32) (c1:num) (c2:num) (xa:int64)
 (mcf:int64) (fl8:byte) (csz:int32) (eph:num->byte) (mmf:int64) (ocs:int64)
 (sn:(byte)list) (map:int64) (slf:int64) (tlf:int64) (tl:int64) (tt:int64)
 (mfound:(byte)list->bool) (mdata:(byte)list->int64)
 (mval:(byte)list->(byte)list) (nwf:int64) (dif:int64) (mdf:int64) (duf:int64)
 (szf:int64) (fnf:int64) (xff:int64) (fcf:int64) (mds:num->int64)
 (H:num->(byte)list->(byte)list) (ka:int64) (kl:num)
 (mdr:num->int64->num->(byte)list->bool) (ko:num->K) (mk:num) (minb:byte)
 (av0:byte) (sm:int32) (eds:int32) (sc:int64) (skg:int64) (skm:int64)
 (scv:int64) (cc:int64) (ckg:int64) (ckm:int64) (ckc:int64) (gp:int64)
 (cnt:byte) (ids:int64) (idv:num) (p0:int64) (p1:int64) (p2:int64) (p3:int64)
 (d0:int16) (d1:int16) (d2:int16) (d3:int16) (cid:int16) (kd:num) (x2:int64)
 (xl:num) (cap:num) (tbl:int64) (keys:num->(byte)list) (kp:num->int64)
 (mvr:int64#num->num) (win0:num) (win2:num) (flg6:int32) (flg1:int32)
 (res_a:num#int64) (res_v:num#int64) (vmin:byte) (vact:byte) (m:num)
 (ecnt:byte) (ecv:num->int64) (eids:num->int16)
 (kv:num->int64->(kex_obj)option).
     aligned 4096 (word pc:int64) /\
     pc + 846976 <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     pc + 1016080 + 205832 <= 2 EXP 64 /\
     (~((word_subword csz (1,16):int16) = word 0) ==> ~(wire = word 0)) /\
     (~(wire = word 0) ==> val wire + (val ((word_subword csz (1,16):int16)) +
       1) * 2 <= 2 EXP 64) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ~(config = word 0) /\ ~(override
       = word 0 /\ cpolicy = word 0) /\ ~(cp = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word 0,1;
       word pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; word pc,846976; word
       (pc + 1016080),205832; ea,el; xa,xl; conn,4280]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (config,552))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping (wire,(val ((word_subword csz (1,16):int16)) + 1) * 2))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])
       /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> contained (word_add (if override
       = word 0 then cpolicy else override) (word 8),8) (word (pc +
       1016080),205832) /\ contained (cp,24) (word (pc + 1016080),205832) /\
       contained (suites,8 * val ncs) (word (pc + 1016080),205832) /\ (forall
       i. i < val ncs ==> ~(cs i = word 0) /\ ~(s2n_sca_eff_gcc13_O2 av0 cs csv
       i = word 0) /\ contained (cs i,104) (word (pc + 1016080),205832) /\
       contained (s2n_sca_eff_gcc13_O2 av0 cs csv i,104) (word (pc +
       1016080),205832) /\ (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
       csv svv i) = word 0) ==> contained (word_add (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 av0 csv svv i)) (word 24),16) (word (pc +
       1016080),205832)) /\ (~(s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
       csv svv i) = word 0) ==> contained (s2n_sca_ra_gcc13_O2
       (s2n_sca_effv_gcc13_O2 av0 csv svv i),8) (word (pc + 1016080),205832)))
       /\ (forall i. i < 36 /\ ~(rafn i = word 0) ==> contained (rafn i,8)
       (word (pc + 1016080),205832))) /\
     ~(conn = word 0) /\
     ~(sec = word 0) /\
     ~bit 5 fl8 /\
     65760 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     val conn + 4280 <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; sec,8; tlsb,36] /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; ea,el] /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(a_ch t = word
       0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word 65760),65760;
       tlsb,36]))) /\
     ~(config = word 0) /\
     ~(mode = word 1) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36] /\
     ALL (nonoverlapping (conn,4280)) [word (pc + 1016080),205832; ea,el;
       config,552] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 65760),65760) /\
     nonoverlapping (word 0,1) (stackpointer,64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word (pc + 1047856),8; word (pc +
       1048104),8; word (pc + 1147304),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36]) /\
     nonoverlapping (word_sub stackpointer (word 65760),65760) (word pc,846976)
       /\
     (~(conn = word 0) ==> nonoverlapping (conn,4280) (word_sub stackpointer
       (word 65760),65760)) /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; ea,el; word (pc +
       1016080),205832] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36] /\ (~(sec = word 0)
       ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36]) /\ (~(config = word 0) ==> ALL (nonoverlapping
       (config,552)) [word_sub stackpointer (word 65760),65760; tlsb,36] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36] /\ (~(a_prefs = word 0) ==>
       ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; tlsb,36] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36]))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\ ALL
       (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8] /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8] /\
       (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add (a_ch t) (word
       8),8)) [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280;
       sec,8] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8])))
       /\
     ALL (nonoverlapping (sec,8)) [config,552] /\
     (forall i. i < val ncs ==> ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       av0 csv svv i) = word (pc + 1030584))) /\
     (forall i. i < val ncs /\ ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       av0 csv svv i) = word 0) ==> S2N_CHV2_STATIC pc (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 av0 csv svv i),1)) /\
     (forall i. i < val ncs ==> val (s2n_sca_eff_gcc13_O2 av0 cs csv i) + 104
       <= 2 EXP 64) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1047848),8; word (pc +
       1147304),1; tlsb,36; ea,el] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc + 1047856),8;
       word (pc + 1047848),8; word (pc + 1147304),1; ea,el] /\
     (~(word_add stackpointer (word 40) = word 0) /\ ~(word_add ocs (word 24) =
       word 0) ==> nonoverlapping (word_add stackpointer (word 40),2) (word
       pc,846976) /\ nonoverlapping (word_add stackpointer (word 40),2) (ea,el)
       /\ nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer
       (word 65760),65760)) /\
     LENGTH la = 2 /\
     ~(word_add ocs (word 24) = word 0) /\
     ~(word_add stackpointer (word 40) = word 0) /\
     nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer (word
       65760),65760) /\
     nonoverlapping (word_add stackpointer (word 40),2) (word_sub stackpointer
       (word 65760),65760) /\
     ALL (nonoverlapping (word_add stackpointer (word 40),2)) [conn,4280;
       sec,8; word_add ocs (word 24),2; ea,el; tlsb,36; word (pc +
       1016080),205832; word pc,846976] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36] /\ (~(a_prefs = word 0) ==> ALL (nonoverlapping
       (a_prefs,16)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36] /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36] /\ (forall i. i < a_count /\ ~(a_sch
       i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add
       (a_ch t) (word 8),8)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36] /\ (~(a_hd t = word 0) ==>
       ALL (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word
       65760),65760; word_add stackpointer (word 40),2; tlsb,36]))) /\
     ALL (nonoverlapping (conn,4280)) [word_sub stackpointer (word
       65760),65760; tlsb,36] /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760;
       tlsb,36] /\
     ALL (nonoverlapping (word (pc + 1016080),205832)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36] /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36]) /\
     (~(wire = word 0) ==> ALL (nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36]) /\
     s2n_alpns_strlen_contract slf ea el ev /\
     s2n_bctl_tolower_loc_contract tlf ea el ev tl tt /\
     s2n_fcm_lookup_regs_contract_gcc13_O2 pc 4096 tga mcf nwf dif mdf duf szf
       fnf xff fcf mds H ka kl mdr (\m. (ko m,kv m)) tlsb ea el ev /\
     (forall k. mfound k ==> LENGTH (mval k) = 32 /\ nonoverlapping (mdata
       k,32) (word_add conn (word 1440),64)) /\
     (exists i. i < 256 /\ EL i sn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; word (pc + 1047856),8; word (pc +
       1047848),8; word (pc + 1047904),8; word (pc + 1047896),8; word (pc +
       1147304),1; tlsb,36; ea,el; ka,kl; conn,4280; config,552] /\
     ALL (nonoverlapping (tlsb,36)) [word pc,846976; word (pc +
       1016080),205832; word (pc + 1047856),8; word (pc + 1047848),8; word (pc
       + 1047904),8; word (pc + 1047896),8; word (pc + 1147304),1; ea,el;
       ka,kl; conn,4280; config,552] /\
     ALL (nonoverlapping (ka,kl)) [word pc,846976; word (pc + 1016080),205832;
       word (pc + 1047856),8; word (pc + 1047848),8; word (pc + 1047904),8;
       word (pc + 1047896),8; word (pc + 1147304),1; ea,el; conn,4280;
       config,552] /\
     ALL (nonoverlapping (conn,4280)) [word pc,846976; word (pc +
       1016080),205832; word (pc + 1047856),8; word (pc + 1047848),8; word (pc
       + 1047904),8; word (pc + 1047896),8; word (pc + 1147304),1; ea,el] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760] /\ (~(override = word 0 /\ cpolicy =
       word 0) ==> ALL (nonoverlapping ((if override = word 0 then cpolicy else
       override),72)) [word_sub stackpointer (word 65760),65760] /\ (~(a_prefs
       = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer
       (word 65760),65760] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 65760),65760] /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) [word_sub
       stackpointer (word 65760),65760] /\ ALL (nonoverlapping (word_add
       (a_curve i) (word 4),4)) [word_sub stackpointer (word 65760),65760]))))
       /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760] /\ (~(a_ch t = word 0) ==>
       ALL (nonoverlapping (word_add (a_ch t) (word 8),8)) [word_sub
       stackpointer (word 65760),65760] /\ (~(a_hd t = word 0) ==> ALL
       (nonoverlapping (a_hd t,68)) [word_sub stackpointer (word
       65760),65760]))) /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760] /\
     (~(psk = word 0) ==> nonoverlapping (word_add psk (word 56),4) (word_sub
       stackpointer (word 65760),65760)) /\
     (~(wire = word 0) ==> nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2) (word_sub stackpointer (word 65760),65760)) /\
     nonoverlapping (word_add ocs (word 24),2) (tlsb,36) /\
     nonoverlapping (word_add ocs (word 24),2) (conn,4280) /\
     ~(override = word 0 /\ cpolicy = word 0) /\
     33 < val av0 /\
     s2n_sks_kind_gcc13_O2 ((sc = word 0 <=> skg = word 0) \/ config = word 0
       \/ override = word 0 /\ cpolicy = word 0) ckg ckm skg (~(gp = word 0) /\
       s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt) < val cnt)
       cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt))
       = kd /\
     s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 (s2n_sks_group_gcc13_O2 p0
       p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) = x2 /\
     (~(gp = word 0) ==> ALL (nonoverlapping (gp,16)) [word_sub stackpointer
       (word 65760),65760; tlsb,36; conn,4280] /\ ALL (nonoverlapping (ids,2 *
       val cnt)) [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280]
       /\ ALL (nonoverlapping (p0,2)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280] /\ ALL (nonoverlapping (p1,2))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280] /\ ALL
       (nonoverlapping (p2,2)) [word_sub stackpointer (word 65760),65760;
       tlsb,36; conn,4280] /\ ALL (nonoverlapping (p3,2)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280] /\ ALL
       (nonoverlapping (cc,2)) [word_sub stackpointer (word 65760),65760;
       tlsb,36; conn,4280]) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word 0,1;
       word pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; xa,xl;
       ka,kl] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; word pc,846976; word (pc +
       1016080),205832; ea,el; xa,xl; ka,kl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; word pc,846976; word
       (pc + 1016080),205832; ea,el; xa,xl; conn,4280; ka,kl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (config,552))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; ka,kl])
       /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping (wire,(val ((word_subword csz (1,16):int16)) + 1) * 2))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8; ka,kl]) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; sec,8; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1016080),205832; tlsb,36; ea,el; ka,kl] /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(a_ch t
       = word 0) ==> ALL (nonoverlapping (word_add (a_ch t) (word 8),8))
       [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(a_hd t
       = word 0) ==> ALL (nonoverlapping (a_hd t,68)) [word_sub stackpointer
       (word 65760),65760; tlsb,36; ka,kl]))) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       65760),65760; conn,4280; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1048104),8; word (pc +
       1147304),1; tlsb,36; ea,el; conn,4280; config,552; ka,kl] /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,846976; word (pc +
       1047856),8; word (pc + 1048104),8; word (pc + 1147304),1; tlsb,36;
       ea,el; conn,4280; config,552; ka,kl] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; word_sub stackpointer (word
       65760),65760; tlsb,36; ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,846976; word
       (pc + 1047856),8; word (pc + 1147304),1; stackpointer,64; tlsb,36;
       ea,el; ka,kl] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (word_sub stackpointer (word 65760),65760)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,4280; tlsb,36; ka,kl]) /\
     (forall x. ~(x = word 0) /\ (x = word (pc + 1026864) \/ x = word (pc +
       1027200) \/ (~(a_prefs = word 0) /\ (exists i. i < a_count /\ x = a_sch
       i))) ==> nonoverlapping (stackpointer,64) (word_add x (word 20),4) /\
       ALL (nonoverlapping (word_add x (word 20),4)) [conn,4280; tlsb,36;
       ka,kl]) /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,4280)) [word pc,846976;
       word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(sec =
       word 0) ==> ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word
       65760),65760; tlsb,36; ka,kl]) /\ (~(config = word 0) ==> ALL
       (nonoverlapping (config,552)) [word_sub stackpointer (word 65760),65760;
       tlsb,36; ka,kl] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\ (~(a_prefs
       = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub stackpointer
       (word 65760),65760; tlsb,36; ka,kl] /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl] /\
       (forall i. i < a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping
       (a_sch i,56)) [word_sub stackpointer (word 65760),65760; tlsb,36; ka,kl]
       /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; ka,kl]))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\
       (~(override = word 0 /\ cpolicy = word 0) ==> ALL (nonoverlapping ((if
       override = word 0 then cpolicy else override),72)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) [word_sub
       stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\
       ALL (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; sec,8; ka,kl] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl] /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; sec,8;
       ka,kl] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add (a_ch t)
       (word 8),8)) [word_sub stackpointer (word 65760),65760; tlsb,36;
       conn,4280; sec,8; ka,kl] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping
       (a_hd t,68)) [word_sub stackpointer (word 65760),65760; tlsb,36;
       conn,4280; sec,8; ka,kl]))) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760)) [word
       pc,846976; word (pc + 1047856),8; word (pc + 1047848),8; word (pc +
       1147304),1; tlsb,36; ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add stackpointer (word 40),2)) [conn,4280;
       sec,8; word_add ocs (word 24),2; ea,el; tlsb,36; word (pc +
       1016080),205832; word pc,846976; ka,kl] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,552)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36; ka,kl] /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping ((if override = word 0 then cpolicy else override),72))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl] /\ (~(a_prefs = word 0) ==> ALL (nonoverlapping
       (a_prefs,16)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36; ka,kl] /\ ALL (nonoverlapping
       (a_sarr,8 * a_count)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36; ka,kl] /\ (forall i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl] /\ ALL (nonoverlapping (word_add (a_curve i)
       (word 4),4)) [word_sub stackpointer (word 65760),65760; word_add
       stackpointer (word 40),2; tlsb,36; ka,kl])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t)
       (fwm6 t) (dc t) = word 0) ==> ALL (nonoverlapping
       (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t),16))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping
       (word_add (a_ch t) (word 8),8)) [word_sub stackpointer (word
       65760),65760; word_add stackpointer (word 40),2; tlsb,36; ka,kl] /\
       (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68)) [word_sub
       stackpointer (word 65760),65760; word_add stackpointer (word 40),2;
       tlsb,36; ka,kl]))) /\
     ALL (nonoverlapping (conn,4280)) [word_sub stackpointer (word
       65760),65760; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 65760),65760;
       tlsb,36; ka,kl] /\
     ALL (nonoverlapping (word (pc + 1016080),205832)) [word_sub stackpointer
       (word 65760),65760; word_add stackpointer (word 40),2; tlsb,36; ka,kl]
       /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       [word_sub stackpointer (word 65760),65760; word_add stackpointer (word
       40),2; tlsb,36; ka,kl]) /\
     (~(wire = word 0) ==> ALL (nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2)) [word_sub stackpointer (word 65760),65760;
       word_add stackpointer (word 40),2; tlsb,36; ka,kl]) /\
     (~(gp = word 0) ==> ALL (nonoverlapping (gp,16)) [word_sub stackpointer
       (word 65760),65760; tlsb,36; conn,4280; ka,kl] /\ ALL (nonoverlapping
       (ids,2 * val cnt)) [word_sub stackpointer (word 65760),65760; tlsb,36;
       conn,4280; ka,kl] /\ ALL (nonoverlapping (p0,2)) [word_sub stackpointer
       (word 65760),65760; tlsb,36; conn,4280; ka,kl] /\ ALL (nonoverlapping
       (p1,2)) [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280;
       ka,kl] /\ ALL (nonoverlapping (p2,2)) [word_sub stackpointer (word
       65760),65760; tlsb,36; conn,4280; ka,kl] /\ ALL (nonoverlapping (p3,2))
       [word_sub stackpointer (word 65760),65760; tlsb,36; conn,4280; ka,kl] /\
       ALL (nonoverlapping (cc,2)) [word_sub stackpointer (word 65760),65760;
       tlsb,36; conn,4280; ka,kl]) /\
     ko mk = ko m /\
     mdr mk = mdr m /\
     vmin = (if val sv1 <= val cv1 then sv1 else cv1) /\
     vact = (if val av0 <= 33 then vmin else av0) /\
     d0 = S2N_CHV2_CURID ecnt ecv eids p0 /\
     d1 = S2N_CHV2_CURID ecnt ecv eids p1 /\
     d2 = S2N_CHV2_CURID ecnt ecv eids p2 /\
     d3 = S2N_CHV2_CURID ecnt ecv eids p3 /\
     cid = S2N_CHV2_CURID ecnt ecv eids cc /\
     win2 = S2N_CHV2_FNMC_WIN sn mfound mval win0 /\
     word (s2n_elp_bytes_gcc13_O2 win2 64 1) = fex6 /\
     word (s2n_elp_bytes_gcc13_O2 win2 65 1) = fwc6 /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win2 (8 * t) 8) = fem6
       t) /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win2 (32 + 8 * t) 8) =
       fwm6 t) /\
     flg6 = S2N_CHV2_FNMC_W0 sn mfound flg win0 /\
     flg1 = (if s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
       (1,16):int16))) (word 255) then word_or flg6 (word 8) else flg6) /\
     res_a = s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1,16):int16))
       ncs av0 psk hm fex6 fwc6 fem6 fwm6 dc cs csv svv r b cr fs fc ciph boost
       v rafn cifn e /\
     res_v = s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1,16):int16))
       ncs vmin psk hm fex6 fwc6 fem6 fwm6 dc cs csv svv r b cr fs fc ciph
       boost v rafn cifn e /\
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
       scv)]) (s2n_prch_splice_gcc13_O2 (if val av0 <= 33 then c2 else
       s2n_prch_splice_gcc13_O2 c2 0 3368 [1116,4,val (if ~(kd = 0 \/ kd = 1 \/
       kd = 3) then word_or htype2 (word 16) else htype2); 1148,4,val (if ~(kd
       = 0 \/ kd = 1 \/ kd = 3) then word 2 else sm); 3208,4,val (if ~(kd = 0
       \/ kd = 1 \/ kd = 3) then if eds = word 1 then word 4 else eds else
       eds)]) 0 3368 [528,66,S2N_CHV2_FNMC_WIN sn mfound mval win0]) xa 0 0 (r
       i) (b i)) /\ (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv
       i) = word 0) /\ ~(fc i = word 0) ==>
       s2n_kex_configure_callback_contract_gcc13_O2 (fc i) 512 pc tga tlsb ea
       el ev (s2n_sca_eff_gcc13_O2 vact cs csv i) (s2n_sca_effv_gcc13_O2 vact
       csv svv i) conn (if val av0 <= 33 then s2n_prch_splice_gcc13_O2 c1 0 900
       [159,1,val vmin] else s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,val (if
       kd = 1 \/ kd = 2 then word 0 else if kd = 3 then cc else if kd = 4 then
       x2 else sc); 660,16,val (if kd = 1 then ckg else if kd = 3 \/ kd = 4
       then word 0 else skg) + 2 EXP 64 * val (if kd = 1 then ckm else if kd =
       3 then word 0 else skm); 748,8,val (if kd = 1 then ckc else if kd = 3
       then word 0 else scv)]) (s2n_prch_splice_gcc13_O2 (if val av0 <= 33 then
       c2 else s2n_prch_splice_gcc13_O2 c2 0 3368 [1116,4,val (if ~(kd = 0 \/
       kd = 1 \/ kd = 3) then word_or htype2 (word 16) else htype2); 1148,4,val
       (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word 2 else sm); 3208,4,val (if
       ~(kd = 0 \/ kd = 1 \/ kd = 3) then if eds = word 1 then word 4 else eds
       else eds)]) 0 3368 [528,66,S2N_CHV2_FNMC_WIN sn mfound mval win0]) xa 0
       0 (cr i)))) /\
     (forall t. t < 4 ==> (fem6 t = word 0 \/ fem6 t = dc t) /\ (fwm6 t = word
       0 \/ fwm6 t = dc t)) /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760))
       (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) /\
     ALL (nonoverlapping (tlsb,36)) (s2n_map_pieces_gcc13_O2 map cap tbl keys
       kp mdata mval) /\
     ALL (nonoverlapping (ka,kl)) (s2n_map_pieces_gcc13_O2 map cap tbl keys kp
       mdata mval) /\
     ALL (nonoverlapping (conn,4280)) (s2n_map_pieces_gcc13_O2 map cap tbl keys
       kp mdata mval) /\
     ALL (nonoverlapping (stackpointer,64)) [ka,kl] /\
     ALL (nonoverlapping (word_add ocs (word 24),2)) [ka,kl; conn,4280;
       tlsb,36] /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> nonoverlapping (sec,8) (ka,kl))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + 333540) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read (memory :> bytes64 (word_add stackpointer (word 48))) s =
                 (if override = word 0 then cpolicy else override) /\
               read (memory :> bytes8 (if override = word 0 then cpolicy else
                 override)) s = minb /\
               read (memory :> bytelist (word_add conn (word 2128),256)) s = sn
                 /\
               read (memory :> bytes32 conn) s = flg /\
               read (memory :> bytes64 (word_add conn (word 8))) s = config /\
               read (memory :> bytes64 (word_add config (word 16))) s = map /\
               read (memory :> bytes64 (word (pc + 1047856))) s = tga /\
               read (memory :> bytes64 (word (pc + 1047848))) s = mmf /\
               read (memory :> bytes64 (word (pc + 1047904))) s = slf /\
               read (memory :> bytes64 (word (pc + 1047896))) s = tlf /\
               read (memory :> bytes64 (word (pc + 1017680 + 8))) s = word (pc
                 + 204304) /\
               read (memory :> bytes64 (word (pc + 1017680 + 16))) s = word (pc
                 + 203940) /\
               read (memory :> bytes64 (word (pc + 1017680 + 24))) s = word (pc
                 + 205392) /\
               read (memory :> bytes64 (word (pc + 1017680 + 48))) s = word (pc
                 + 203680) /\
               read (memory :> bytes (word (pc + 1147232),72)) s =
                 s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64 (word (pc + 1047280))) s = mcf /\
               read (memory :> bytes64 (word (pc + 1047712))) s = nwf /\
               read (memory :> bytes64 (word (pc + 1047704))) s = dif /\
               read (memory :> bytes64 (word (pc + 1046952))) s = mdf /\
               read (memory :> bytes64 (word (pc + 1047984))) s = duf /\
               read (memory :> bytes64 (word (pc + 1048032))) s = szf /\
               read (memory :> bytes64 (word (pc + 1047744))) s = fnf /\
               read (memory :> bytes64 (word (pc + 1047160))) s = xff /\
               read (memory :> bytes64 (word (pc + 1047288))) s = fcf /\
               read (memory :> bytes8 (word (pc + 1147304))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes (ka,kl)) s = mk /\
               read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
               read (memory :> bytes64 sec) s = ocs /\
               read (memory :> bytelist (word_add ocs (word 24),2)) s = la /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
                 x20_init /\
               read (memory :> bytes8 (word_add conn (word 3586))) s = fl8 /\
               read (memory :> bytes64 (word_add conn (word 3512))) s = wire /\
               read (memory :> bytes32 (word_add conn (word 3520))) s = csz /\
               read (memory :> bytes64 (word (pc + 1048304))) s = word (pc +
                 1016528) /\
               read (memory :> bytes8 (word_add conn (word 161))) s = cv1 /\
               read (memory :> bytes8 (word_add conn (word 162))) s = sv1 /\
               read (memory :> bytes8 (word_add conn (word 2056))) s = rf /\
               read (memory :> bytes64 (word_add conn (word 16))) s = override
                 /\
               read (memory :> bytes64 (word_add config (word 96))) s = cpolicy
                 /\
               read (memory :> bytes64 (word_add conn (word 1592))) s = psk /\
               s2n_sca_wire_gcc13_O2 wire (word_zx ((word_subword csz
                 (1,16):int16))) (word 2) e s /\
               (~(wire = word 0) ==> read (memory :> bytelist (wire,2)) s =
                 tls_u16 v) /\
               read (memory :> bytes64 (word_add (if override = word 0 then
                 cpolicy else override) (word 8))) s = cp /\
               read (memory :> bytes16 cp) s = ncs /\
               read (memory :> bytes64 (word_add cp (word 8))) s = suites /\
               read (memory :> bytes8 (word_add cp (word 16))) s = boost /\
               (~(psk = word 0) ==> read (memory :> bytes32 (word_add psk (word
                 56))) s = hm) /\
               read (memory :> bytes (word_add conn (word 912),3368)) s = c2 /\
               s2n_sca_data_gcc13_O2 pc (val ncs) suites av0 cs csv svv fs fc
                 ciph rafn cifn s /\
               read (memory :> bytes32 (word_add conn (word 92))) s = mode /\
               read (memory :> bytes32 (word_add conn (word 2028))) s = htype2
                 /\
               read (memory :> bytes32 (word_add conn (word 2032))) s = mn /\
               read (memory :> bytes64 (word_add conn (word 1416))) s = a_cur
                 /\
               read (memory :> bytes32 (word_add conn (word 1152))) s = a_ptype
                 /\
               s2n_sig_scheme_list_gcc13_O2 (word_add conn (word 1156)) a_ss s
                 /\
               read (memory :> bytes8 config) s = fflags /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add config
                 (word (24 + 8 * t)))) s = dc t) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
                 bytes64 (word_add (if override = word 0 then cpolicy else
                 override) (word 24))) s = a_prefs /\ (~(a_prefs = word 0) ==>
                 read (memory :> bytes8 a_prefs) s = word a_count /\ read
                 (memory :> bytes64 (word_add a_prefs (word 8))) s = a_sarr /\
                 (forall i. i < a_count ==> read (memory :> bytes64 (word_add
                 a_sarr (word (8 * i)))) s = a_sch i /\ (~(a_sch i = word 0)
                 ==> read (memory :> bytes16 (a_sch i)) s = a_iana i /\ read
                 (memory :> bytes32 (word_add (a_sch i) (word 16))) s = a_hash
                 i /\ read (memory :> bytes32 (word_add (a_sch i) (word 20))) s
                 = a_alg i /\ read (memory :> bytes8 (word_add (a_sch i) (word
                 24))) s = a_minv i /\ read (memory :> bytes8 (word_add (a_sch
                 i) (word 25))) s = a_maxv i /\ read (memory :> bytes16
                 (word_add (a_sch i) (word 26))) s = a_lnid i /\ read (memory
                 :> bytes64 (word_add (a_sch i) (word 32))) s = a_curve i /\
                 read (memory :> bytes32 (word_add (a_curve i) (word 4))) s =
                 a_cnid i)))) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t))) s = a_ch t /\ read (memory :> bytes64 (word_add
                 (s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc
                 t)) (word 8))) s = a_pk t /\ (~(a_ch t = word 0) ==> read
                 (memory :> bytes64 (word_add (a_ch t) (word 8))) s = a_hd t /\
                 (~(a_hd t = word 0) ==> read (memory :> bytes32 (a_hd t)) s =
                 a_hpt t /\ read (memory :> bytes32 (word_add (a_hd t) (word
                 64))) s = a_hnid t))) /\
               read (memory :> bytes64 (word (pc + 1048568))) s = word (pc +
                 1030584) /\
               read (memory :> bytes64 (word (pc + 1048104))) s = word (pc +
                 1027256) /\
               read (memory :> bytes64 (word (pc + 1048464))) s = word (pc +
                 1027200) /\
               read (memory :> bytes64 (word (pc + 1048280))) s = word (pc +
                 1026864) /\
               read (memory :> bytes64 (word (pc + 1048184))) s = word (pc +
                 1027144) /\
               (forall j. j < val ncs ==> read (memory :> bytes
                 (s2n_sca_eff_gcc13_O2 av0 cs csv j,104)) s =
                 s2n_sca_effv_gcc13_O2 av0 csv svv j) /\
               (forall j. j < val ncs /\ ~(s2n_sca_kex_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 av0 csv svv j) = word 0) ==> read
                 (memory :> bytes8 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
                 av0 csv svv j))) s = eph j) /\
               read (memory :> bytes8 (word_add conn (word 163))) s = av0 /\
               read (memory :> bytes (word_add conn (word 4),900)) s = c1 /\
               read (memory :> bytes32 (word_add conn (word 2060))) s = sm /\
               read (memory :> bytes32 (word_add conn (word 4120))) s = eds /\
               read (memory :> bytes64 (word_add conn (word 600))) s = sc /\
               read (memory :> bytes64 (word_add conn (word 664))) s = skg /\
               read (memory :> bytes64 (word_add conn (word 672))) s = skm /\
               read (memory :> bytes64 (word_add conn (word 752))) s = scv /\
               read (memory :> bytes64 (word_add conn (word 648))) s = cc /\
               read (memory :> bytes64 (word_add conn (word 768))) s = ckg /\
               read (memory :> bytes64 (word_add conn (word 776))) s = ckm /\
               read (memory :> bytes64 (word_add conn (word 856))) s = ckc /\
               read (memory :> bytes64 (word_add (if override = word 0 then
                 cpolicy else override) (word 48))) s = gp /\
               (~(gp = word 0) ==> read (memory :> bytes8 gp) s = cnt /\ read
                 (memory :> bytes64 (word_add gp (word 8))) s = ids /\ read
                 (memory :> bytes (ids,2 * val cnt)) s = idv /\ read (memory :>
                 bytes64 (word_add conn (word 616))) s = p0 /\ read (memory :>
                 bytes64 (word_add conn (word (616 + 8)))) s = p1 /\ read
                 (memory :> bytes64 (word_add conn (word (616 + 16)))) s = p2
                 /\ read (memory :> bytes64 (word_add conn (word (616 + 24))))
                 s = p3 /\ (~(p0 = word 0) ==> read (memory :> bytes16 p0) s =
                 d0) /\ (~(p1 = word 0) ==> read (memory :> bytes16 p1) s = d1)
                 /\ (~(p2 = word 0) ==> read (memory :> bytes16 p2) s = d2) /\
                 (~(p3 = word 0) ==> read (memory :> bytes16 p3) s = d3) /\
                 (~(cc = word 0) ==> read (memory :> bytes16 cc) s = cid)) /\
               read (memory :> bytes (word_add conn (word 1440),66)) s = win0
                 /\
               s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s)
          (\s. (exists m1. read (memory :> bytes (ka,kl)) s = m1 /\ ko m1 = ko
                 m) /\
               (exists m1. read (memory :> bytes (ka,kl)) s = m1 /\ kv m1 = kv
                 mk /\ (forall q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1
                 q a bs)) /\
               (if s2n_prch_sel_ok_gcc13_O2 sc skg kd sm then if val cv1 < val
                 minb then read PC s = returnaddress /\ read SP s = word_add
                 stackpointer (word 64) /\ read X30 s = returnaddress /\ read
                 X19 s = x19_init /\ read X20 s = x20_init /\ read X29 s =
                 x29_init /\ read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word 32))) s = word 335544386 else if
                 s2n_prch_quic_gcc13_O2 flg config fflags /\ val av0 <= 33 then
                 read PC s = returnaddress /\ read SP s = word_add stackpointer
                 (word 64) /\ read X30 s = returnaddress /\ read X19 s =
                 x19_init /\ read X20 s = x20_init /\ read X29 s = x29_init /\
                 read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word 335544386 else (read PC s
                 = returnaddress /\ read SP s = word_add stackpointer (word 64)
                 /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
                 X20 s = x20_init /\ read X29 s = x29_init) /\ S2N_CHV2_PIECES
                 conn (s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,val (if kd = 1
                 \/ kd = 2 then word 0 else if kd = 3 then cc else if kd = 4
                 then x2 else sc); 660,16,val (if kd = 1 then ckg else if kd =
                 3 \/ kd = 4 then word 0 else skg) + 2 EXP 64 * val (if kd = 1
                 then ckm else if kd = 3 then word 0 else skm); 748,8,val (if
                 kd = 1 then ckc else if kd = 3 then word 0 else scv)])
                 (s2n_prch_splice_gcc13_O2 c2 0 3368 [1116,4,val (if ~(kd = 0
                 \/ kd = 1 \/ kd = 3) then word_or htype2 (word 16) else
                 htype2); 1148,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then
                 word 2 else sm); 3208,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3)
                 then if eds = word 1 then word 4 else eds else eds)]) s /\
                 (~(HD sn = word 0) /\ read X0 s = word 4294967295 \/ read
                 (memory :> bytes (word_add conn (word 1440),66)) s = win2 /\
                 (if val cv1 < val sv1 /\ s2n_sca_listed_gcc13_O2 e (val
                 ((word_subword csz (1,16):int16))) (word 22016) then read X0 s
                 = word 4294967295 /\ read (memory :> bytes32 (word_add tlsb
                 (word 32))) s = word 335544336 else if s2n_sca_listed_gcc13_O2
                 e (val ((word_subword csz (1,16):int16))) (word 255) /\ bit 3
                 rf then read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word 335544322 else if FST
                 res_a = 1 then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word 32))) s = word 402653193 else if
                 FST res_a = 2 then read X0 s = word 4294967295 else if FST
                 res_a = 0 then exists j. j < val ncs /\ SND res_a =
                 s2n_sca_eff_gcc13_O2 av0 cs csv j /\ read (memory :> bytes64
                 sec) s = SND res_a /\ read (memory :> bytes32 conn) s = flg1
                 /\ (if (33 < val (s2n_connection_protocol_version_gcc13_O2 av0
                 mode cv1 sv1) /\ bit 4 (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then
                 word_or htype2 (word 16) else htype2)) /\ (0 < val mn /\ val
                 mn < 2 EXP 31) /\ ~(la = tls_u16 (s2n_sca_iana_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 av0 csv svv j))) then read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 32))) s = word 335544322 else if ~(psk = word 0) then read X0
                 s = word 0 else if ~(s2n_prch_sa_err_gcc13_O2 pc av0 mode
                 a_ptype config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss = NONE) then read X0 s = word 4294967295 /\
                 read (memory :> bytes32 (word_add tlsb (word 32))) s = word
                 (s2n_prch_code_gcc13_O2 (s2n_prch_sa_err_gcc13_O2 pc av0 mode
                 a_ptype config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss)) else s2n_prch_sa_stored_gcc13_O2 pc av0
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j) 40 4)) mode a_ptype a_count a_sch a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6
                 (fem6 t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss (read (memory :> bytes64 (word_add conn (word
                 1416))) s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read (memory
                 :> bytes64 (word_add conn (word 1416))) s) (read (memory :>
                 bytes32 (word_add (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) (word 20))) s) fex6 fwc6 fem6 fwm6 dc tlsb s)
                 else read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word 335544334)) else read PC s
                 = returnaddress /\ read SP s = word_add stackpointer (word 64)
                 /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
                 X20 s = x20_init /\ read X29 s = x29_init /\ read X0 s = word
                 4294967295 /\ (if sc = word 0 <=> skg = word 0 then read
                 (memory :> bytes32 (word_add tlsb (word 32))) s = word
                 402653261 else if kd = 0 then read (memory :> bytes32
                 (word_add tlsb (word 32))) s = word 402653193 else read
                 (memory :> bytes32 (word_add tlsb (word 32))) s = word
                 402653194)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
           X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes (word_sub
           stackpointer (word 4880),4880); memory :> bytes (word_add
           stackpointer (word 40),2); memory :> bytes (conn,4); memory :> bytes
           (word_add conn (word 600),8); memory :> bytes (word_add conn (word
           664),16); memory :> bytes (word_add conn (word 752),8); memory :>
           bytes (word_add conn (word 904),8); memory :> bytes (sec,8); memory
           :> bytes (word_add conn (word 1416),24); memory :> bytes (word_add
           conn (word 1857),1); memory :> bytes (word_add conn (word 2028),4);
           memory :> bytes (word_add conn (word 2060),4); memory :> bytes
           (word_add conn (word 4120),4); memory :> bytes (tlsb,36); memory :>
           bytes (ka,kl); memory :> bytes (word_add conn (word 1440),66)])`;;


(* ------------------------------------------------------------------------- *)
(* The tails I and P3, built from the statement of the function.            *)
(* ------------------------------------------------------------------------- *)

let S2N_PGG_MAIN_STMT =
  S2N_PROCESS_CLIENT_HELLO_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let (s2n_pgg_vars,s2n_pgg_pure,s2n_pgg_pre,s2n_pgg_post,s2n_pgg_frame) =
  let (vs,body) = strip_forall S2N_PGG_MAIN_STMT in
  let (ante,ens) = dest_imp body in
  let args = snd(strip_comb ens) in
  (vs,conjuncts ante,conjuncts(snd(dest_abs(el 1 args))),el 2 args,
   el 3 args);;

(* the precondition at a label: the registers, the saved registers and the *)
(* policy pointer on the stack, the connection with the version splice done *)
(* (the number cci), and the atoms of the statement that the code keeps     *)

let s2n_pgg_regs lbl =
  [`aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`;
   subst [lbl,`LBL:num`] `read PC s = word (pc + LBL)`;
   `read SP s = stackpointer`; `read X19 s = conn`];;

let s2n_pgg_stack =
  [`read (memory :> bytes64 stackpointer) s = x29_init`;
   `read (memory :> bytes64 (word_add stackpointer (word 8))) s =
    returnaddress`;
   `read (memory :> bytes64 (word_add stackpointer (word 16))) s = x19_init`;
   `read (memory :> bytes64 (word_add stackpointer (word 24))) s = x20_init`;
   `read (memory :> bytes64 (word_add stackpointer (word 48))) s = pol`];;

let s2n_pgg_is_entry_reg t =
  try let (l,r) = dest_eq t in
      can (find_term (fun u -> mem u [`PC`; `SP`; `X30`; `X0`; `X19`; `X20`;
                                      `X29`])) l
  with Failure _ -> false;;

let s2n_pgg_kept =
  filter (fun t -> not (s2n_pgg_is_entry_reg t) &&
                   not (can (find_term (fun u ->
                          u = `aligned_bytes_loaded`)) t) &&
                   not (t = `read (memory :> bytes (conn,4280)) s = c0`) &&
                   (* the byte at 162 is written by the clamp of the version *)
                   not (t = `read (memory :> bytes8 (word_add conn
                                  (word 162))) s = sv0`))
         s2n_pgg_pre;;

let s2n_pgg_mk_tail lbl extra_regs extra_pure post =
  let pre = list_mk_conj (s2n_pgg_regs lbl @ extra_regs @
              [`read (memory :> bytes (conn,4280)) s = cci`] @
              s2n_pgg_stack @ s2n_pgg_kept) in
  let pure = list_mk_conj (s2n_pgg_pure @ extra_pure) in
  let ens = list_mk_comb(`ensures:(armstate->armstate->bool)->
      (armstate->bool)->(armstate->bool)->(armstate->armstate->bool)->bool`,
      [`arm:armstate->armstate->bool`; mk_abs(`s:armstate`,pre); post;
       s2n_pgg_frame]) in
  list_mk_forall(s2n_pgg_vars,mk_imp(pure,ens));;

(* the postcondition of T_I: that of the statement for ECC preferences that *)
(* are not NULL (the first case of the last conjunct is the error NULL)     *)

let s2n_pgg_post_I =
  let (s,body) = dest_abs s2n_pgg_post in
  let cs = conjuncts body in
  let (c,(enull,elp)) = dest_cond (el 3 cs) in
  mk_abs(s,list_mk_conj [el 0 cs; el 1 cs; el 2 cs; elp]);;

let S2N_PGG_TAIL_P3_STMT =
  s2n_pgg_mk_tail `333476` [] [] s2n_pgg_post;;

let S2N_PGG_TAIL_I_STMT =
  let t = s2n_pgg_mk_tail `333516` [`read X1 s = curve0`]
    [`(curve0:int64) = (if (ecnt:byte) = word 0 then word 0
                        else if exists i. i < val ecnt /\
                                          (eids:num->int16) i = word 23
                             then word (pc + 1017648)
                             else (ecv:num->int64) 0)`;
     `~((eccp:int64) = word 0)`] s2n_pgg_post_I in
  let (vs,b) = strip_forall t in
  list_mk_forall(vs @ [`curve0:int64`],b);;

(* ------------------------------------------------------------------------- *)
(* The tails as assumed theorems.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PGG_TAIL_A2 = assume_spec S2N_PGG_TAIL_A2_STMT;;
let S2N_PGG_TAIL_A1 = assume_spec S2N_PGG_TAIL_A1_STMT;;
let S2N_PGG_TAIL_B = assume_spec S2N_PGG_TAIL_B_STMT;;
let S2N_PGG_TAIL_C = assume_spec S2N_PGG_TAIL_C_STMT;;
let S2N_PGG_TAIL_D = assume_spec S2N_PGG_TAIL_D_STMT;;
let S2N_PGG_TAIL_E = assume_spec S2N_PGG_TAIL_E_STMT;;
let S2N_PGG_TAIL_F = assume_spec S2N_PGG_TAIL_F_STMT;;
let S2N_PGG_TAIL_G = assume_spec S2N_PGG_TAIL_G_STMT;;
let S2N_PGG_TAIL_GP = assume_spec S2N_PGG_TAIL_GP_STMT;;
let S2N_PGG_TAIL_H = assume_spec S2N_PGG_TAIL_H_STMT;;
let S2N_PGG_TAIL_I = assume_spec S2N_PGG_TAIL_I_STMT;;
let S2N_PGG_TAIL_P3 = assume_spec S2N_PGG_TAIL_P3_STMT;;
