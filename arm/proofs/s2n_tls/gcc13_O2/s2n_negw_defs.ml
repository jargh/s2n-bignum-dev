(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Definitions for the proof of s2n_negotiate (s2n_negotiate_proof.ml): the  *)
(* geometry of the regions that the wrapper itself uses (the connection, the *)
(* stack window of the wrapper and of its callees, the thread-local block,   *)
(* errno and the code and data of the image), the frame of the wrapper (the  *)
(* saved registers) and the facts that its calls of the event functions      *)
(* need about a connection that has completed the handshake.                 *)
(*                                                                           *)
(* The wrapper has the frame of 112 bytes at sp' = stackpointer - 112:       *)
(* x29, x30 at sp', x19, x20 at sp' + 16, x21, x22 at sp' + 32 (x23 to x25   *)
(* at sp' + 48, 64 and the saved debug string at sp' + 80 on the path of a   *)
(* failure), the readings of the clock at sp' + 96 (the start of this call)  *)
(* and sp' + 104 (the end). Its callees use at most 336 bytes below sp':     *)
(* the window of the wrapper's own region is the 448 bytes below             *)
(* stackpointer.                                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_populate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_checkpoint_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_negotiate"; "s2n_negotiate_impl"; "s2n_connection_size";
   "s2n_connection__negotiate_in_use"; "s2n_connection__mode";
   "s2n_connection__handshake_event__handshake_start_ns";
   "s2n_connection__handshake_event__handshake_time_ns";
   "s2n_connection__handshake_event__handshake_end_ns";
   "s2n_config__subscriber"; "s2n_config__on_handshake_event";
   "s2n_config__on_timing_checkpoint_cb"; "s2n_config_size";
   "libs2n_tls_size"; "libs2n_data"; "libs2n_data_size"];;

(* ------------------------------------------------------------------------- *)
(* The geometry: the image and its data, the thread-local block, errno and   *)
(* the code of the allocator and library (ea,el) are apart from the          *)
(* connection and from the 448 bytes below the stack pointer.                *)
(* ------------------------------------------------------------------------- *)

let s2n_negw_geom = new_definition
 `s2n_negw_geom (pc:num) (stackpointer:int64) (conn:int64) (tlsb:int64)
                (ea:int64) (el:num) (eloc:int64) <=>
    aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
    aligned 16 stackpointer /\
    ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stackpointer (word 448),448))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         tlsb,libs2n_tls_size; ea,el; eloc,4; conn,s2n_connection_size] /\
    ALL (nonoverlapping (conn,s2n_connection_size))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         tlsb,libs2n_tls_size; ea,el; eloc,4] /\
    ALL (nonoverlapping (eloc,4))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         ea,el] /\
    ALL (nonoverlapping (tlsb,libs2n_tls_size))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         ea,el]`;;

(* ------------------------------------------------------------------------- *)
(* The saved registers in the frame of the wrapper at sp'.                   *)
(* ------------------------------------------------------------------------- *)

let s2n_negw_frame = new_definition
 `s2n_negw_frame (sp':int64) (x29_0:int64) (ra:int64) (x19_0:int64)
    (x20_0:int64) (x21_0:int64) (x22_0:int64) (s:armstate) <=>
    read (memory :> bytes64 sp') s = x29_0 /\
    read (memory :> bytes64 (word_add sp' (word 8))) s = ra /\
    read (memory :> bytes64 (word_add sp' (word 16))) s = x19_0 /\
    read (memory :> bytes64 (word_add sp' (word 24))) s = x20_0 /\
    read (memory :> bytes64 (word_add sp' (word 32))) s = x21_0 /\
    read (memory :> bytes64 (word_add sp' (word 40))) s = x22_0`;;

(* ------------------------------------------------------------------------- *)
(* What the calls of the events of a connection that has completed the       *)
(* handshake need (s2n_negw_populate_spec.ml, s2n_event_handshake_send and   *)
(* s2n_event_checkpoint_send): the crypto parameters, the cipher suite, the  *)
(* key exchange, the negotiated curve and its name are not NULL, there is no *)
(* KEM group, the configuration has a security policy and no callback for    *)
(* the events, the table of the named policies ends (n entries and a NULL    *)
(* version), the name of the curve is a string, and these structures are     *)
(* apart from the connection, the thread-local block and the stack window.   *)
(* ------------------------------------------------------------------------- *)

let s2n_negw_ev = new_definition
 `s2n_negw_ev (pc:num) (conn:int64) (stackpointer:int64) (tlsb:int64)
              (eloc:int64) (s:armstate) <=>
    ?v sec cs csname kex h0 h1 curve cname cns htype config override cpolicy
     n ver pol grp0 lab0 sub.
     ~(sec = word 0) /\ ~(cs = word 0) /\ ~(kex = word 0) /\
     ~(curve = word 0) /\ ~(cname = word 0) /\ ~(config = word 0) /\
     ~(override = word 0 /\ cpolicy = word 0) /\
     n < 217 /\ ver n = word 0 /\ (!i. i < n ==> ~(ver i = word 0)) /\
     ~MEM (word 0) cns /\
     ALL (nonoverlapping (sec,s2n_crypto_parameters_size))
         [word_sub stackpointer (word 448),448; conn,s2n_connection_size;
          tlsb,libs2n_tls_size; eloc,4] /\
     ALL (nonoverlapping (cs,s2n_cipher_suite_size))
         [word_sub stackpointer (word 448),448; conn,s2n_connection_size;
          tlsb,libs2n_tls_size; eloc,4] /\
     ALL (nonoverlapping (kex,s2n_kex_size))
         [word_sub stackpointer (word 448),448; conn,s2n_connection_size;
          tlsb,libs2n_tls_size; eloc,4] /\
     ALL (nonoverlapping (word_add curve (word s2n_ecc_named_curve__name),8))
         [word_sub stackpointer (word 448),448; conn,s2n_connection_size;
          tlsb,libs2n_tls_size; eloc,4] /\
     ALL (nonoverlapping (cname,LENGTH cns + 1))
         [word_sub stackpointer (word 448),448; conn,s2n_connection_size;
          tlsb,libs2n_tls_size; eloc,4] /\
     ALL (nonoverlapping (config,s2n_config_size))
         [word_sub stackpointer (word 448),448; conn,s2n_connection_size;
          tlsb,libs2n_tls_size; eloc,4] /\
     (!i. i <= n
          ==> read (memory :> bytes64
                (word(pc + data_security_policy_selection + 24 * i))) s =
              ver i) /\
     (!i. i < n
          ==> read (memory :> bytes64
                (word(pc + data_security_policy_selection + 24 * i + 8))) s =
              pol i) /\
     read (memory :> bytes64(word_add conn
       (word s2n_connection__handshake_event__group))) s = grp0 /\
     read (memory :> bytes64(word_add conn
       (word s2n_connection__handshake_event__security_policy_label))) s =
     lab0 /\
     read (memory :> bytes8(word_add conn
            (word s2n_connection__actual_protocol_version))) s = v /\
     read (memory :> bytes64(word_add conn
            (word s2n_connection__secure))) s = sec /\
     read (memory :> bytes64 sec) s = cs /\
     read (memory :> bytes64(word_add cs (word s2n_cipher_suite__name))) s =
     csname /\
     read (memory :> bytes64(word_add cs
            (word s2n_cipher_suite__key_exchange_alg))) s = kex /\
     read (memory :> bytes64(word_add kex (word s2n_kex__hybrid))) s = h0 /\
     read (memory :> bytes64(word_add kex
            (word(s2n_kex__hybrid + 8)))) s = h1 /\
     read (memory :> bytes64(word_add conn (word s2n_gc_curve))) s = curve /\
     read (memory :> bytes64(word_add curve
            (word s2n_ecc_named_curve__name))) s = cname /\
     read (memory :> bytelist(cname,LENGTH cns + 1)) s = APPEND cns [word 0] /\
     read (memory :> bytes64(word_add conn (word s2n_kgn_kem_group))) s =
     word 0 /\
     read (memory :> bytes32(word_add conn
            (word s2n_connection__handshake__handshake_type))) s = htype /\
     read (memory :> bytes64(word_add conn (word s2n_connection__config))) s =
     config /\
     read (memory :> bytes64(word_add conn
            (word s2n_connection__security_policy_override))) s = override /\
     read (memory :> bytes64(word_add config
            (word s2n_config__security_policy))) s = cpolicy /\
     read (memory :> bytes64(word_add config (word s2n_config__subscriber)))
          s = sub /\
     read (memory :> bytes64(word_add config
            (word s2n_config__on_handshake_event))) s = word 0 /\
     read (memory :> bytes64(word_add config
            (word s2n_config__on_timing_checkpoint_cb))) s = word 0`;;

(* ------------------------------------------------------------------------- *)
(* The configuration is apart from the connection, the stack window, the     *)
(* image and the other regions (for the facts that the first call of the     *)
(* event checkpoint reads in it).                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_negw_cfgsep = new_definition
 `s2n_negw_cfgsep (pc:num) (stackpointer:int64) (conn:int64) (tlsb:int64)
                  (ea:int64) (el:num) (eloc:int64) (config:int64) <=>
    nonoverlapping (word_sub stackpointer (word 448),448)
                   (config,s2n_config_size) /\
    nonoverlapping (conn,s2n_connection_size) (config,s2n_config_size) /\
    ALL (nonoverlapping (config,s2n_config_size))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         tlsb,libs2n_tls_size; ea,el; eloc,4]`;;

(* ------------------------------------------------------------------------- *)
(* Agreement of two states outside a list of regions: the bytes that no      *)
(* region of the list touches are the same.                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_negw_agree = new_definition
 `s2n_negw_agree (W:(int64#num)list) (s:armstate) (s':armstate) <=>
    !a. ALL (nonoverlapping (a:int64,1)) W
        ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`;;

(* ------------------------------------------------------------------------- *)
(* The regions that the code of s2n_negotiate itself writes: the stack       *)
(* window of its callees and its own frame, the flag negotiate_in_use, the  *)
(* timing fields and the embedded event (the 64 bytes at conn + 4216), the   *)
(* thread-local block and errno.                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_negw_win = new_definition
 `s2n_negw_win (stackpointer:int64) (conn:int64) (tlsb:int64)
               (eloc:int64) : (int64#num)list =
    [word_sub stackpointer (word 448),448;
     word_add conn (word s2n_connection__negotiate_in_use),1;
     word_add conn (word s2n_connection__handshake_event),64;
     tlsb,libs2n_tls_size; eloc,4]`;;

(* ------------------------------------------------------------------------- *)
(* The postcondition of s2n_negotiate_impl (s2n_drv_post of                  *)
(* toplevel_drivers.ml) without what the code of the wrapper after the call  *)
(* changes: the result in X0 and errno of the C library (the second reading  *)
(* of the clock may change it): the facts about the ghost state, the heap,   *)
(* the callbacks' region, s2n_errno, *blocked and the invariant parts that   *)
(* the call has established.                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_negw_dpost = new_definition
 `s2n_negw_dpost (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) (conn:int64) (recvf:int64) (sendf:int64)
      (rctx:int64)
    (sctx:int64) (blocked:int64) (tlsb:int64) (eloc:int64) (io:int64)
    (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) (h':H)
    (g:tls_ghost) (g':tls_ghost) (oc:tls_oc) (s:armstate) <=>
    tls_step P cfg fair_r fair_w g g' oc /\
    heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g' /\
    ((oc = OcDone \/ oc = OcBlockedRead \/ oc = OcBlockedWrite)
     ==> tls_head_ok P cfg g' /\
         (tls_g_fl g' = [] ==> tls_g_S g' = tls_g_wire P g')) /\
    (oc = OcDone
     ==> read (memory :> bytes32 blocked) s = word 0 /\
         s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
           (tls_g_tr g') (tls_g_rest g') s /\
         s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h'
           g' s /\
         s2n_srv_heap conn live h' s /\
         s2n_rel_keys P aeadv ka kl conn (tls_ev_msgs (tls_g_tr g'))
           (tls_g_ss g') s) /\
    (oc = OcBlockedRead
     ==> read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_IO_BLOCKED /\
         read (memory :> bytes32 blocked) s = word 1 /\
         s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
           (tls_g_tr g') (tls_g_rest g') s /\
         s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h'
           g' s /\
         s2n_srv_heap conn live h' s) /\
    (oc = OcBlockedWrite
     ==> read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_IO_BLOCKED /\
         read (memory :> bytes32 blocked) s = word 2 /\
         s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
           (tls_g_tr g') (tls_g_rest g') s /\
         s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h'
           g' s /\
         s2n_srv_heap conn live h' s) /\
    (oc = OcFailed
     ==> ~(read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
           word S2N_ERR_IO_BLOCKED))`;;

(* ------------------------------------------------------------------------- *)
(* What no piece of the wrapper changes: the code, the GOT slots of          *)
(* the functions that it calls, the flag of the stack traces and the         *)
(* library region (ea,el).                                                   *)
(* ------------------------------------------------------------------------- *)

(* kept: what no stage of the wrapper changes (the code, the GOT slots, the
   flag of the stack traces and the library region) *)
let s2n_negw_kept = new_definition
 `s2n_negw_kept (pc:num) (imp:string->int64) (ea:int64) (el:num) (ev:num)
                (s:armstate) <=>
    aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
    read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
    imp "__tls_get_addr" /\
    read (memory :> bytes64(word(pc + got_strcmp))) s = imp "strcmp" /\
    read (memory :> bytes64(word(pc + got_s2n_ecdhe))) s =
    word(pc + data_s2n_ecdhe) /\
    read (memory :> bytes64(word(pc + got_clock_gettime))) s =
    imp "clock_gettime" /\
    read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
    word 0 /\
    read (memory :> bytes(ea,el)) s = ev`;;


(* ------------------------------------------------------------------------- *)
(* The regions apart: the geometry (s2n_negw_geom) with the window           *)
(* W of the regions that the wrapper writes (s2n_negw_win) and the           *)
(* regions of the allocator and of the callbacks, for the connection a       *)
(* live block of the heap: what the lifts of the pieces need to keep the     *)
(* state of the allocator, the code and the data.                            *)
(* ------------------------------------------------------------------------- *)

let s2n_negw_static = new_definition
 `s2n_negw_static (pc:num) (stackpointer:int64) (conn:int64) (tlsb:int64)
    (ea:int64) (el:num) (eloc:int64) (io:int64) (iol:num) (blocked:int64)
    (regions:(int64#num)list) (live:H->(int64#num)list) (h:H) <=>
    s2n_negw_geom pc stackpointer conn tlsb ea el eloc /\
    EX (contained (conn,s2n_connection_size)) regions /\
    ALL (\w. ALL (nonoverlapping w)
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el]) (s2n_negw_win stackpointer conn tlsb eloc) /\
    ALL (\w. ALL (nonoverlapping w) regions \/ EX (contained w) (live h))
        (s2n_negw_win stackpointer conn tlsb eloc) /\
    ALL (nonoverlapping (io,iol)) (s2n_negw_win stackpointer conn tlsb eloc) /\
    ALL (nonoverlapping (blocked,4))
        (s2n_negw_win stackpointer conn tlsb eloc) /\
    nonoverlapping (tlsb,libs2n_tls_size) (eloc,4)`;;


(* ------------------------------------------------------------------------- *)
(* The same for the window of s2n_negotiate_impl: its regions (the           *)
(* window below the stack pointer of the wrapper less its frame, errno,      *)
(* the callbacks region, the regions of the heap) are apart from the         *)
(* code, the data, (ea,el) and the 48 bytes of the saved registers of        *)
(* the wrapper.                                                              *)
(* ------------------------------------------------------------------------- *)

let s2n_negw_istatic = new_definition
 `s2n_negw_istatic (pc:num) (stackpointer:int64) (sk:num) (ea:int64) (el:num)
    (blocked:int64) (tlsb:int64) (ka:int64) (kl:num) (io:int64) (iol:num)
    (eloc:int64) (regions:(int64#num)list) <=>
    ALL (\w. ALL (nonoverlapping w)
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el])
        (APPEND [word_sub (word_sub stackpointer (word 112))
                   (word (sk + 130960)),sk + 130960;
                 blocked,4; tlsb,libs2n_tls_size; ka,kl; io,iol; eloc,4]
                regions) /\
    ALL (nonoverlapping (word_sub stackpointer (word 112),48))
        (APPEND [word_sub (word_sub stackpointer (word 112))
                   (word (sk + 130960)),sk + 130960;
                 blocked,4; tlsb,libs2n_tls_size; ka,kl; io,iol; eloc,4]
                regions)`;;
