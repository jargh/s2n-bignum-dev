(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE KEY-CARRYING CONTRACT of the send callbacks of an extension list (the *)
(* strengthening of the keeping contract kcontract of                        *)
(* s2n_extension_send_gen_spec.ml that the lift of s2n_server_hello_send to  *)
(* its handler contract needs; KEYCHAIN.md of the lift has the changes that  *)
(* the proofs of the chain need). STATUS: DEFINITIONS ONLY; the statements   *)
(* that use them (s2n_hssh_server_hello_send_kx_spec.ml and the callbacks    *)
(* lemma s2n_hssh_server_hello_send_kx_callbacks_spec.ml) are assumed specs  *)
(* TO BE PROVED: the key-carrying chain.                                     *)
(*                                                                           *)
(* The contracts of s2n_extension_send_gen_spec.ml say nothing about the key *)
(* that the callback of the key_share extension creates: the data are        *)
(* "tls_key_share_server(ciana,pub nid k) for SOME k" (D) and the kex_params *)
(* are unconstrained afterwards (Q = T), AWS-LC's region is not described.   *)
(* The invariant of the top-level statement (s2n_int_kex) needs, at the end  *)
(* of a ServerHello handler, the key pair of the SAME k in AWS-LC's region   *)
(* at the pointer of the kex_params, and the other objects kept. The         *)
(* contract below adds to the keeping contract a relation J between the      *)
(* data d, the kex_params kx before and kx' after, and the contents m before *)
(* and m' after of AWS-LC's region (ka,kl), required in the outcome of the   *)
(* success. J is a parameter, as D is: the key_share callback has the        *)
(* relation s2n_hssh_jks below, the others the relation that nothing         *)
(* changed (s2n_shkx_J_gcc13_O2, in the order of the list of the TLS 1.3     *)
(* ServerHello).                                                             *)
(*                                                                           *)
(*  - s2n_elsj_gcc13_O2 J iana resp minv b d av rcv n kx m kx' m': the       *)
(*    relation of the first n types of a list, chained: the J of each type   *)
(*    that is sent (s2n_els_sent_gcc13_O2) between the states before and     *)
(*    after it, the states unchanged for a type that is not sent.            *)
(*  - s2n_hssh_slot kx off: the 8 bytes at the connection offset off in the  *)
(*    kex_params kx (the 440 bytes at s2n_connection__kex_params).           *)
(*  - s2n_hssh_jks kv pkv pub ciana cnid ccs d kx kx' m m': for the          *)
(*    key_share callback of an ECDHE curve (identifier ciana, nid cnid,      *)
(*    share size ccs): after the call the pointer of the server key, a new   *)
(*    object (it was none), is a key pair of the nid and of a private key k, *)
(*    the data are the KeyShareEntry of its public value pub nid k, the      *)
(*    kex objects of all other pointers and the signing keys of the other    *)
(*    pointers (pkv, which the certificates of the configuration are         *)
(*    related by) are as before, and the slots of the kex_params that the    *)
(*    invariant reads, the curve of the server, the curve and the key of the *)
(*    client, the four pointers of the mutually supported curves (the        *)
(*    connection offsets 616, 624, 632 and 640) and the six pointers of the  *)
(*    KEM groups (664, 672, 752, 768, 776, 856), are as before (the frame of *)
(*    the callback does not contain them: it has the server key at 608, the  *)
(*    hybrid key at 760 and the 24 bytes at 832).                            *)
(*  - s2n_hssh_pkv_tie kv ko pkv: the hypothesis on AWS-LC that the          *)
(*    callback's own theorem cannot give, as the contracts of the key        *)
(*    agreement functions keep ko and kv outside the new pointer but say     *)
(*    nothing about pkv: states that agree on ko and on kv outside p agree   *)
(*    on pkv outside p (the kex calls do not touch the signing keys of       *)
(*    certificates). It is to be a tie of s2n_lib_ties (kko), and then the   *)
(*    chain proof of s2n_hssh_jks is from the theorem of the callback, which *)
(*    has evp_kex_frame kv ko m pk m'.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_gen_spec.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__kex_params"; "s2n_connection__kex_params_size";
   "s2n_ecdhe_server_pkey"; "s2n_ecdhe_server_curve";
   "s2n_ecdhe_client_curve"; "s2n_ecdhe_client_pkey";
   "s2n_connection__kex_params__mutually_supported_curves"];;

let () = assert (layout "s2n_connection__kex_params__mutually_supported_curves"
                 = 616);;

(* ------------------------------------------------------------------------- *)
(* The key-carrying contract of a send callback at g: the keeping contract   *)
(* with the relation J of the data and the states, in the outcome of the     *)
(* success.                                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_send_send_jcontract_gcc13_O2 = new_definition
 `s2n_extension_send_send_jcontract_gcc13_O2
    (g:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (xa:int64) (xl:num) (xv:num)
    (dv:num) (ka:int64) (kl:num) (ko:num->K)
    (regions:(int64#num)list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (ins:bool) (conn:int64) (cc:num) (P:num->bool) (Q:num->bool)
    (l:num) (D:byte list->bool)
    (J:byte list->num->num->num->num->bool) <=>
  !out bdata bsize rc wc hwm fl kx h blocks cont m returnaddress
   stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(out = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val wc + l <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     P kx /\ kx < 2 EXP (8 * s2n_connection__kex_params_size) /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; word_sub stackpointer (word n),n;
       conn,s2n_connection_size; out,40; bdata,val bsize]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size; out,40;
       bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     ALL (nonoverlapping (out,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = g /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes(conn,s2n_connection_size)) s =
               s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b (live h) ==> MEM b (live h'))) /\
               (?kx'. read (memory :> bytes(word_add conn
                         (word s2n_connection__kex_params),
                         s2n_connection__kex_params_size)) s = kx' /\
                      Q kx') /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\ ko m' = ko m) /\
               (read W0 s = word 0 /\
                read (memory :> bytes32(word_add out (word 28))) s =
                word_add wc (word l) /\
                read (memory :> bytes32(word_add out (word 32))) s =
                word(MAX (val hwm) (val wc + l)) /\
                word_and (read (memory :> bytes8(word_add out (word 36))) s)
                         (word 251) = word_and fl (word 251) /\
                (?d. D d /\ LENGTH d = l /\
                     read (memory :> bytelist(word_add bdata (word(val wc)),l))
                          s = d /\
                     J d kx (read (memory :> bytes(word_add conn
                              (word s2n_connection__kex_params),
                              s2n_connection__kex_params_size)) s) m
                       (read (memory :> bytes(ka,kl)) s)) \/
                bit 31 (read W0 s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn
                        (word s2n_connection__kex_params),
                        s2n_connection__kex_params_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;


(* ------------------------------------------------------------------------- *)
(* The relations of the first n types of a list chained.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_elsj_gcc13_O2 = new_recursive_definition num_RECURSION
 `s2n_elsj_gcc13_O2 (J:num->byte list->num->num->num->num->bool)
    (iana:num->int16) (resp:num->byte) (minv:num->int16) (b:num->bool)
    (d:num->byte list) (av:byte) (rcv:num) 0 =
    (\kx m kx' m'. kx' = kx /\ m' = m) /\
  s2n_elsj_gcc13_O2 J iana resp minv b d av rcv (SUC i) =
    (\kx m kx' m'.
       ?kx1 m1. s2n_elsj_gcc13_O2 J iana resp minv b d av rcv i kx m kx1 m1 /\
                (if s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av
                                          rcv
                 then J i (d i) kx1 kx' m1 m'
                 else kx' = kx1 /\ m' = m1))`;;

(* ------------------------------------------------------------------------- *)
(* The relation of the key_share callback for an ECDHE curve.                *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_slot = new_definition
 `s2n_hssh_slot (kx:num) (off:num):int64 =
    word(kx DIV 2 EXP (8 * (off - s2n_connection__kex_params)))`;;

let s2n_hssh_jks = new_definition
 `s2n_hssh_jks (kv:num->int64->kex_obj option)
    (pkv:num->int64->num option) (pub:num->num->byte list) (ciana:int16)
    (cnid:int32) (ccs:byte) (d:byte list) (kx:num) (kx':num) (m:num)
    (m':num) <=>
    ?k. (let pk = s2n_hssh_slot kx' s2n_ecdhe_server_pkey in
         ~(pk = word 0) /\ kv m pk = NONE /\
         kv m' pk = SOME(Kex_pkey(Evp_pkey_pair (val cnid) k)) /\
         (!q. ~(q = word 0) /\ ~(q = pk)
              ==> kv m' q = kv m q /\ pkv m' q = pkv m q)) /\
        LENGTH(pub (val cnid) k) = val ccs /\
        d = tls_key_share_server(ciana,pub (val cnid) k) /\
        s2n_hssh_slot kx' s2n_ecdhe_server_curve =
        s2n_hssh_slot kx s2n_ecdhe_server_curve /\
        s2n_hssh_slot kx' s2n_ecdhe_client_curve =
        s2n_hssh_slot kx s2n_ecdhe_client_curve /\
        s2n_hssh_slot kx' s2n_ecdhe_client_pkey =
        s2n_hssh_slot kx s2n_ecdhe_client_pkey /\
        s2n_hssh_slot kx' 616 = s2n_hssh_slot kx 616 /\
        s2n_hssh_slot kx' 624 = s2n_hssh_slot kx 624 /\
        s2n_hssh_slot kx' 632 = s2n_hssh_slot kx 632 /\
        s2n_hssh_slot kx' 640 = s2n_hssh_slot kx 640 /\
        s2n_hssh_slot kx' 664 = s2n_hssh_slot kx 664 /\
        s2n_hssh_slot kx' 672 = s2n_hssh_slot kx 672 /\
        s2n_hssh_slot kx' 752 = s2n_hssh_slot kx 752 /\
        s2n_hssh_slot kx' 768 = s2n_hssh_slot kx 768 /\
        s2n_hssh_slot kx' 776 = s2n_hssh_slot kx 776 /\
        s2n_hssh_slot kx' 856 = s2n_hssh_slot kx 856`;;

(* The relations of the three types of the list of the TLS 1.3 ServerHello:  *)
(* supported_versions (0) and pre_shared_key (2) change nothing, key_share   *)
(* (1) is the callback above.                                                *)

let s2n_shkx_J_gcc13_O2 = new_definition
 `s2n_shkx_J_gcc13_O2 (kv:num->int64->kex_obj option)
    (pkv:num->int64->num option) (pub:num->num->byte list) (ciana:int16)
    (cnid:int32) (ccs:byte) (j:num) (d:byte list) (kx:num) (kx':num)
    (m:num) (m':num) <=>
    if j = 1 then s2n_hssh_jks kv pkv pub ciana cnid ccs d kx kx' m m'
    else kx' = kx /\ m' = m`;;

(* ------------------------------------------------------------------------- *)
(* The tie on pkv (see the header): kex calls keep the signing keys of the   *)
(* other pointers.                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_pkv_tie = new_definition
 `s2n_hssh_pkv_tie (kv:num->int64->kex_obj option) (ko:num->K)
    (pkv:num->int64->num option) <=>
    !m1 m2 (p:int64).
       ko m1 = ko m2 /\
       (!q. ~(q = word 0) /\ ~(q = p) ==> kv m2 q = kv m1 q)
       ==> !q. ~(q = word 0) /\ ~(q = p) ==> pkv m2 q = pkv m1 q`;;
