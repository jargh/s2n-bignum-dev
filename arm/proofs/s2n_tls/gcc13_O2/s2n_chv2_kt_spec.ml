(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The K/T lemma for the receive callbacks of the extensions of a            *)
(* ClientHello (package C2 of the ClientHello chain): the facts that the     *)
(* statements of s2n_process_client_hello_gen_spec.ml and                    *)
(* s2n_client_hello_recv_gen_spec.ml assume about every state (m',ccp) that  *)
(* the loop over the 20 extension types can reach (s2n_elg_reach_gcc13_O2    *)
(* of s2n_extension_list_process_gen_spec.ml), and the closure facts that    *)
(* the lift of s2n_establish_session needs about them.                       *)
(*                                                                           *)
(* THE RELATIONS. The statements of the chain leave the outcome relations of *)
(* the callbacks to the user: R i c m c' m' (the callback of the type i,     *)
(* called with the connection bytes c and AWS-LC's region m, succeeds and    *)
(* leaves c' and m'), E, and for the types whose entry is missing the        *)
(* result mb i c, the contents mw' i c of the region (wo i,wl i) and the     *)
(* error merr i c of the if_missing function. This file gives them: a        *)
(* SUMMARY relation S2N_KT_RS of each callback, which says what the callback *)
(* does to the connection in the scope of the handler (the bytes that it may *)
(* write, and the few facts about the bytes written that the chain needs)    *)
(* and to AWS-LC's region (it keeps the contents, except the key share       *)
(* callback, which keeps the digest contexts, the decoder mdr), and the      *)
(* results of the if_missing functions. The callbacks meet the generalized   *)
(* contract for them (s2n_chv2_callbacks_spec.ml, lemmas S2N_KT_INST_xx),    *)
(* under the hypotheses of the scope: that is the part of the work that      *)
(* reads the callbacks. This file does not read them: the lemma of the loop, *)
(* by induction over the reachable states, uses the summaries only.          *)
(*                                                                           *)
(* WHAT THE SUMMARIES SAY (the types in the order of the table of the        *)
(* library, list 0 of s2n_extension_lists: 0 supported_versions, 1           *)
(* supported_groups, 2 key_share, 3 signature_algorithms, 4 server_name, 5   *)
(* alpn, 6 npn, 7 status_request, 8 sct, 9 max_fragment_length, 10           *)
(* session_ticket, 11 ec_point_formats, 12 pq_kem, 13 renegotiation_info,    *)
(* 14 cookie, 15 quic_transport_parameters, 16 psk_key_exchange_modes, 17    *)
(* early_data, 18 extended_master_secret, 19 pre_shared_key):                *)
(*  - every callback leaves the bytes of the connection that it does not     *)
(*    write as they were (S2N_KT_SAME with the ranges S2N_KT_W j: 1040 bytes *)
(*    in all) and AWS-LC's region as it was (but key_share, which creates    *)
(*    the key of the client);                                                *)
(*  - supported_versions leaves the actual protocol version 34 (the hello    *)
(*    offers TLS 1.3, the server supports it: the hypotheses of its lemma);  *)
(*  - supported_groups leaves the curves recorded NULL or curves of the      *)
(*    server's preferences whose code the hello offers, and no hybrid group; *)
(*  - key_share leaves the curve of the client NULL or a curve of the        *)
(*    preferences, with the key of AWS-LC that is the public key of the      *)
(*    client's share for that curve (a200's lemma), the handshake type       *)
(*    as it was or with the HelloRetryRequest bit, the early data state as   *)
(*    it was (unless it was 1), and no hybrid group;                         *)
(*  - signature_algorithms leaves at most 128 schemes; server_name and alpn  *)
(*    leave a NUL byte in their buffers; the four callbacks that set the     *)
(*    flag bits of the first word (npn, ec_point_formats, renegotiation_     *)
(*    info, extended_master_secret) change only bits 3, 4, 12 and 16;        *)
(*  - the types 15 (quic_transport_parameters) and 19 (pre_shared_key) are   *)
(*    never received in scope: their summary is false (an extension of that  *)
(*    type cannot be received, as in the exit classes of the machine).       *)
(* The if_missing functions: 13 (renegotiation_info) clears bit 3 of the     *)
(* first word, 17 (early_data) sets the early data state 2 from 0, and the   *)
(* others change nothing.                                                    *)
(*                                                                           *)
(* THE HYPOTHESES S2N_KT_HYP of the lemmas: the types of the loop are those  *)
(* of the table of the library (S2N_KT_STATIC); the hello has the extension  *)
(* supported_versions (it offers TLS 1.3, in the scope of the handler), no   *)
(* early_data extension, no extension of the table is marked processed, and  *)
(* the data of the types whose entry is missing are empty (S2N_KT_TABLE); the*)
(* connection at the entry of the loop has the bytes that the invariant of   *)
(* the handler gives (S2N_KT_ENTRY).                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_supported_groups_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_server_name_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_supported_sig_scheme_list_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_size"; "s2n_connection__actual_protocol_version";
   "s2n_connection__early_data_state";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__renegotiation";
   "s2n_connection__handshake__renegotiation_bit";
   "S2N_ERR_MISSING_EXTENSION"; "S2N_ERR_INVALID_EARLY_DATA_STATE";
   "S2N_ERR_UNSUPPORTED_EXTENSION"];;

(* ------------------------------------------------------------------------- *)
(* Bytes of the connection outside a list of ranges: S2N_KT_SAME w c c' says *)
(* that the bytes of c' at the offsets that are in no range of w are those   *)
(* of c.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_IN = define
 `(S2N_KT_IN (q:num) ([]:(num#num)list) <=> F) /\
  (S2N_KT_IN q (CONS (p,l) w) <=> (p <= q /\ q < p + l) \/ S2N_KT_IN q w)`;;

let S2N_KT_SAME = new_definition
 `S2N_KT_SAME (w:(num#num)list) (c:num) (c':num) <=>
    !q. q < s2n_connection_size /\ ~S2N_KT_IN q w
        ==> s2n_elp_bytes_gcc13_O2 c' q 1 = s2n_elp_bytes_gcc13_O2 c q 1`;;

(* the range (p,l) lies in one of the ranges of w *)

let S2N_KT_INSIDE = define
 `(S2N_KT_INSIDE (p:num,l:num) ([]:(num#num)list) <=> F) /\
  (S2N_KT_INSIDE (p,l) (CONS (p',l') w) <=>
     (p' <= p /\ p + l <= p' + l') \/ S2N_KT_INSIDE (p,l) w)`;;

(* every range of w lies in a range of w' *)

let S2N_KT_SUB = define
 `(S2N_KT_SUB ([]:(num#num)list) (w':(num#num)list) <=> T) /\
  (S2N_KT_SUB (CONS (p,l) w) w' <=>
     S2N_KT_INSIDE (p,l) w' /\ S2N_KT_SUB w w')`;;

(* the range (p,l) is apart from the ranges of w *)

let S2N_KT_DISJ = define
 `(S2N_KT_DISJ (p:num,l:num) ([]:(num#num)list) <=> T) /\
  (S2N_KT_DISJ (p,l) (CONS (p',l') w) <=>
     (p + l <= p' \/ p' + l' <= p) /\ S2N_KT_DISJ (p,l) w)`;;

(* ------------------------------------------------------------------------- *)
(* The 20 types of the list 0 of the library: their IANA values, response    *)
(* flags and minimum versions (s2n_lib_static_ch of toplevel_mem.ml), and    *)
(* the ranges of the connection that the callback of each may write in the   *)
(* scope (writes.txt of the plan; the key_share callback writes the three    *)
(* words of the handshake only when it asks for a HelloRetryRequest).        *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_IANA = new_definition
 `S2N_KT_IANA (j:num) : int16 =
    word(EL j [43; 10; 51; 13; 0; 16; 13172; 5; 18; 1; 35; 11; 65025; 65281;
               44; 57; 45; 42; 23; 41])`;;

let S2N_KT_RESP = new_definition
 `S2N_KT_RESP (j:num) : byte = word(if j = 14 then 1 else 0)`;;

let S2N_KT_MINV = new_definition
 `S2N_KT_MINV (j:num) : int16 =
    word(if j = 2 \/ j = 14 \/ j = 15 \/ j = 16 \/ j = 19 then 34 else 0)`;;

let S2N_KT_W = new_definition
 `S2N_KT_W (j:num) : (num#num)list =
    if j = 0 then [(161,1); (163,1); (1857,1)]
    else if j = 1 then [(600,8); (616,32); (664,16); (752,8); (872,32)]
    else if j = 2 then [(648,16); (768,104); (2028,4); (2060,4); (4120,4)]
    else if j = 3 then [(1156,257)]
    else if j = 4 then [(2128,256)]
    else if j = 5 then [(2384,256)]
    else if j = 6 \/ j = 11 \/ j = 13 \/ j = 18 then [(0,3)]
    else if j = 7 then [(2640,4)]
    else if j = 8 then [(2672,4)]
    else if j = 12 then [(1008,12)]
    else if j = 16 then [(1600,4)]
    else if j = 17 then [(2028,4); (2060,4); (4120,4)]
    else []`;;

(* the region that the if_missing function of the type j may write           *)

let S2N_KT_WO = new_definition
 `S2N_KT_WO (j:num) : num = if j = 17 then 4120 else 0`;;

let S2N_KT_WL = new_definition
 `S2N_KT_WL (j:num) : num = if j = 13 \/ j = 17 then 4 else 0`;;

(* all the ranges that the loop may write: the union of the above, the       *)
(* bitmaps of the extensions (83,6), and the processed flag of each of the   *)
(* 21 entries of the table of the parsed extensions (2836 + 32 * id)         *)

let S2N_KT_WALL = new_definition
 `S2N_KT_WALL : (num#num)list =
    [(0,3); (161,1); (163,1); (600,8); (616,32); (648,16); (664,16); (752,8);
     (768,104); (872,32); (1008,12); (1156,257); (1600,4); (1857,1);
     (2028,4); (2060,4); (2064,2); (2088,1); (2128,256); (2384,256);
     (2640,4); (2672,4); (4120,4); (83,6);
     (2836,1); (2868,1); (2900,1); (2932,1); (2964,1); (2996,1); (3028,1);
     (3060,1); (3092,1); (3124,1); (3156,1); (3188,1); (3220,1); (3252,1);
     (3284,1); (3316,1); (3348,1); (3380,1); (3412,1); (3444,1); (3476,1)]`;;

(* ------------------------------------------------------------------------- *)
(* The groups that the hello offers, as the library decodes them from the    *)
(* data of the extension supported_groups (empty if it does not decode).     *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_GROUPS = new_definition
 `S2N_KT_GROUPS (l:byte list) : int16 list =
    if s2n_get_supported_groups_gcc13_O2 l = NONE then []
    else @gs. ?r. s2n_get_supported_groups_gcc13_O2 l = SOME(gs,r)`;;

(* ------------------------------------------------------------------------- *)
(* Facts about the connection bytes c that the summaries and the lemma use.  *)
(* ------------------------------------------------------------------------- *)

(* the four curves recorded (616 + 8 k) are NULL or the curve cp k of the    *)
(* preferences (k < nc) whose code is among those of gs                      *)

let S2N_KT_CURS = new_definition
 `S2N_KT_CURS (nc:num) (cp:num->int64) (cid:num->int16) (gs:int16 list)
    (c:num) <=>
    !k. k < 4
        ==> word(s2n_elp_bytes_gcc13_O2 c (616 + 8 * k) 8):int64 = word 0 \/
            (k < nc /\ word(s2n_elp_bytes_gcc13_O2 c (616 + 8 * k) 8) = cp k /\
             MEM (cid k) gs)`;;

(* the curve of the client (648) is NULL or a curve of the preferences       *)

let S2N_KT_CUR0 = new_definition
 `S2N_KT_CUR0 (nc:num) (cp:num->int64) (c:num) <=>
    word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0 \/
    ?j. j < nc /\ word(s2n_elp_bytes_gcc13_O2 c 648 8) = cp j`;;

(* the six slots of the hybrid groups of the key exchange are NULL           *)

let S2N_KT_KEMZ = new_definition
 `S2N_KT_KEMZ (c:num) <=>
    s2n_elp_bytes_gcc13_O2 c 664 8 = 0 /\ s2n_elp_bytes_gcc13_O2 c 672 8 = 0 /\
    s2n_elp_bytes_gcc13_O2 c 752 8 = 0 /\ s2n_elp_bytes_gcc13_O2 c 768 8 = 0 /\
    s2n_elp_bytes_gcc13_O2 c 776 8 = 0 /\ s2n_elp_bytes_gcc13_O2 c 856 8 = 0`;;

(* the key of the client (656) is NULL if its curve is, and otherwise the    *)
(* public key of a share of the hello (ks) for a curve of the preferences:   *)
(* the object of AWS-LC's region m' at the key has the value of that point   *)

let S2N_KT_KEYS = new_definition
 `S2N_KT_KEYS (nc:num) (cp:num->int64) (cid:num->int16) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (ks:(int16#byte list)list) (c:num) (m:num) <=>
    (word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0
     ==> word(s2n_elp_bytes_gcc13_O2 c 656 8):int64 = word 0) /\
    (~(word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0)
     ==> ~(word(s2n_elp_bytes_gcc13_O2 c 656 8):int64 = word 0) /\
         ?j k. j < nc /\ word(s2n_elp_bytes_gcc13_O2 c 648 8) = cp j /\
               MEM (cid j,k) ks /\
               kv m (word(s2n_elp_bytes_gcc13_O2 c 656 8)) =
               SOME(Kex_pkey(Evp_pkey_public (val(cnid j))
                              (ptf (val(cnid j)) k))))`;;

(* the bits of the first word that the callbacks keep                        *)

let S2N_KT_WORD = new_definition
 `S2N_KT_WORD (c:num) : int32 =
    word_and (word(s2n_elp_bytes_gcc13_O2 c 0 4):int32)
             (word S2N_CHV2_WORD_KEEP)`;;

(* ------------------------------------------------------------------------- *)
(* The summary relation S2N_KT_RS of the receive callback of the type j: from*)
(* the bytes c of the connection and the contents m of AWS-LC's region, it   *)
(* succeeds and leaves the bytes c' and the contents m' (d j: the data of    *)
(* the extension; nc, cp, cid, cnid: the number, the pointers, the codes and *)
(* the libcrypto numbers of the curves of the preferences; kv: the decoder   *)
(* of the objects of AWS-LC; ptf: the public key of a group for a point).    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The extension of the type j is in the table of the hello (its data        *)
(* pointer is not NULL).                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_PRES = new_definition
 `S2N_KT_PRES (pt:num) (j:num) <=>
    ~(s2n_elp_pdata_gcc13_O2 pt
        (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j)) = word 0)`;;

let S2N_KT_SLOTS = new_definition
 `S2N_KT_SLOTS (c:num) (j:num) : int64 =
    word(s2n_elp_bytes_gcc13_O2 c (616 + 8 * j) 8)`;;

(* the list of signature schemes ss is recorded in the connection c: the     *)
(* count (the byte at 1412) and the entries (2 bytes each from 1156)         *)

let S2N_KT_SIGS = new_definition
 `S2N_KT_SIGS (ss:int16 list) (c:num) <=>
    LENGTH ss <= 128 /\ s2n_elp_bytes_gcc13_O2 c 1412 1 = LENGTH ss /\
    !i. i < LENGTH ss
        ==> word(s2n_elp_bytes_gcc13_O2 c (1156 + 2 * i) 2):int16 = EL i ss`;;

let S2N_KT_RS = new_definition
 `S2N_KT_RS (mdr:num->int64->num->(byte)list->bool) (d:num->byte list)
    (nc:num) (cp:num->int64) (cid:num->int16)
    (csz:num->byte) (cnid:num->int32) (kv:num->int64->kex_obj option)
    (ptf:num->byte list->byte list) (j:num) (c:num) (m:num) (c':num)
    (m':num) <=>
    j < 20 /\ ~(j = 15) /\ ~(j = 19) /\
    S2N_KT_SAME (S2N_KT_W j) c c' /\
    (j = 2 \/ m' = m) /\ mdr m' = mdr m /\
    (j = 0 ==> s2n_elp_bytes_gcc13_O2 c' 163 1 = 34) /\
    (j = 1
     ==> (!k. k < 4
              ==> S2N_KT_SLOTS c' k =
                  s2n_sg_curve_slot_gcc13_O2 nc cp cid
                   (S2N_KT_GROUPS (d 1)) (S2N_KT_SLOTS c) k) /\
         ((?gs r. s2n_get_supported_groups_gcc13_O2 (d 1) = SOME(gs,r))
          ==> word(s2n_elp_bytes_gcc13_O2 c' 600 8):int64 =
              s2n_sg_curve_choice_gcc13_O2 nc
               (s2n_sg_curve_slot_gcc13_O2 nc cp cid (S2N_KT_GROUPS (d 1))
                 (S2N_KT_SLOTS c))) /\
         (s2n_get_supported_groups_gcc13_O2 (d 1) = NONE
          ==> s2n_elp_bytes_gcc13_O2 c' 600 8 =
              s2n_elp_bytes_gcc13_O2 c 600 8) /\
         (S2N_KT_KEMZ c ==> S2N_KT_KEMZ c')) /\
    (j = 2
     ==> (S2N_KT_KEMZ c ==> S2N_KT_KEMZ c') /\
         (word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0 /\
          word(s2n_elp_bytes_gcc13_O2 c 656 8):int64 = word 0
          ==> (?ks vc. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[]) /\
                       LENGTH vc = LENGTH ks /\
                       word(s2n_elp_bytes_gcc13_O2 c' 648 8):int64 =
                       s2n_key_share_curve_gcc13_O2 nc cp cid csz
                        (S2N_KT_SLOTS c) (word 0)
                        (s2n_key_share_zip_gcc13_O2 ks vc)) /\
              (!ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
                      ==> S2N_KT_KEYS nc cp cid cnid kv ptf ks c' m')) /\
         (33 < val(word(s2n_elp_bytes_gcc13_O2 c 163 1):byte) /\
          bit 4 (word(s2n_elp_bytes_gcc13_O2 c 2028 4):int32)
          ==> !ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
                     ==> LENGTH ks = 1) /\
         (s2n_elp_bytes_gcc13_O2 c' 2028 4 = s2n_elp_bytes_gcc13_O2 c 2028 4 \/
          s2n_elp_bytes_gcc13_O2 c' 2028 4 =
          val(word_or (word(s2n_elp_bytes_gcc13_O2 c 2028 4):int32)
                      (word 16))) /\
         (~(s2n_elp_bytes_gcc13_O2 c 4120 4 = 1)
          ==> s2n_elp_bytes_gcc13_O2 c' 4120 4 =
              s2n_elp_bytes_gcc13_O2 c 4120 4)) /\
    (j = 3
     ==> (s2n_elp_bytes_gcc13_O2 c 1412 1 <= 128
          ==> s2n_elp_bytes_gcc13_O2 c' 1412 1 <= 128) /\
         (!ss r. s2n_get_sig_scheme_list_gcc13_O2 (d 3) = SOME(SOME ss,r)
                 ==> S2N_KT_SIGS ss c')) /\
    (j = 4
     ==> (s2n_elp_bytes_gcc13_O2 c 2383 1 = 0
          ==> s2n_elp_bytes_gcc13_O2 c' 2383 1 = 0) /\
         (~(s2n_elp_bytes_gcc13_O2 c' 2128 1 = 0)
          ==> ~(s2n_elp_bytes_gcc13_O2 c 2128 1 = 0) \/ ~(d 4 = [])) /\
         (!h r. s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                ~(h = []) /\ LENGTH h < 256
                ==> word(s2n_elp_bytes_gcc13_O2 c' 2128 1):byte = HD h) /\
         (~(?h r. s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                  ~(h = []) /\ LENGTH h < 256)
          ==> s2n_elp_bytes_gcc13_O2 c' 2128 1 =
              s2n_elp_bytes_gcc13_O2 c 2128 1)) /\
    (j = 5
     ==> ((?i. i < 256 /\
              (s2n_elp_bytes_gcc13_O2 c 2384 256 DIV 2 EXP (8 * i)) MOD
              256 = 0)
          ==> (?i. i < 256 /\
                   (s2n_elp_bytes_gcc13_O2 c' 2384 256 DIV 2 EXP (8 * i)) MOD
                   256 = 0))) /\
    ((j = 6 \/ j = 11 \/ j = 13 \/ j = 18)
     ==> S2N_KT_WORD c' = S2N_KT_WORD c)`;;

(* the error relation: the callbacks keep the contents of AWS-LC's region    *)
(* but key_share, whose error outcome allows what its contract allows        *)

let S2N_KT_ES = new_definition
 `S2N_KT_ES (j:num) (c:num) (m:num) (e:num) (m':num) <=>
    j = 2 \/ m' = m`;;

(* ------------------------------------------------------------------------- *)
(* The summary of the if_missing function of the type j that is called for a *)
(* missing entry: the bytes that it may write, the first word of 13, and the *)
(* early data state of 17 (2 from 0, as it was from 2 and 4).                *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_WM = new_definition
 `S2N_KT_WM (j:num) : (num#num)list =
    if j = 13 then [(0,3)] else if j = 17 then [(4120,4)] else []`;;

let S2N_KT_MS = new_definition
 `S2N_KT_MS (j:num) (c:num) (c':num) <=>
    j < 20 /\ S2N_KT_SAME (S2N_KT_WM j) c c' /\
    (j = 13 ==> S2N_KT_WORD c' = S2N_KT_WORD c) /\
    (j = 17 ==> s2n_elp_bytes_gcc13_O2 c' 4120 4 =
                (if s2n_elp_bytes_gcc13_O2 c 4120 4 = 0 then 2
                 else s2n_elp_bytes_gcc13_O2 c 4120 4))`;;

(* the outcome of the call of the type j, with its entry in the table (the   *)
(* receive callback) or without it (the if_missing function, or nothing)     *)

let S2N_KT_OUT = new_definition
 `S2N_KT_OUT (mdr:num->int64->num->(byte)list->bool) (d:num->byte list)
    (nc:num) (cp:num->int64) (cid:num->int16)
    (csz:num->byte) (cnid:num->int32) (kv:num->int64->kex_obj option)
    (ptf:num->byte list->byte list) (pt:num) (j:num) (c:num) (m:num)
    (c':num) (m':num) <=>
    if S2N_KT_PRES pt j
    then S2N_KT_RS mdr d nc cp cid csz cnid kv ptf j c m c' m'
    else S2N_KT_MS j c c' /\ m' = m`;;

(* ------------------------------------------------------------------------- *)
(* The outcomes of the if_missing functions of the types whose entry is      *)
(* missing: success (mb), the contents mw' of the region (wo,wl), and the    *)
(* error (merr), for the connection bytes c. The function of 13 clears bit 3 *)
(* of the first word unless the handshake is a renegotiation; that of 14     *)
(* (a response) is skipped in scope but always fails; that of 17 sets the    *)
(* early data state 2 from 0 and keeps 2 and 4; that of 19 fails if the      *)
(* early data state is 1; the others succeed and change nothing.             *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_MB = new_definition
 `S2N_KT_MB (j:num) (c:num) : bool =
    if j = 13
    then ~bit s2n_connection__handshake__renegotiation_bit
           (word(c DIV 2 EXP (8 * s2n_connection__handshake__renegotiation))
            :byte)
    else if j = 14 then F
    else if j = 17
    then s2n_elp_bytes_gcc13_O2 c s2n_connection__early_data_state 4 = 0 \/
         s2n_elp_bytes_gcc13_O2 c s2n_connection__early_data_state 4 = 2 \/
         s2n_elp_bytes_gcc13_O2 c s2n_connection__early_data_state 4 = 4
    else if j = 19
    then ~(word(c DIV 2 EXP (8 * s2n_connection__early_data_state)):int32 =
           word 1)
    else T`;;

let S2N_KT_MW = new_definition
 `S2N_KT_MW (j:num) (c:num) : num =
    if j = 13
    then (if bit s2n_connection__handshake__renegotiation_bit
               (word(c DIV 2 EXP
                      (8 * s2n_connection__handshake__renegotiation)):byte)
          then s2n_elp_bytes_gcc13_O2 c 0 4
          else val(word_and (word(s2n_elp_bytes_gcc13_O2 c 0 4):int32)
                            (word 0xfffffff7)))
    else if j = 17
    then (if s2n_elp_bytes_gcc13_O2 c s2n_connection__early_data_state 4 = 0
          then 2
          else s2n_elp_bytes_gcc13_O2 c s2n_connection__early_data_state 4)
    else s2n_elp_bytes_gcc13_O2 c (S2N_KT_WO j) (S2N_KT_WL j)`;;

let S2N_KT_MERR = new_definition
 `S2N_KT_MERR (j:num) (c:num) : num =
    if j = 14 then S2N_ERR_MISSING_EXTENSION
    else if j = 17 then S2N_ERR_INVALID_EARLY_DATA_STATE
    else if j = 19 then S2N_ERR_UNSUPPORTED_EXTENSION
    else 0`;;

(* ------------------------------------------------------------------------- *)
(* The bitmap of the extensions received (the 3 bytes at 83): after i calls  *)
(* the bit of the id of the type j (a request: not 14) is set exactly if j < *)
(* i and the extension is in the table of the hello (pt).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_BM = new_definition
 `S2N_KT_BM (pt:num) (i:num) (c:num) <=>
    !j. j < 20 /\ ~(j = 14)
        ==> (ODD(s2n_elp_bytes_gcc13_O2 c 83 3 DIV
                 2 EXP s2n_extension_id_gcc13_O2 (S2N_KT_IANA j)) <=>
             j < i /\ S2N_KT_PRES pt j)`;;

(* ------------------------------------------------------------------------- *)
(* The facts about the connection that hold at the entry of the loop (the    *)
(* bytes ccx, with the table pt of the hello at 2808): the hypotheses of the *)
(* lemma, from the invariant of the handler and the steps of the chain       *)
(* before the extensions. The preferences of the curves are nc, cp, cid; gs  *)
(* the groups of the hello.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_ENTRY = new_definition
 `S2N_KT_ENTRY (ccx:num) (nc:num) (cp:num->int64) (cid:num->int16)
    (gs:int16 list) <=>
    nc <= 4 /\
    s2n_elp_bytes_gcc13_O2 ccx 83 3 = 0 /\
    s2n_elp_bytes_gcc13_O2 ccx 1412 1 <= 128 /\
    s2n_elp_bytes_gcc13_O2 ccx 2383 1 = 0 /\
    (?q. q < 256 /\
         (s2n_elp_bytes_gcc13_O2 ccx 2384 256 DIV 2 EXP (8 * q)) MOD
         256 = 0) /\
    S2N_KT_CURS nc cp cid gs ccx /\
    word(s2n_elp_bytes_gcc13_O2 ccx 648 8):int64 = word 0 /\
    word(s2n_elp_bytes_gcc13_O2 ccx 656 8):int64 = word 0 /\
    S2N_KT_KEMZ ccx /\
    (s2n_elp_bytes_gcc13_O2 ccx 4120 4 = 0 \/
     s2n_elp_bytes_gcc13_O2 ccx 4120 4 = 2)`;;

(* The hello and the table: the hello has the extension supported_versions   *)
(* (type 0; it offers TLS 1.3 in the scope of the handler), the entries of   *)
(* the table have no processed flag, the hello has no early_data extension   *)
(* (type 42), and the data of the types whose entry is missing are empty.    *)

let S2N_KT_TABLE = new_definition
 `S2N_KT_TABLE (d:num->byte list) (pt:num) <=>
    S2N_KT_PRES pt 0 /\
    (!e. e < 21 ==> ~bit 0 (s2n_elp_pproc_gcc13_O2 pt e)) /\
    s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 (word 42)) = word 0 /\
    (!j. j < 20 /\ ~S2N_KT_PRES pt j ==> d j = [])`;;

(* The table of the library (list 0): the IANA values, the response flags    *)
(* and the minimum versions of the types, as the statements name them.       *)

let S2N_KT_STATIC = new_definition
 `S2N_KT_STATIC (n:num) (iana:num->int16) (resp:num->byte)
    (minv:num->int16) <=>
    n = 20 /\
    !j. j < 20
        ==> iana j = S2N_KT_IANA j /\ resp j = S2N_KT_RESP j /\
            minv j = S2N_KT_MINV j`;;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop: the facts about the bytes c and the contents m *)
(* of AWS-LC's region after i calls.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_INV0 = new_definition
 `S2N_KT_INV0 (d:num->byte list) (ccx:num) (nc:num) (cp:num->int64)
    (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (pt:num) (i:num) (m:num) (c:num) <=>
    S2N_KT_SAME S2N_KT_WALL ccx c /\
    S2N_KT_WORD c = S2N_KT_WORD ccx /\
    s2n_elp_bytes_gcc13_O2 c 1412 1 <= 128 /\
    s2n_elp_bytes_gcc13_O2 c 2383 1 = 0 /\
    (?q. q < 256 /\
         (s2n_elp_bytes_gcc13_O2 c 2384 256 DIV 2 EXP (8 * q)) MOD 256 = 0) /\
    (1 <= i ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34) /\
    S2N_KT_CURS nc cp cid (S2N_KT_GROUPS (d 1)) c /\
    S2N_KT_CUR0 nc cp c /\ S2N_KT_KEMZ c /\
    (i <= 1 ==> !k. k < 4 ==> S2N_KT_SLOTS c k = S2N_KT_SLOTS ccx k) /\
    (2 <= i
     ==> !k. k < 4
             ==> S2N_KT_SLOTS c k =
                 s2n_sg_curve_slot_gcc13_O2 nc cp cid (S2N_KT_GROUPS (d 1))
                  (S2N_KT_SLOTS ccx) k) /\
    (i <= 1 ==> s2n_elp_bytes_gcc13_O2 c 600 8 =
                s2n_elp_bytes_gcc13_O2 ccx 600 8) /\
    (2 <= i
     ==> ((S2N_KT_PRES pt 1 /\
           (?gs r. s2n_get_supported_groups_gcc13_O2 (d 1) = SOME(gs,r))
           ==> word(s2n_elp_bytes_gcc13_O2 c 600 8):int64 =
               s2n_sg_curve_choice_gcc13_O2 nc
                (s2n_sg_curve_slot_gcc13_O2 nc cp cid (S2N_KT_GROUPS (d 1))
                  (S2N_KT_SLOTS ccx))) /\
          (~(S2N_KT_PRES pt 1 /\
             (?gs r. s2n_get_supported_groups_gcc13_O2 (d 1) = SOME(gs,r)))
           ==> s2n_elp_bytes_gcc13_O2 c 600 8 =
               s2n_elp_bytes_gcc13_O2 ccx 600 8))) /\
    (i <= 2 ==> s2n_elp_bytes_gcc13_O2 c 648 16 =
                s2n_elp_bytes_gcc13_O2 ccx 648 16) /\
    (3 <= i
     ==> (S2N_KT_PRES pt 2
          ==> ?ks vc. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[]) /\
                      LENGTH vc = LENGTH ks /\
                      word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 =
                      s2n_key_share_curve_gcc13_O2 nc cp cid csz
                       (S2N_KT_SLOTS c) (word 0)
                       (s2n_key_share_zip_gcc13_O2 ks vc)) /\
         (~S2N_KT_PRES pt 2
          ==> word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0)) /\
    (!ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
            ==> S2N_KT_KEYS nc cp cid cnid kv ptf ks c m) /\
    (s2n_elp_bytes_gcc13_O2 c 2028 4 = s2n_elp_bytes_gcc13_O2 ccx 2028 4 \/
     s2n_elp_bytes_gcc13_O2 c 2028 4 =
     val(word_or (word(s2n_elp_bytes_gcc13_O2 ccx 2028 4):int32) (word 16))) /\
    (i <= 2 ==> s2n_elp_bytes_gcc13_O2 c 2028 4 =
                s2n_elp_bytes_gcc13_O2 ccx 2028 4) /\
    (i <= 17 ==> s2n_elp_bytes_gcc13_O2 c 4120 4 =
                 s2n_elp_bytes_gcc13_O2 ccx 4120 4) /\
    (18 <= i ==> s2n_elp_bytes_gcc13_O2 c 4120 4 = 2) /\
    s2n_elp_bytes_gcc13_O2 c 2088 1 = s2n_elp_bytes_gcc13_O2 ccx 2088 1 /\
    s2n_elp_bytes_gcc13_O2 c 2064 2 = s2n_elp_bytes_gcc13_O2 ccx 2064 2 /\
    (~(s2n_elp_bytes_gcc13_O2 c 2128 1 = 0)
     ==> ~(s2n_elp_bytes_gcc13_O2 ccx 2128 1 = 0) \/
         (S2N_KT_PRES pt 4 /\ ~(d 4 = []))) /\
    (3 <= i
     ==> (S2N_KT_PRES pt 2 /\
          bit 4 (word(s2n_elp_bytes_gcc13_O2 ccx 2028 4):int32)
          ==> !ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
                     ==> LENGTH ks = 1)) /\
    (4 <= i
     ==> (S2N_KT_PRES pt 3
          ==> !ss r. s2n_get_sig_scheme_list_gcc13_O2 (d 3) = SOME(SOME ss,r)
                     ==> S2N_KT_SIGS ss c)) /\
    (i <= 4 ==> s2n_elp_bytes_gcc13_O2 c 2128 1 =
                s2n_elp_bytes_gcc13_O2 ccx 2128 1) /\
    (5 <= i
     ==> (!h r. S2N_KT_PRES pt 4 /\
                s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                ~(h = []) /\ LENGTH h < 256
                ==> word(s2n_elp_bytes_gcc13_O2 c 2128 1):byte = HD h) /\
         (~(S2N_KT_PRES pt 4 /\
            ?h r. s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                  ~(h = []) /\ LENGTH h < 256)
          ==> s2n_elp_bytes_gcc13_O2 c 2128 1 =
              s2n_elp_bytes_gcc13_O2 ccx 2128 1))`;;

let S2N_KT_INV = new_definition
 `S2N_KT_INV (d:num->byte list) (ccx:num) (nc:num) (cp:num->int64)
    (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (pt:num) (i:num) (m:num) (c:num) <=>
    S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt i m c /\
    S2N_KT_BM pt i c`;;

(* ------------------------------------------------------------------------- *)
(* The lemmas of the induction (statements; proofs in s2n_chv2_kt_proof.ml). *)
(* HYP is the conjunction of the hypotheses of the lemma.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_HYP = new_definition
 `S2N_KT_HYP (n:num) (iana:num->int16) (resp:num->byte) (minv:num->int16)
    (d:num->byte list) (pt:num) (ccx:num) (nc:num) (cp:num->int64)
    (cid:num->int16) <=>
    S2N_KT_STATIC n iana resp minv /\ S2N_KT_TABLE d pt /\
    S2N_KT_ENTRY ccx nc cp cid (S2N_KT_GROUPS (d 1))`;;

(* the state before the first call *)

let S2N_KT_INIT_STMT =
 `!d ccx nc cp cid csz cnid kv ptf pt m n iana resp minv.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid
    ==> S2N_KT_INV d ccx nc cp cid csz cnid kv ptf pt 0 m ccx`;;

(* one call of the loop, from a state with the invariant at j *)

let S2N_KT_STEP_STMT =
 `!(mdr:num->int64->num->(byte)list->bool) d ccx nc cp cid csz cnid kv ptf
   pt n iana resp minv j m c m' c1.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
    j < 20 /\ S2N_KT_INV d ccx nc cp cid csz cnid kv ptf pt j m c /\
    s2n_elg_step_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS mdr d nc cp cid csz cnid kv ptf) pt j m c m' c1
    ==> S2N_KT_INV d ccx nc cp cid csz cnid kv ptf pt (SUC j) m' c1 /\
        mdr m' = mdr m`;;

(* the reachable states after i <= 20 calls *)

let S2N_KT_REACH_STMT =
 `!(mdr:num->int64->num->(byte)list->bool) d ccx nc cp cid csz cnid kv ptf
   pt n iana resp minv i m0 m' c'.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
    i <= 20 /\
    s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS mdr d nc cp cid csz cnid kv ptf) pt ccx m0 i m' c'
    ==> S2N_KT_INV d ccx nc cp cid csz cnid kv ptf pt i m' c' /\
        mdr m' = mdr m0`;;

let S2N_KT_INIT = assume_spec S2N_KT_INIT_STMT;;

let S2N_KT_STEP = assume_spec S2N_KT_STEP_STMT;;

let S2N_KT_REACH = assume_spec S2N_KT_REACH_STMT;;

(* ------------------------------------------------------------------------- *)
(* The K/T block of s2n_process_client_hello_gen_spec.ml and                 *)
(* s2n_client_hello_recv_gen_spec.ml for the relations of this file, without *)
(* its last conjunct, about the callbacks of the key exchange of the suites  *)
(* (S2N_KT_KEX_STMT of s2n_chv2_callbacks_spec.ml): for every state that the *)
(* loop can reach, the bytes of the connection outside S2N_CHV2_KEEPS_LIST   *)
(* and the masked first word are those of the entry, and the facts that      *)
(* follow from the callbacks about the hello of the scope.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_PURE_STMT =
 `!(mdr:num->int64->num->(byte)list->bool)
   (d:num->byte list) (ccx:num) (m:num) (n:num) (iana:num->int16)
   (resp:num->byte) (minv:num->int16) (pt:num) (ecnt:byte) (ecv:num->int64)
   (eids:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
   (config:int64) (override:int64) (cpolicy:int64) (gp:int64) (cnt:byte)
   (idv:num).
    S2N_KT_HYP n iana resp minv d pt ccx (val ecnt) ecv eids
    ==> (forall m' ccp. s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO
        S2N_KT_WL S2N_KT_MW S2N_KT_MB (S2N_KT_RS mdr d (val ecnt) ecv eids
        csz cnid kv ptf) pt ccx m n m' ccp ==> s2n_erg_keeps_gcc13_O2
        S2N_CHV2_KEEPS_LIST ccx ccp /\ word_and (word (s2n_elp_bytes_gcc13_O2
        ccp 0 4):int32) (word S2N_CHV2_WORD_KEEP) = word_and (word
        (s2n_elp_bytes_gcc13_O2 ccx 0 4):int32) (word S2N_CHV2_WORD_KEEP) /\
        mdr m' = mdr m /\
        (forall (sn:(byte)list) (flg:int32) (cv1:byte) (sv1:byte) (rf:byte)
        (htype2:int32) (a_cur:int64) (a_ptype:int32) (av0:byte) (sm:int32)
        (eds:int32) (sc:int64) (skg:int64) (skm:int64) (scv:int64) (cc:int64)
        (ckg:int64) (ckm:int64) (ckc:int64) (p0:int64) (p1:int64) (p2:int64)
        (p3:int64) (a_ss:(int16)list) (c1:num) (c2:num) (vmin:byte)
        (vact:byte) (d0:int16) (d1:int16) (d2:int16) (d3:int16) (cid:int16)
        (kd:num) (x2:int64). (LENGTH sn = 256 /\ num_of_bytelist sn =
        s2n_elp_bytes_gcc13_O2 ccp 2128 256) /\ word (s2n_elp_bytes_gcc13_O2
        ccp 0 4) = flg /\ word (s2n_elp_bytes_gcc13_O2 ccp 161 1) = cv1 /\
        word (s2n_elp_bytes_gcc13_O2 ccp 162 1) = sv1 /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 2056 1) = rf /\ s2n_elp_bytes_gcc13_O2 ccp
        912 3368 = c2 /\ word (s2n_elp_bytes_gcc13_O2 ccp 2028 4) = htype2 /\
        word (s2n_elp_bytes_gcc13_O2 ccp 1416 8) = a_cur /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 1152 4) = a_ptype /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 163 1) = av0 /\ s2n_elp_bytes_gcc13_O2 ccp
        4 900 = c1 /\ word (s2n_elp_bytes_gcc13_O2 ccp 2060 4) = sm /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 4120 4) = eds /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 600 8) = sc /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 664 8) = skg /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 672 8) = skm /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 752 8) = scv /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 648 8) = cc /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 768 8) = ckg /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 776 8) = ckm /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 856 8) = ckc /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 616 8) = p0 /\ word
        (s2n_elp_bytes_gcc13_O2 ccp (616 + 8) 8) = p1 /\ word
        (s2n_elp_bytes_gcc13_O2 ccp (616 + 16) 8) = p2 /\ word
        (s2n_elp_bytes_gcc13_O2 ccp (616 + 24) 8) = p3 /\
        s2n_elp_bytes_gcc13_O2 ccp 1412 1 = LENGTH a_ss /\ (forall i. i <
        LENGTH a_ss ==> word (s2n_elp_bytes_gcc13_O2 ccp (1156 + 2 * i) 2) =
        EL i a_ss) /\ vmin = (if val sv1 <= val cv1 then sv1 else cv1) /\ vact
        = (if val av0 <= 33 then vmin else av0) /\ d0 = S2N_CHV2_CURID ecnt
        ecv eids p0 /\ d1 = S2N_CHV2_CURID ecnt ecv eids p1 /\ d2 =
        S2N_CHV2_CURID ecnt ecv eids p2 /\ d3 = S2N_CHV2_CURID ecnt ecv eids
        p3 /\ cid = S2N_CHV2_CURID ecnt ecv eids cc /\ (s2n_sks_kind_gcc13_O2
        ((sc = word 0 <=> skg = word 0) \/ config = word 0 \/ override = word
        0 /\ cpolicy = word 0) ckg ckm skg (~(gp = word 0) /\
        s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt) < val
        cnt) cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val
        cnt)) = kd) /\ (s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3
        (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) = x2)
        ==> LENGTH a_ss <= 128 /\ (exists i. i < 256 /\ EL i sn = word 0) /\
        (exists i. i < 256 /\ (s2n_elp_bytes_gcc13_O2 ccp 2384 256 DIV 2 EXP
        (8 * i)) MOD 256 = 0) /\ val av0 = 34 /\ ALL (\p. p = word 0 \/
        (exists i. i < val ecnt /\ p = ecv i)) [p0; p1; p2; p3; cc]))`;;

let S2N_KT_PURE = assume_spec S2N_KT_PURE_STMT;;

(* ------------------------------------------------------------------------- *)
(* The closure facts that the lift of s2n_establish_session needs about the  *)
(* state after the extensions (CLOSURE.ml of the plan, with the forms that   *)
(* the bridge of the choices needs): the early data state is 2 (no early_    *)
(* data extension); the handshake type is that of the entry, or has the      *)
(* HelloRetryRequest bit; the maximum fragment length and its code are those *)
(* of the entry; the six slots of the hybrid groups are NULL; the slots of   *)
(* the four curves recorded are the function s2n_sg_curve_slot of the        *)
(* groups of the hello and the slots of the entry (and NULL or curves of the *)
(* preferences whose code the hello offers); the curve chosen at 600 is that *)
(* of s2n_sg_curve_choice if the hello has a supported_groups extension that *)
(* decodes, and that of the entry otherwise; the curve of the client at 648  *)
(* is NULL without key_share extension, and with one the fold                *)
(* s2n_key_share_curve of the shares of the hello with some verdicts of the  *)
(* library; its key is NULL or the public key of a share of the hello (nid   *)
(* and point of the curve of the client); the server name at 2128 is empty   *)
(* unless it was not or the hello has the extension; and the bits of the     *)
(* bitmap of the requests received (the 3 bytes at 83) are those of the      *)
(* extensions in the table of the hello, for the types that are requests     *)
(* (not 14); and the last byte of the server name (at 2383) is 0, as at the  *)
(* entry (no callback writes it: the server name callback copies at most 255 *)
(* bytes).                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_CLOSURE_STMT =
 `!(mdr:num->int64->num->(byte)list->bool)
   (d:num->byte list) (ccx:num) (m:num) (n:num) (iana:num->int16)
   (resp:num->byte) (minv:num->int16) (pt:num) (ecnt:byte) (ecv:num->int64)
   (eids:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list).
    S2N_KT_HYP n iana resp minv d pt ccx (val ecnt) ecv eids
    ==> !m' ccp.
          s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL
           S2N_KT_MW S2N_KT_MB
           (S2N_KT_RS mdr d (val ecnt) ecv eids csz cnid kv ptf) pt ccx m n m'
           ccp
          ==> s2n_elp_bytes_gcc13_O2 ccp 4120 4 = 2 /\
              (s2n_elp_bytes_gcc13_O2 ccp 2028 4 =
               s2n_elp_bytes_gcc13_O2 ccx 2028 4 \/
               s2n_elp_bytes_gcc13_O2 ccp 2028 4 =
               val(word_or (word(s2n_elp_bytes_gcc13_O2 ccx 2028 4):int32)
                           (word 16))) /\
              s2n_elp_bytes_gcc13_O2 ccp 2088 1 =
              s2n_elp_bytes_gcc13_O2 ccx 2088 1 /\
              s2n_elp_bytes_gcc13_O2 ccp 2064 2 =
              s2n_elp_bytes_gcc13_O2 ccx 2064 2 /\
              S2N_KT_KEMZ ccp /\
              S2N_KT_CURS (val ecnt) ecv eids (S2N_KT_GROUPS (d 1)) ccp /\
              (!k. k < 4
                   ==> S2N_KT_SLOTS ccp k =
                       s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids
                        (S2N_KT_GROUPS (d 1)) (S2N_KT_SLOTS ccx) k) /\
              ((S2N_KT_PRES pt 1 /\
                (?gs r. s2n_get_supported_groups_gcc13_O2 (d 1) = SOME(gs,r))
                ==> word(s2n_elp_bytes_gcc13_O2 ccp 600 8):int64 =
                    s2n_sg_curve_choice_gcc13_O2 (val ecnt)
                     (s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids
                       (S2N_KT_GROUPS (d 1)) (S2N_KT_SLOTS ccx))) /\
               (~(S2N_KT_PRES pt 1 /\
                  (?gs r. s2n_get_supported_groups_gcc13_O2 (d 1) =
                          SOME(gs,r)))
                ==> s2n_elp_bytes_gcc13_O2 ccp 600 8 =
                    s2n_elp_bytes_gcc13_O2 ccx 600 8)) /\
              (S2N_KT_PRES pt 2
               ==> ?ks vc. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[]) /\
                           LENGTH vc = LENGTH ks /\
                           word(s2n_elp_bytes_gcc13_O2 ccp 648 8):int64 =
                           s2n_key_share_curve_gcc13_O2 (val ecnt) ecv eids
                            csz (S2N_KT_SLOTS ccp) (word 0)
                            (s2n_key_share_zip_gcc13_O2 ks vc)) /\
              (~S2N_KT_PRES pt 2
               ==> word(s2n_elp_bytes_gcc13_O2 ccp 648 8):int64 = word 0) /\
              (!ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
                      ==> S2N_KT_KEYS (val ecnt) ecv eids cnid kv ptf ks ccp
                           m') /\
              (~(s2n_elp_bytes_gcc13_O2 ccp 2128 1 = 0)
               ==> ~(s2n_elp_bytes_gcc13_O2 ccx 2128 1 = 0) \/
                   (S2N_KT_PRES pt 4 /\ ~(d 4 = []))) /\
              (S2N_KT_PRES pt 2 /\
               bit 4 (word(s2n_elp_bytes_gcc13_O2 ccx 2028 4):int32)
               ==> !ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
                          ==> LENGTH ks = 1) /\
              (S2N_KT_PRES pt 3
               ==> !ss r. s2n_get_sig_scheme_list_gcc13_O2 (d 3) =
                          SOME(SOME ss,r)
                          ==> S2N_KT_SIGS ss ccp) /\
              (!h r. S2N_KT_PRES pt 4 /\
                     s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                     ~(h = []) /\ LENGTH h < 256
                     ==> word(s2n_elp_bytes_gcc13_O2 ccp 2128 1):byte =
                         HD h) /\
              (~(S2N_KT_PRES pt 4 /\
                 ?h r. s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                       ~(h = []) /\ LENGTH h < 256)
               ==> s2n_elp_bytes_gcc13_O2 ccp 2128 1 =
                   s2n_elp_bytes_gcc13_O2 ccx 2128 1) /\
              (!j. j < 20 /\ ~(j = 14)
                   ==> (ODD(s2n_elp_bytes_gcc13_O2 ccp 83 3 DIV
                            2 EXP s2n_extension_id_gcc13_O2 (iana j)) <=>
                        S2N_KT_PRES pt j)) /\
              s2n_elp_bytes_gcc13_O2 ccp 2383 1 = 0`;;

let S2N_KT_CLOSURE = assume_spec S2N_KT_CLOSURE_STMT;;
