(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BLINDNESS OF THE K PART OF THE INVARIANT TO THE WRITES OF THE CALL    *)
(* OF s2n_read_full_record IN s2n_handshake_read_io (assumed lemmas).        *)
(*                                                                           *)
(* The read writes the stuffer area of the connection (header_in, buffer_in, *)
(* in), the fields in_status, wire_bytes_in, read_closed and the version     *)
(* bytes of the first record, the sequence number and the record MAC of the  *)
(* crypto parameters, the region of AWS-LC (ka,kl) (the record parser), the  *)
(* region of the callbacks (io,iol), the block of buffer_in (the new block   *)
(* in the first receive), the errno location, the stack window and the TLS   *)
(* block, and keeps the rest of the connection and the contents of the other *)
(* live blocks (the statements s2n_read_full_record_heap_spec.ml and         *)
(* s2n_read_full_record_prefix_spec.ml: the regions cr0 to cr9 and the       *)
(* pointers cp and spp). The pieces of the proof of the read driver          *)
(* (S2N_RIO_RD_TLS, S2N_RIO_RD_SPECIAL) need the head invariant (and the     *)
(* memory part of the invariant of the call) at the state after the read:    *)
(* the part of s2n_mp_K (s2n_mp_kblind_spec.ml) that no write of the read    *)
(* changes follows from these lemmas; the other conjuncts are re-proved by   *)
(* the pieces from the postconditions of the read.                           *)
(*                                                                           *)
(* s2n_mp_K = s2n_rio_Kn /\ s2n_rio_Ka /\ s2n_rio_Kr /\ s2n_rio_Kx           *)
(* (S2N_RIO_K_SPLIT):                                                        *)
(*  - s2n_rio_Kx: the conjuncts that the read changes or that the heap part  *)
(*    has to re-prove: the two ties of the region (io,iol) (the bytes        *)
(*    consumed), the counter wire_bytes_in (s2n_rio_misc_wb: the rest of     *)
(*    s2n_int_misc is in Kn: S2N_RIO_MISC_SPLIT), the stored ClientHello     *)
(*    (s2n_int_ch: its struct has the version bytes that the first record    *)
(*    sets) and the heap part (s2n_mp_heap_k: the owned blocks change with   *)
(*    the allocation of the block of buffer_in);                             *)
(*  - s2n_rio_Kr: s2n_rel_rec (the sequence numbers and the implicit IVs of  *)
(*    the record layer: the sequence number changes when a record has been   *)
(*    opened) and s2n_int_noprot (no protected record read before the        *)
(*    server's Finished: a predicate of the trace and the records read);     *)
(*  - s2n_rio_Ka: the conjuncts that read AWS-LC's region (ka,kl) through    *)
(*    the decoders (the configuration's keys, the hashes, the AEAD contexts, *)
(*    the key exchange objects);                                             *)
(*  - s2n_rio_Kn: the rest.                                                  *)
(*                                                                           *)
(* The lemmas are about the states that agree with s outside regions, except *)
(* on the free bytes of the allocator (s2n_rio_blind):                       *)
(*  - S2N_RIO_KBLIND_F, for the outcomes that fail or block (nothing was     *)
(*    opened: the sequence number, the MAC states and (ka,kl) are kept):     *)
(*    Kn, Ka and Kr are blind to s2n_rio_wrd (nine fields of the connection  *)
(*    and the block of buffer_in), the stack window of the statement, the    *)
(*    TLS block, the errno location and (io,iol); the ghost state may differ *)
(*    in the bytes read, the input left and the rest (R, rest, inp);         *)
(*  - S2N_RIO_KBLIND_N, for every outcome: Kn alone is blind to the same     *)
(*    regions and also to s2n_rio_wcp (the client's sequence number and MAC  *)
(*    states of the two crypto parameter blocks) and to (ka,kl); the ghost   *)
(*    state may also differ in the records read (ri).                        *)
(* In both the live blocks at the state after may be those before and the    *)
(* block that the first receive allocates.                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__header_in_data"; "s2n_connection__header_in_data_size";
   "s2n_connection__header_in__read_cursor"; "s2n_connection__buffer_in";
   "s2n_connection__buffer_in__read_cursor"; "s2n_connection__in";
   "s2n_connection__in_status"; "s2n_connection__wire_bytes_in";
   "s2n_connection__read_closed";
   "s2n_connection__client_hello__legacy_record_version";
   "s2n_connection__buffer_in__blob__data";
   "s2n_connection__buffer_in__blob__allocated";
   "s2n_connection__initial"; "s2n_connection__secure"];;

(* ------------------------------------------------------------------------- *)
(* The three parts of s2n_mp_K.                                              *)
(* ------------------------------------------------------------------------- *)

(* wire_bytes_in = LENGTH R, and the rest of s2n_int_misc *)

let s2n_rio_misc_wb = new_definition
 `s2n_rio_misc_wb (conn:int64) (g:tls_ghost) (s:armstate) <=>
    val(read (memory :> bytes64
          (word_add conn (word s2n_connection__wire_bytes_in))) s) =
    LENGTH (tls_g_R g) MOD 2 EXP 64`;;

let s2n_rio_misc_rest = new_definition
 `s2n_rio_misc_rest (conn:int64) (g:tls_ghost) (s:armstate) <=>
    let ms = tls_ev_msgs (tls_g_tr g)
    and mp = tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)) in
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s
    and ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
    val(read (memory :> bytes32
          (word_add conn (word s2n_connection__early_data_state))) s) =
    (if mp = [] then 0 else 2) /\
    val(read (memory :> bytes64
          (word_add conn (word s2n_connection__wire_bytes_out))) s) =
    LENGTH (tls_g_S g) MOD 2 EXP 64 /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__server))) s =
    (if tls_sent_sh ms then sec else ini) /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__client))) s =
    (if 1 <= tls_nfin ms then sec else ini) /\
    (~(read (memory :> bytes8
          (word_add conn
            (word s2n_connection__actual_protocol_version_established))) s =
       word 0)
     ==> tls_sent_sh mp)`;;

(* D1b-xv (a249): the last conjunct of s2n_int_misc, s2n_int_noprot g, is a  *)
(* pure predicate of the ghost state (the trace and the records read): it    *)
(* is the third part of the split, with the record relation (s2n_rio_Kr)     *)
(* and not in Kn, which the blindness lemma S2N_RIO_KBLIND_N claims for      *)
(* ghost states that differ in the records read                              *)
let S2N_RIO_MISC_SPLIT = prove
 (`!conn g s.
     s2n_int_misc conn g s <=>
     s2n_rio_misc_wb conn g s /\ s2n_rio_misc_rest conn g s /\
     s2n_int_noprot g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_misc; s2n_rio_misc_wb; s2n_rio_misc_rest; LET_DEF;
              LET_END_DEF] THEN
  CONV_TAC TAUT);;

let s2n_rio_Kn = new_definition
 `s2n_rio_Kn (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (P:tls_prims) (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64)
    (rctx:int64) (sctx:int64) (live:H->(int64#num)list) (h:H)
    (g:tls_ghost) (s:armstate) <=>
    s2n_srv_env pc imp hs12 sm12 s /\
    s2n_srv_fields_in conn (tls_g_tr g) s /\
    s2n_srv_cb conn recvf sendf rctx sctx s /\
    s2n_cfg_ok pc conn s /\
    s2n_srv_out conn (tls_g_out P g) s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_rio_misc_rest conn g s /\
    s2n_drv_secrets P conn (tls_g_ss g) (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_choice cfg conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_fresh conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_out pc conn live h g s /\
    s2n_int_map P conn s /\
    s2n_srv_heap conn live h s`;;

let s2n_rio_Kr = new_definition
 `s2n_rio_Kr (P:tls_prims) (conn:int64) (g:tls_ghost) (s:armstate) <=>
    s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g) (tls_g_ss g)
      s /\
    s2n_int_noprot g`;;

let s2n_rio_Ka = new_definition
 `s2n_rio_Ka (pc:num) (pkv:num->int64->num option) (ka:int64) (kl:num)
    (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (g:tls_ghost) (s:armstate) <=>
    s2n_cfg_rel pkv ka kl conn cfg s /\
    s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_fl g) s /\
    s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_ss g) s /\
    s2n_int_kex P ka kl kv conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (tls_g_fl g)
      (tls_g_ss g) s`;;

let s2n_rio_Kx = new_definition
 `s2n_rio_Kx (pc:num) (cfg:tls_cfg) (conn:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) <=>
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_int_ch conn live h (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_rio_misc_wb conn g s /\
    s2n_mp_heap_k pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s`;;

let S2N_RIO_K_SPLIT = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_mp_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s <=>
     s2n_rio_Kn pc imp hs12 sm12 P cfg conn recvf sendf rctx sctx live h g
       s /\
     s2n_rio_Ka pc pkv ka kl mds mdr blkv aeadv cipv kv P cfg conn g s /\
     s2n_rio_Kr P conn g s /\
     s2n_rio_Kx pc cfg conn io iol inpf outpf live h g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_mp_K; s2n_rio_Kn; s2n_rio_Ka; s2n_rio_Kr; s2n_rio_Kx;
              S2N_RIO_MISC_SPLIT] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The regions that the read writes in the connection and the block of       *)
(* buffer_in (s2n_rio_wrd), and in the crypto parameters when a record is    *)
(* opened (s2n_rio_wcp: the MAC state and the sequence number of the client  *)
(* in the initial and in the secure block: a server reads the client's       *)
(* records; a block that is NULL has regions of size 0, s2n_fp_blko), as at *)
(* the state s. The last three regions are written by the blinding outcomes  *)
(* of the read (the write timer, the delay and write_closed): they were not  *)
(* in the first list of nine fields and the block of buffer_in.              *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_wrd = new_definition
 `s2n_rio_wrd (conn:int64) (s:armstate) : (int64#num)list =
    [word_add conn (word s2n_connection__header_in_data),
       s2n_connection__header_in_data_size;
     word_add conn (word s2n_connection__header_in__read_cursor),12;
     word_add conn (word s2n_connection__buffer_in),24;
     word_add conn (word s2n_connection__buffer_in__read_cursor),16;
     word_add conn (word s2n_connection__in),40;
     word_add conn (word s2n_connection__in_status),4;
     word_add conn (word s2n_connection__wire_bytes_in),8;
     word_add conn (word s2n_connection__read_closed),4;
     word_add conn
       (word s2n_connection__client_hello__legacy_record_version),2;
     read (memory :> bytes64
       (word_add conn (word s2n_connection__buffer_in__blob__data))) s,
       val(read (memory :> bytes32
         (word_add conn
           (word s2n_connection__buffer_in__blob__allocated))) s);
     word_add conn (word s2n_connection__write_timer),8;
     word_add conn (word s2n_connection__delay),8;
     word_add conn (word s2n_connection__write_closed),4]`;;

let s2n_rio_wcp = new_definition
 `s2n_rio_wcp (conn:int64) (s:armstate) : (int64#num)list =
    [s2n_fp_blko (read (memory :> bytes64
       (word_add conn (word s2n_connection__initial))) s)
       s2n_crypto_parameters__client_record_mac
       s2n_crypto_parameters__client_record_mac_size;
     s2n_fp_blko (read (memory :> bytes64
       (word_add conn (word s2n_connection__initial))) s)
       s2n_crypto_parameters__client_sequence_number 8;
     s2n_fp_blko (read (memory :> bytes64
       (word_add conn (word s2n_connection__secure))) s)
       s2n_crypto_parameters__client_record_mac
       s2n_crypto_parameters__client_record_mac_size;
     s2n_fp_blko (read (memory :> bytes64
       (word_add conn (word s2n_connection__secure))) s)
       s2n_crypto_parameters__client_sequence_number 8]`;;

(* ------------------------------------------------------------------------- *)
(* The bits that the read keeps of the byte after the first byte of the      *)
(* version of the record in the stored ClientHello (conn + 3586): the read   *)
(* sets its bit 0 (the version has been recorded) and keeps the others,      *)
(* which s2n_int_fresh reads (bits 1, 2, 4, 5).                              *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_bits = new_definition
 `s2n_rio_bits (conn:int64) (s:armstate) (s':armstate) <=>
    !i. 1 <= i /\ i < 8
        ==> (bit i (read (memory :> bytes8 (word_add conn
               (word (s2n_connection__client_hello__legacy_record_version +
                      1)))) s') <=>
             bit i (read (memory :> bytes8 (word_add conn
               (word (s2n_connection__client_hello__legacy_record_version +
                      1)))) s))`;;

(* ------------------------------------------------------------------------- *)
(* The blindness of J to the regions W: J holds at every state s' whose      *)
(* memory agrees with that of s on every byte outside W except the bytes     *)
(* that are in the regions of the allocator and in no live block of h (the   *)
(* callees of the read have MAYCHANGE (MAP .. regions) in their frames: the  *)
(* free bytes of the heap, and the block that the first receive allocates,   *)
(* are not constrained by their postconditions, which keep the contents of   *)
(* the live blocks). s2n_hsl_blind with W only is the case without regions.  *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_blind = new_definition
 `s2n_rio_blind (J:armstate->bool) (W:(int64#num)list)
    (regions:(int64#num)list) (live:H->(int64#num)list) (h:H)
    (s:armstate) <=>
    !s'. (!a:int64. ALL (nonoverlapping (a,1)) W /\
                    (ALL (nonoverlapping (a,1)) regions \/
                     EX (contained (a,1)) (live h))
                    ==> read (memory :> bytes8 a) s' =
                        read (memory :> bytes8 a) s)
         ==> J s'`;;

(* ------------------------------------------------------------------------- *)
(* The statements (assumed). The antecedent: the hypotheses of the           *)
(* statement of the driver, the heap model h at s and h' at s' (the live     *)
(* blocks of h are live in h'), the ghost states g and g' that differ only   *)
(* in what the lemma allows, and the part s2n_mp_K of the head invariant at  *)
(* s with the heap and the buffers (s2n_int_heap, s2n_int_bufs: the head     *)
(* invariant has them, and so has s2n_rio_recm), which give the apartness   *)
(* of the blocks that the proof needs. The conclusion is conditional on the  *)
(* bits that the read keeps (s2n_rio_bits).                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_kb_stmt (ghost:string) (conclusion:string) : term =
  list_mk_forall(s2n_rio_vars @ [`g':tls_ghost`; `h':H`; `s:armstate`],
    mk_imp(s2n_rio_hyps,
      parse_term
       ("(heap_repr:H->armstate->bool) (h:H) s /\\ \
         (!b. MEM b ((live:H->(int64#num)list) h) ==> \
              MEM b (live (h':H))) /\\ \
         tls_g_ss g' = tls_g_ss g /\\ tls_g_tr g' = tls_g_tr g /\\ \
         tls_g_fl g' = tls_g_fl g /\\ tls_g_ro g' = tls_g_ro g /\\ \
         tls_g_S g' = tls_g_S g /\\ " ^ ghost ^ " \
         s2n_mp_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv \
           (cipv:num->int64->C option) kv P cfg conn recvf sendf rctx sctx \
           io iol inpf outpf live h g s /\\ \
         s2n_int_heap pc cfg conn live h \
           (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\\ \
         s2n_int_bufs conn live h s \
         ==> " ^ conclusion)));;

let s2n_rio_kb_win =
  "word_sub stackpointer (word (sk + 130832)),sk + 130832; \
   tlsb,libs2n_tls_size; eloc,4; io,iol";;

(* the outcomes that fail or block: seqp, the MAC states and (ka,kl) kept    *)

let S2N_RIO_KBLIND_F_STMT =
  s2n_rio_kb_stmt "tls_g_ri g' = tls_g_ri g /\\"
   ("s2n_rio_blind \
       (\\s'. s2n_rio_bits conn s s' ==> \
              (s2n_rio_Kn pc imp hs12 sm12 P cfg conn recvf sendf rctx sctx \
                live (h':H) g' s' /\\ \
               s2n_rio_Ka pc pkv ka kl mds mdr blkv aeadv cipv kv P cfg \
                conn g' s' /\\ \
               s2n_rio_Kr P conn g' s')) \
       (APPEND (s2n_rio_wrd conn s) [" ^ s2n_rio_kb_win ^ "]) \
       regions live h s");;

(* every outcome: only the part Kn, blind also to the crypto parameters      *)
(* and AWS-LC's region                                                       *)

let S2N_RIO_KBLIND_N_STMT =
  s2n_rio_kb_stmt ""
   ("s2n_rio_blind \
       (\\s'. s2n_rio_bits conn s s' ==> \
              s2n_rio_Kn pc imp hs12 sm12 P cfg conn recvf sendf rctx sctx \
                live (h':H) g' s') \
       (APPEND (s2n_rio_wrd conn s) \
          (APPEND (s2n_rio_wcp conn s) [" ^ s2n_rio_kb_win ^ "; ka,kl])) \
       regions live h s");;

let () = List.iter (fun (n,t) ->
  if frees t <> [] then
    failwith (n ^ " has frees: " ^
              String.concat " " (map (fun v -> fst(dest_var v)) (frees t)));
  let tvs = map dest_vartype (type_vars_in_term t) in
  if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"] <> []
  then failwith (n ^ " has invented type variables"))
 ["KBLIND_F",S2N_RIO_KBLIND_F_STMT; "KBLIND_N",S2N_RIO_KBLIND_N_STMT];;

let S2N_RIO_KBLIND_F = assume_spec S2N_RIO_KBLIND_F_STMT;;
let S2N_RIO_KBLIND_N = assume_spec S2N_RIO_KBLIND_N_STMT;;
