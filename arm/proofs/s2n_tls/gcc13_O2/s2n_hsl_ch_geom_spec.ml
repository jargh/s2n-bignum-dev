(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE GEOMETRY OF THE KEPT PARTS of the handler of the ClientHello (package *)
(* D4, s2n_hsl_ch_kept_spec.ml): the regions that the invariant reads        *)
(* through pointers of the connection are kept.                              *)
(*                                                                           *)
(* S2N_HCK_OWNED_KEPT: a region inside one of the ten middle blocks that the *)
(* connection owns (the elements of s2n_owned of toplevel_foot.ml but the    *)
(* connection itself and the stored hello) and apart from the first 8 bytes  *)
(* of the crypto parameters is kept (S2N_HCK_KEPT). S2N_HCK_FOREIGN_KEPT: so *)
(* is every region of s2n_fp_foreign (the configuration and what it points   *)
(* to, the policy, the suites, the curves, the tables). The facts are those  *)
(* of the entry state s0: the model of the allocator, s2n_int_heap (the      *)
(* owned blocks are live and apart; a foreign region lies in the image, its  *)
(* data or the first page, or in a live block apart from the owned blocks),  *)
(* that the secure crypto parameters exist and that the stored hello is NULL *)
(* or has a size, and that the configuration block and the static regions    *)
(* are apart from WL, the regions of the frame of the chain (the carved      *)
(* model has the configuration block apart from the regions of the           *)
(* allocator). The argument: a foreign region lies in a static region (apart *)
(* from WL), or in a live block b that is not the connection (the connection *)
(* block is an owned block and the region is apart from it) and not the      *)
(* stored hello (the same), so that b is the configuration block (apart from *)
(* WL) or a block of `blocks` (S2N_HCK_BLOCK_KEPT); an owned block other     *)
(* than these two is different from them because the owned blocks are        *)
(* pairwise apart.                                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kept_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_carve_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_foot.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_size"; "s2n_config_size"; "s2n_crypto_parameters_size";
   "s2n_connection__config"; "s2n_connection__secure";
   "s2n_connection__client_hello__raw_message__data";
   "s2n_connection__client_hello__raw_message__size"];;

let S2N_HCK_OWNED_KEPT_STMT =
 `!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (WL:(int64#num)list) (config:int64)
    (cdata:int64) (sec:int64) (p:int64) (m:num) (r:int64#num).
    allocator_model regions align heap_repr live alloc free /\
    ALL (nonoverlapping (word 0,1)) regions /\ heap_repr h s0 /\
    s2n_int_heap pc cfg conn live h ms s0 /\
    config = read (memory :> bytes64
               (word_add conn (word s2n_connection__config))) s0 /\
    cdata = read (memory :> bytes64
      (word_add conn (word s2n_connection__client_hello__raw_message__data)))
      s0 /\
    (cdata = word 0 \/
     ~(val(read (memory :> bytes32
        (word_add conn (word s2n_connection__client_hello__raw_message__size)))
        s0) = 0)) /\
    ALL (nonoverlapping (config,s2n_config_size)) WL /\
    MEM (p,m) (BUTLAST(TL(s2n_owned conn s0))) /\
    contained r (p,m) /\ nonoverlapping r (sec,8)
    ==> S2N_HCK_KEPT conn (S2N_HCH_BLOCKS_OF live conn config cdata h) sec
                     WL r`;;

let S2N_HCK_FOREIGN_KEPT_STMT =
 `!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (WL:(int64#num)list) (config:int64)
    (cdata:int64) (sec:int64) (r:int64#num).
    allocator_model regions align heap_repr live alloc free /\
    ALL (nonoverlapping (word 0,1)) regions /\ heap_repr h s0 /\
    s2n_int_heap pc cfg conn live h ms s0 /\
    config = read (memory :> bytes64
               (word_add conn (word s2n_connection__config))) s0 /\
    cdata = read (memory :> bytes64
      (word_add conn (word s2n_connection__client_hello__raw_message__data)))
      s0 /\
    sec = read (memory :> bytes64
               (word_add conn (word s2n_connection__secure))) s0 /\
    ~(sec = word 0) /\
    (cdata = word 0 \/
     ~(val(read (memory :> bytes32
        (word_add conn (word s2n_connection__client_hello__raw_message__size)))
        s0) = 0)) /\
    ALL (nonoverlapping (config,s2n_config_size)) WL /\
    ALL (\x. ALL (nonoverlapping x) WL)
        [word 0,4096; word pc,libs2n_size;
         word(pc + libs2n_data),libs2n_data_size] /\
    MEM r (s2n_fp_foreign cfg conn ms s0)
    ==> S2N_HCK_KEPT conn (S2N_HCH_BLOCKS_OF live conn config cdata h) sec
                     WL r`;;

(* ------------------------------------------------------------------------- *)
(* The statements as assumed theorems (until the proofs of                   *)
(* s2n_hsl_ch_geom_proof.ml are linked).                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_OWNED_KEPT = assume_spec S2N_HCK_OWNED_KEPT_STMT;;

let S2N_HCK_FOREIGN_KEPT = assume_spec S2N_HCK_FOREIGN_KEPT_STMT;;
