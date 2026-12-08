(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PARTS OF THE STATE THAT THE HANDLER OF THE CLIENTHELLO KEEPS (package *)
(* D4 of the lift of s2n_establish_session, message type 1): the bytes of    *)
(* the connection outside the 2033 that the chain may write, and the         *)
(* classification of the bytes of the memory that the exit state has as the  *)
(* entry state, which the lemmas "the part of the invariant holds at the     *)
(* end" (s2n_hsl_ch_keptp_spec.ml) use.                                      *)
(*                                                                           *)
(* S2N_HCK_AGREE_NUM, S2N_HCK_AGREE. The bytes of the connection at the exit *)
(* of s2n_establish_session are described by the three statements of the    *)
(* chain as numbers: the contents c0e at the entry (4280 bytes), those c0    *)
(* after the parse of the hello (which keeps the pieces S2N_CHV2_PARSE_KEEP  *)
(* of the entry), cci and ccx after the two stores of the parse that the     *)
(* statement of s2n_process_client_hello allows (the protocol version of the *)
(* session id, the first word), ccp after the callbacks (which keep the      *)
(* ranges S2N_CHV2_KEEPS_LIST and the numbers of the missing handlers),      *)
(* and cn at the exit of s2n_establish_session, whose bytes outside the      *)
(* pieces of s2n_process_client_hello that the three calls write are those   *)
(* of ccp (S2N_CHV2_PIECES with the splices of c1 and c2). The lemma         *)
(* S2N_HCK_AGREE_NUM chains these facts and gives that cn and c0e have the   *)
(* same bytes on every piece of S2N_HCP_GAPS (the complement of              *)
(* S2N_CHV2_TOUCHED_LIST in the connection, s2n_hsl_ch_parts_spec.ml);      *)
(* S2N_HCK_AGREE turns that into S2N_HCP_AGREE conn s0 s1 for the states.    *)
(* The statements use their own copies S2N_HCK_ELP and S2N_HCK_SPLICE of the *)
(* functions s2n_elp_bytes_gcc13_O2 (s2n_extension_list_process_spec.ml) and *)
(* s2n_prch_splice_gcc13_O2 (s2n_process_client_hello_spec.ml), whose        *)
(* definitions they repeat, so that this file needs no spec of the chain;    *)
(* the file that applies them to the statements of the chain proves the two  *)
(* equations.                                                                *)
(*                                                                           *)
(* The classification (S2N_HCK_KEPT conn blocks sec WL r): the region r is   *)
(* kept if each of its bytes is (1) inside a piece of S2N_HCP_GAPS of the    *)
(* connection, or (2) inside a block of `blocks` (the live blocks of the     *)
(* entry but the connection, the configuration and the stored hello) and     *)
(* apart from the first 8 bytes of the crypto parameters sec (the chain      *)
(* writes the cipher suite there), or (3) apart from every region of WL,     *)
(* the list of the regions of the frame of the chain. S2N_HCK_FACTS bundles  *)
(* what the post of the chain says: S2N_HCP_AGREE, the contents of the       *)
(* blocks of `blocks` (S2N_HCK_BLOCKS_KEPT) and the bytes outside WL; the    *)
(* lemma S2N_HCK_FACTS_SAME says that a kept region has the same contents at *)
(* the exit as at the entry.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_spec.ml";;

let () = ignore(layout "s2n_connection_size");;

(* ------------------------------------------------------------------------- *)
(* The bytes of a number (little endian) and the number after writes: the    *)
(* l bytes of x from the byte k, and the n - k0 bytes of c from the byte k0  *)
(* after the writes (k,l,v) of the list (the l low bytes of v at the byte k, *)
(* in increasing order of k).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_ELP = new_definition
 `S2N_HCK_ELP (x:num) (k:num) (l:num) =
    (x DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`;;

let S2N_HCK_SPLICE = new_recursive_definition list_RECURSION
 `(!c k0 n. S2N_HCK_SPLICE (c:num) k0 n ([]:(num#num#num)list) =
     (c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (n - k0))) /\
  (!c k0 n w rest. S2N_HCK_SPLICE (c:num) k0 n (CONS (w:num#num#num) rest) =
     (c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (FST w - k0)) +
     2 EXP (8 * (FST w - k0)) *
     ((SND(SND w)) MOD 2 EXP (8 * FST(SND w)) +
      2 EXP (8 * FST(SND w)) *
      S2N_HCK_SPLICE c (FST w + FST(SND w)) n rest))`;;

(* x and y have the same bytes on each piece (k,l) of the list *)

let S2N_HCK_EQ = new_definition
 `S2N_HCK_EQ (x:num) (y:num) (R:(num#num)list) <=>
    ALL (\(k,l). S2N_HCK_ELP x k l = S2N_HCK_ELP y k l) R`;;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection at the exit that are those of the entry.      *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_AGREE_NUM_STMT =
 `!(c0e:num) (c0:num) (cci:num) (ccx:num) (ccp:num) (cn:num) (c1:num)
   (c2:num) (v:num) (u:num) (a1:num) (b1:num) (d1:num) (e1:num) (f1:num)
   (g1:num).
    S2N_HCK_EQ c0 c0e [(0,128); (162,1734); (1900,852); (3592,688)] /\
    (cci = c0 \/ cci = S2N_HCK_SPLICE c0 0 4280 [162,2,v]) /\
    ccx = S2N_HCK_SPLICE cci 0 4280 [600,8,u] /\
    S2N_HCK_EQ ccp ccx
      [(3,80); (89,72); (162,1); (164,436); (608,8); (680,72); (760,8);
      (904,104); (1020,136); (1413,173); (1588,12); (1604,253); (1858,170);
      (2032,28); (2066,22); (2089,39); (2644,28); (2676,160); (2837,31);
      (2869,31); (2901,31); (2933,31); (2965,31); (2997,31); (3029,31);
      (3061,31); (3093,31); (3125,31); (3157,31); (3189,31); (3221,31);
      (3253,31); (3285,31); (3317,31); (3349,31); (3381,31); (3413,31);
      (3445,31); (3477,643); (4124,156)] /\
    c1 = S2N_HCK_ELP ccp 4 900 /\
    c2 = S2N_HCK_ELP ccp 912 3368 /\
    S2N_HCK_ELP cn 4 900 =
    S2N_HCK_SPLICE c1 0 900
      [596,8,a1; 660,16,b1; 748,8,d1] /\
    S2N_HCK_ELP cn 912 504 =
    S2N_HCK_ELP
      (S2N_HCK_SPLICE c2 0 3368
        [1116,4,e1; 1148,4,f1; 3208,4,g1]) 0 504 /\
    S2N_HCK_ELP cn 1506 351 =
    S2N_HCK_ELP
      (S2N_HCK_SPLICE c2 0 3368
        [1116,4,e1; 1148,4,f1; 3208,4,g1]) 594 351 /\
    S2N_HCK_ELP cn 1858 2422 =
    S2N_HCK_ELP
      (S2N_HCK_SPLICE c2 0 3368
        [1116,4,e1; 1148,4,f1; 3208,4,g1]) 946 2422
    ==> S2N_HCK_EQ cn c0e S2N_HCP_GAPS`;;

let S2N_HCK_AGREE_STMT =
 `!(conn:int64) (s0:armstate) (s1:armstate) (c0e:num) (cn:num).
    read (memory :> bytes(conn,s2n_connection_size)) s0 = c0e /\
    ALL (\(k,l). read (memory :> bytes(word_add conn (word k),l)) s1 =
                 S2N_HCK_ELP cn k l)
        [(0,1920); (1929,99); (2032,16); (2057,3); (2064,2056);
         (4124,156)] /\
    S2N_HCK_EQ cn c0e S2N_HCP_GAPS
    ==> S2N_HCP_AGREE conn s0 s1`;;

(* ------------------------------------------------------------------------- *)
(* The classification of the bytes that the chain keeps.                     *)
(* ------------------------------------------------------------------------- *)

(* the blocks of the list have at the exit the contents of the entry, but    *)
(* the first 8 bytes of the block sec (if it is in the list)                 *)

let S2N_HCK_BLOCKS_KEPT = new_definition
 `S2N_HCK_BLOCKS_KEPT (blocks:(int64#num)list) (sec:int64)
    (s0:armstate) (s1:armstate) <=>
    ALL (\b. ~(FST b = sec)
             ==> read (memory :> bytes b) s1 = read (memory :> bytes b) s0)
        blocks /\
    (!k. MEM (sec,k) blocks
         ==> read (memory :> bytes(word_add sec (word 8),k - 8)) s1 =
             read (memory :> bytes(word_add sec (word 8),k - 8)) s0)`;;

(* the byte x is kept *)

let S2N_HCK_KB = new_definition
 `S2N_HCK_KB (conn:int64) (blocks:(int64#num)list) (sec:int64)
    (WL:(int64#num)list) (x:int64) <=>
    EX (\(a,b). contained (x,1) (word_add conn (word a),b)) S2N_HCP_GAPS \/
    (EX (contained (x,1)) blocks /\ nonoverlapping (x,1) (sec,8)) \/
    ALL (nonoverlapping (x,1)) WL`;;

(* every byte of the region r is kept *)

let S2N_HCK_KEPT = new_definition
 `S2N_HCK_KEPT (conn:int64) (blocks:(int64#num)list) (sec:int64)
    (WL:(int64#num)list) (r:int64#num) <=>
    !i. i < SND r
        ==> S2N_HCK_KB conn blocks sec WL (word_add (FST r) (word i))`;;

(* what the post of the chain gives about the bytes at the exit s1 *)

let S2N_HCK_FACTS = new_definition
 `S2N_HCK_FACTS (conn:int64) (blocks:(int64#num)list) (sec:int64)
    (WL:(int64#num)list) (s0:armstate) (s1:armstate) <=>
    S2N_HCP_AGREE conn s0 s1 /\
    S2N_HCK_BLOCKS_KEPT blocks sec s0 s1 /\
    (!a. ALL (nonoverlapping (a,1)) WL
         ==> read (memory :> bytes8 a) s1 = read (memory :> bytes8 a) s0)`;;

(* the bytes of a kept region are those of the entry *)

let S2N_HCK_FACTS_SAME_STMT =
 `!(conn:int64) (blocks:(int64#num)list) (sec:int64) (WL:(int64#num)list)
   (s0:armstate) (s1:armstate) (r:int64#num).
    S2N_HCK_FACTS conn blocks sec WL s0 s1 /\
    S2N_HCK_KEPT conn blocks sec WL r
    ==> read (memory :> bytes r) s1 = read (memory :> bytes r) s0`;;

(* the bytes outside the regions of a frame of the shape of the chain's      *)

let S2N_HCK_FRAME_FACT_STMT =
 `!(WL:(int64#num)list) (s0:armstate) (s1:armstate).
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) WL)) s0 s1
    ==> !a. ALL (nonoverlapping (a,1)) WL
            ==> read (memory :> bytes8 a) s1 = read (memory :> bytes8 a) s0`;;

(* ------------------------------------------------------------------------- *)
(* The statements as assumed theorems (until the proofs of                   *)
(* s2n_hsl_ch_kept_proof.ml are linked).                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_AGREE_NUM = assume_spec S2N_HCK_AGREE_NUM_STMT;;

let S2N_HCK_AGREE = assume_spec S2N_HCK_AGREE_STMT;;

let S2N_HCK_FACTS_SAME = assume_spec S2N_HCK_FACTS_SAME_STMT;;

let S2N_HCK_FRAME_FACT = assume_spec S2N_HCK_FRAME_FACT_STMT;;
