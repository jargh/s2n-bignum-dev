(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TRANSPORT OF FACTS ABOUT THE CONFIGURATION AND THE POLICY from the    *)
(* entry state s0 of the handler of the ClientHello to the exit state s1 of  *)
(* the chain of s2n_establish_session (package D5-T of the lift).            *)
(*                                                                           *)
(* The lemmas about the choices of the handler (s2n_hsl_ch_choices_spec.ml)  *)
(* and the parts of the invariant that depend on the policy take facts about *)
(* the configuration, the security policy, the arrays of suites, schemes and *)
(* curves and the default certificates at one state s, the exit state of the *)
(* chain; the ghost values that the lift has are equations at the entry      *)
(* state: reads of a pointer or of a field of a structure. The chain writes  *)
(* none of the regions that these reads touch: they are in the connection    *)
(* outside the 2033 bytes that the chain may write (S2N_HCP_AGREE), or in    *)
(* the foreign regions of the connection (s2n_fp_foreign: the configuration, *)
(* what it points to, the policy and its tables), which the post of the      *)
(* chain keeps (S2N_HCK_FOREIGN_KEPT with S2N_HCK_FACTS_SAME, of             *)
(* s2n_hsl_ch_geom_spec.ml and s2n_hsl_ch_kept_spec.ml). What these lemmas   *)
(* add is the proof, fact by fact, that the region of each read is inside a  *)
(* region of the foreign list (or of the first page, for the fields behind a *)
(* NULL pointer), and that the NULL pointers that would make a read depend   *)
(* on the contents of the first page do not occur.                           *)
(*                                                                           *)
(* The generic lemmas:                                                       *)
(*                                                                           *)
(* - S2N_HCT_READ_KEPT: a region contained in a foreign region has the same  *)
(*   bytes at the exit as at the entry; S2N_HCT_STATIC_KEPT: so has a region *)
(*   in the first page, the image or its data; S2N_HCT_CONN_KEPT: so has a   *)
(*   field of the connection inside a piece of S2N_HCP_GAPS.                 *)
(*                                                                           *)
(* - The footprint of the policy chain and of the default certificates:      *)
(*   S2N_HCT_SUITE_FOREIGN (the policy, the cipher preferences, the array of *)
(*   suites and each suite), S2N_HCT_GROUP_FOREIGN (the ECC preferences,     *)
(*   the array of curves and each curve), S2N_HCT_SCHEME_FOREIGN (the        *)
(*   signature preferences, the array of schemes, each scheme and the        *)
(*   number of its curve), S2N_HCT_DC_FOREIGN (the structs, chains and       *)
(*   leaves of the default certificates), as memberships in the list         *)
(*   s2n_fp_foreign cfg conn ms s of the entry state.                        *)
(*                                                                           *)
(* The transport lemmas, one for each block of hypotheses of the lemmas of   *)
(* the choices: the ghost equations at s0 give the same equations at s1.     *)
(* S2N_HCT_SUITE: the configuration pointers, the policy, the cipher         *)
(* preferences, the array of suites and the 104 bytes of each suite          *)
(* (S2N_HCC_SUITE, conjuncts 7 to 14). S2N_HCT_GROUP: the ECC preferences,   *)
(* the array of curves and the code of each curve (S2N_HCC_GROUP, conjuncts  *)
(* 5 to 12); it needs s2n_cfg_rel (the pointer of the ECC preferences is not *)
(* NULL). S2N_HCT_CERT: the signature preferences, the schemes with their    *)
(* fields, and the default certificates with their chains and keys           *)
(* (S2N_HCC_CERT, conjuncts 13 to 26); it needs s2n_cfg_rel (the signature   *)
(* preferences are not NULL, the default certificates are those of the       *)
(* model of the configuration), s2n_pol_closed and the bound on the image    *)
(* (the schemes of the policy are not NULL: a NULL scheme would make the     *)
(* read of its curve follow a pointer read from the first page).             *)
(* S2N_HCT_DCSLOTS: the four slots of the default certificates in the        *)
(* configuration, as the lemma of the server name (S2N_HCPA_SNI) states      *)
(* them, at s0 and at s1.                                                    *)
(*                                                                           *)
(* The four blocks have a second form (S2N_HCT_SUITE_G, S2N_HCT_GROUP_G,     *)
(* S2N_HCT_CERT_G, S2N_HCT_DCSLOTS_G) whose hypotheses are the ghosts of the *)
(* lift as they are: the arrays and the fields are functions of the state at *)
(* s0, (\i. read (..) s0) = f, defined for every argument, and the count of  *)
(* the signature preferences is val(read (memory :> bytes8 a_prefs) s0) =    *)
(* a_count; the conclusions are those of the first form (the guarded facts   *)
(* of the lemmas of the choices at s1), and for the certificates also        *)
(* a_count < 256. They follow from the first form: the guards only restrict  *)
(* the arguments. S2N_HCT_CERT_G has s2n_cfg_ok pc conn s0, of which         *)
(* s2n_pol_closed is a conjunct, for s2n_pol_closed pc conn s0.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_keptp_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["libs2n_size"; "libs2n_data"; "libs2n_data_size"];;

(* ------------------------------------------------------------------------- *)
(* The generic lemmas.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_READ_KEPT_STMT =
 `!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate)
    (WL:(int64#num)list) (r:int64#num) (a:int64) (k:num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms
      s0 WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    MEM r (s2n_fp_foreign cfg conn ms s0) /\ contained (a,k) r
    ==> read (memory :> bytes(a,k)) s1 = read (memory :> bytes(a,k)) s0`;;

let S2N_HCT_STATIC_KEPT_STMT =
 `!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate)
    (WL:(int64#num)list) (a:int64) (k:num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms
      s0 WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    EX (contained (a,k)) [word 0,4096; word pc,libs2n_size;
                          word(pc + libs2n_data),libs2n_data_size]
    ==> read (memory :> bytes(a,k)) s1 = read (memory :> bytes(a,k)) s0`;;

let S2N_HCT_CONN_KEPT_STMT =
 `!(conn:int64) (s0:armstate) (s1:armstate) (k:num) (l:num).
    S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k l
    ==> read (memory :> bytes(word_add conn (word k),l)) s1 =
        read (memory :> bytes(word_add conn (word k),l)) s0`;;

(* ------------------------------------------------------------------------- *)
(* The footprint of the policy chain and of the default certificates.        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_SUITE_FOREIGN_STMT =
 `!cfg (conn:int64) ms (s:armstate) (config:int64) (override:int64)
   (cpolicy:int64) (pol:int64) (cp:int64) (ncs:int16) (suites:int64).
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 8))) s = cp /\
    read (memory :> bytes16 cp) s = ncs /\
    read (memory :> bytes64 (word_add cp (word 8))) s = suites
    ==> MEM (config,552) (s2n_fp_foreign cfg conn ms s) /\
        MEM (pol,72) (s2n_fp_foreign cfg conn ms s) /\
        MEM (cp,24) (s2n_fp_foreign cfg conn ms s) /\
        MEM (suites,8 * val ncs) (s2n_fp_foreign cfg conn ms s) /\
        (!i. i < val ncs
             ==> MEM (read (memory :> bytes64
                       (word_add suites (word (8 * i)))) s,104)
                     (s2n_fp_foreign cfg conn ms s))`;;

let S2N_HCT_GROUP_FOREIGN_STMT =
 `!cfg (conn:int64) ms (s:armstate) (config:int64) (override:int64)
   (cpolicy:int64) (pol:int64) (eccp:int64) (ecnt:byte) (ecurves:int64).
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 40))) s = eccp /\
    read (memory :> bytes8 eccp) s = ecnt /\
    read (memory :> bytes64 (word_add eccp (word 8))) s = ecurves /\
    ~(eccp = word 0)
    ==> MEM (config,552) (s2n_fp_foreign cfg conn ms s) /\
        MEM (pol,72) (s2n_fp_foreign cfg conn ms s) /\
        MEM (eccp,16) (s2n_fp_foreign cfg conn ms s) /\
        MEM (ecurves,8 * val ecnt) (s2n_fp_foreign cfg conn ms s) /\
        (!i. i < val ecnt /\
             ~(read (memory :> bytes64 (word_add ecurves (word (8 * i)))) s =
               word 0)
             ==> MEM (read (memory :> bytes64
                       (word_add ecurves (word (8 * i)))) s,8)
                     (s2n_fp_foreign cfg conn ms s))`;;

let S2N_HCT_SCHEME_FOREIGN_STMT =
 `!cfg (conn:int64) ms (s:armstate) (config:int64) (override:int64)
   (cpolicy:int64) (pol:int64) (a_prefs:int64) (a_count:num)
   (a_sarr:int64).
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 24))) s = a_prefs /\
    read (memory :> bytes8 a_prefs) s = word a_count /\
    a_count < 256 /\
    read (memory :> bytes64 (word_add a_prefs (word 8))) s = a_sarr /\
    ~(a_prefs = word 0) /\
    ALL (\sc. ~(sc = word 0)) (s2n_pol_scheme_list conn s)
    ==> MEM (config,552) (s2n_fp_foreign cfg conn ms s) /\
        MEM (pol,72) (s2n_fp_foreign cfg conn ms s) /\
        MEM (a_prefs,16) (s2n_fp_foreign cfg conn ms s) /\
        MEM (a_sarr,8 * a_count) (s2n_fp_foreign cfg conn ms s) /\
        (!i. i < a_count
             ==> ~(read (memory :> bytes64
                    (word_add a_sarr (word (8 * i)))) s = word 0) /\
                 MEM (read (memory :> bytes64
                       (word_add a_sarr (word (8 * i)))) s,56)
                     (s2n_fp_foreign cfg conn ms s) /\
                 (~(read (memory :> bytes64
                      (word_add (read (memory :> bytes64
                        (word_add a_sarr (word (8 * i)))) s) (word 32))) s =
                    word 0)
                  ==> MEM (word_add (read (memory :> bytes64
                            (word_add (read (memory :> bytes64
                              (word_add a_sarr (word (8 * i)))) s)
                              (word 32))) s) (word 4),4)
                          (s2n_fp_foreign cfg conn ms s)))`;;

let S2N_HCT_DC_FOREIGN_STMT =
 `!cfg (conn:int64) ms (s:armstate) (config:int64) (dc:num->int64).
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    LENGTH (s2n_default_certs config s) = LENGTH (tls_cfg_certs cfg) /\
    (!t. t < 4
         ==> read (memory :> bytes64 (word_add config (word (24 + 8 * t)))) s =
             dc t)
    ==> !t. t < 4 /\ ~(dc t = word 0)
            ==> MEM (dc t,88) (s2n_fp_foreign cfg conn ms s) /\
                MEM (word_add (read (memory :> bytes64 (dc t)) s) (word 8),8)
                    (s2n_fp_foreign cfg conn ms s) /\
                MEM (read (memory :> bytes64
                      (word_add (read (memory :> bytes64 (dc t)) s)
                                (word 8))) s,4)
                    (s2n_fp_foreign cfg conn ms s) /\
                MEM (word_add (read (memory :> bytes64
                      (word_add (read (memory :> bytes64 (dc t)) s)
                                (word 8))) s) (word 64),4)
                    (s2n_fp_foreign cfg conn ms s)`;;

(* ------------------------------------------------------------------------- *)
(* The transport lemmas: S2N_HCT_SUITE for the hypotheses 7 to 14 of         *)
(* S2N_HCC_SUITE (the pure conjunct 10, pol = ..., is a hypothesis only).    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_SUITE_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (config:int64) (override:int64) (cpolicy:int64) (pol:int64) (cp:int64)
   (ncs:int16) (suites:int64) (cs:num->int64) (csv:num->num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms
      s0 WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    S2N_HCP_AGREE conn s0 s1 /\
    read (memory :> bytes64 (word_add conn (word 8))) s0 = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s0 = override /\
    read (memory :> bytes64 (word_add config (word 96))) s0 = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 8))) s0 = cp /\
    read (memory :> bytes16 cp) s0 = ncs /\
    read (memory :> bytes64 (word_add cp (word 8))) s0 = suites /\
    (!i. i < val ncs
         ==> read (memory :> bytes64 (word_add suites (word (8 * i)))) s0 =
             cs i /\
             read (memory :> bytes (cs i,104)) s0 = csv i)
    ==> read (memory :> bytes64 (word_add conn (word 8))) s1 = config /\
        read (memory :> bytes64 (word_add conn (word 16))) s1 = override /\
        read (memory :> bytes64 (word_add config (word 96))) s1 = cpolicy /\
        read (memory :> bytes64 (word_add pol (word 8))) s1 = cp /\
        read (memory :> bytes16 cp) s1 = ncs /\
        read (memory :> bytes64 (word_add cp (word 8))) s1 = suites /\
        (!i. i < val ncs
             ==> read (memory :> bytes64 (word_add suites (word (8 * i)))) s1 =
                 cs i /\
                 read (memory :> bytes (cs i,104)) s1 = csv i)`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCT_GROUP for the hypotheses 5 to 12 of S2N_HCC_GROUP.                *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_GROUP_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (pkv:num->int64->num option) (ka:int64) (kl:num)
   (config:int64) (override:int64) (cpolicy:int64) (pol:int64)
   (eccp:int64) (ecnt:byte) (ecurves:int64) (ecv:num->int64)
   (eids:num->int16).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms
      s0 WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    S2N_HCP_AGREE conn s0 s1 /\
    s2n_cfg_rel pkv ka kl conn cfg s0 /\
    read (memory :> bytes64 (word_add conn (word 8))) s0 = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s0 = override /\
    read (memory :> bytes64 (word_add config (word 96))) s0 = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 40))) s0 = eccp /\
    read (memory :> bytes8 eccp) s0 = ecnt /\
    read (memory :> bytes64 (word_add eccp (word 8))) s0 = ecurves /\
    (!i. i < val ecnt
         ==> read (memory :> bytes64 (word_add ecurves (word (8 * i)))) s0 =
             ecv i /\
             read (memory :> bytes16 (ecv i)) s0 = eids i)
    ==> read (memory :> bytes64 (word_add conn (word 8))) s1 = config /\
        read (memory :> bytes64 (word_add conn (word 16))) s1 = override /\
        read (memory :> bytes64 (word_add config (word 96))) s1 = cpolicy /\
        read (memory :> bytes64 (word_add pol (word 40))) s1 = eccp /\
        read (memory :> bytes8 eccp) s1 = ecnt /\
        read (memory :> bytes64 (word_add eccp (word 8))) s1 = ecurves /\
        (!i. i < val ecnt
             ==> read (memory :> bytes64
                   (word_add ecurves (word (8 * i)))) s1 = ecv i /\
                 read (memory :> bytes16 (ecv i)) s1 = eids i)`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCT_CERT for the hypotheses 13 to 26 of S2N_HCC_CERT.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_CERT_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (pkv:num->int64->num option) (ka:int64) (kl:num)
   (config:int64) (override:int64) (cpolicy:int64) (pol:int64)
   (a_prefs:int64) (a_count:num) (a_sarr:int64) (a_sch:num->int64)
   (a_iana:num->int16) (a_hash:num->int32) (a_alg:num->int32)
   (a_minv:num->byte) (a_maxv:num->byte) (a_lnid:num->int16)
   (a_curve:num->int64) (a_cnid:num->int32) (a_pk:num->int64)
   (a_ch:num->int64) (a_hd:num->int64) (a_hpt:num->int32)
   (a_hnid:num->int32) (dc:num->int64).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms
      s0 WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    S2N_HCP_AGREE conn s0 s1 /\
    s2n_cfg_rel pkv ka kl conn cfg s0 /\
    s2n_pol_closed pc conn s0 /\
    pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
    read (memory :> bytes64 (word_add conn (word 8))) s0 = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s0 = override /\
    read (memory :> bytes64 (word_add config (word 96))) s0 = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 24))) s0 = a_prefs /\
    read (memory :> bytes8 a_prefs) s0 = word a_count /\
    a_count < 256 /\
    read (memory :> bytes64 (word_add a_prefs (word 8))) s0 = a_sarr /\
    (!i. i < a_count
         ==> read (memory :> bytes64 (word_add a_sarr (word (8 * i)))) s0 =
             a_sch i) /\
    (!i. i < a_count
         ==> read (memory :> bytes16 (a_sch i)) s0 = a_iana i /\
             read (memory :> bytes32 (word_add (a_sch i) (word 16))) s0 =
             a_hash i /\
             read (memory :> bytes32 (word_add (a_sch i) (word 20))) s0 =
             a_alg i /\
             read (memory :> bytes8 (word_add (a_sch i) (word 24))) s0 =
             a_minv i /\
             read (memory :> bytes8 (word_add (a_sch i) (word 25))) s0 =
             a_maxv i /\
             read (memory :> bytes16 (word_add (a_sch i) (word 26))) s0 =
             a_lnid i /\
             read (memory :> bytes64 (word_add (a_sch i) (word 32))) s0 =
             a_curve i /\
             read (memory :> bytes32 (word_add (a_curve i) (word 4))) s0 =
             a_cnid i) /\
    (!t. t < 4
         ==> read (memory :> bytes64 (word_add config (word (24 + 8 * t))))
               s0 = dc t) /\
    (!t. t < 4 /\ ~(dc t = word 0)
         ==> read (memory :> bytes64 (dc t)) s0 = a_ch t /\
             read (memory :> bytes64 (word_add (dc t) (word 8))) s0 =
             a_pk t) /\
    (!t. t < 4 /\ ~(dc t = word 0) /\ ~(a_ch t = word 0)
         ==> read (memory :> bytes64 (word_add (a_ch t) (word 8))) s0 =
             a_hd t) /\
    (!t. t < 4 /\ ~(dc t = word 0) /\ ~(a_ch t = word 0) /\
         ~(a_hd t = word 0)
         ==> read (memory :> bytes32 (a_hd t)) s0 = a_hpt t /\
             read (memory :> bytes32 (word_add (a_hd t) (word 64))) s0 =
             a_hnid t)
    ==> read (memory :> bytes64 (word_add conn (word 8))) s1 = config /\
        read (memory :> bytes64 (word_add conn (word 16))) s1 = override /\
        read (memory :> bytes64 (word_add config (word 96))) s1 = cpolicy /\
        read (memory :> bytes64 (word_add pol (word 24))) s1 = a_prefs /\
        read (memory :> bytes8 a_prefs) s1 = word a_count /\
        read (memory :> bytes64 (word_add a_prefs (word 8))) s1 = a_sarr /\
        (!i. i < a_count
             ==> read (memory :> bytes64 (word_add a_sarr (word (8 * i)))) s1 =
                 a_sch i) /\
        (!i. i < a_count
             ==> read (memory :> bytes16 (a_sch i)) s1 = a_iana i /\
                 read (memory :> bytes32 (word_add (a_sch i) (word 16))) s1 =
                 a_hash i /\
                 read (memory :> bytes32 (word_add (a_sch i) (word 20))) s1 =
                 a_alg i /\
                 read (memory :> bytes8 (word_add (a_sch i) (word 24))) s1 =
                 a_minv i /\
                 read (memory :> bytes8 (word_add (a_sch i) (word 25))) s1 =
                 a_maxv i /\
                 read (memory :> bytes16 (word_add (a_sch i) (word 26))) s1 =
                 a_lnid i /\
                 read (memory :> bytes64 (word_add (a_sch i) (word 32))) s1 =
                 a_curve i /\
                 read (memory :> bytes32 (word_add (a_curve i) (word 4))) s1 =
                 a_cnid i) /\
        (!t. t < 4
             ==> read (memory :> bytes64 (word_add config (word (24 + 8 * t))))
                   s1 = dc t) /\
        (!t. t < 4 /\ ~(dc t = word 0)
             ==> read (memory :> bytes64 (dc t)) s1 = a_ch t /\
                 read (memory :> bytes64 (word_add (dc t) (word 8))) s1 =
                 a_pk t) /\
        (!t. t < 4 /\ ~(dc t = word 0) /\ ~(a_ch t = word 0)
             ==> read (memory :> bytes64 (word_add (a_ch t) (word 8))) s1 =
                 a_hd t) /\
        (!t. t < 4 /\ ~(dc t = word 0) /\ ~(a_ch t = word 0) /\
             ~(a_hd t = word 0)
             ==> read (memory :> bytes32 (a_hd t)) s1 = a_hpt t /\
                 read (memory :> bytes32 (word_add (a_hd t) (word 64))) s1 =
                 a_hnid t)`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCT_DCSLOTS: the slots of the default certificates in the             *)
(* configuration at s0 and at s1, as the hypotheses of S2N_HCPA_SNI state    *)
(* them (the configuration pointer is read at s0 in the first, at s1 in the  *)
(* second: the pointer of the connection is a piece of S2N_HCP_GAPS).        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_DCSLOTS_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list) (dc:num->int64).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms
      s0 WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    S2N_HCP_AGREE conn s0 s1 /\
    (!t. t < 4
         ==> read (memory :> bytes64
               (word_add (read (memory :> bytes64
                           (word_add conn (word 8))) s0)
                 (word (24 + 8 * t)))) s0 = dc t)
    ==> (!t. t < 4
             ==> read (memory :> bytes64
                   (word_add (read (memory :> bytes64
                               (word_add conn (word 8))) s0)
                     (word (24 + 8 * t)))) s1 = dc t) /\
        (!t. t < 4
             ==> read (memory :> bytes64
                   (word_add (read (memory :> bytes64
                               (word_add conn (word 8))) s1)
                     (word (24 + 8 * t)))) s1 = dc t)`;;

(* ------------------------------------------------------------------------- *)
(* The blocks with the ghosts as functions of the state (the equations of    *)
(* the goal of the lift): the same conclusions.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_SUITE_G_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (config:int64) (override:int64) (cpolicy:int64) (pol:int64) (cp:int64)
   (ncs:int16) (suites:int64) (cs:num->int64) (csv:num->num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms
      s0 WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    S2N_HCP_AGREE conn s0 s1 /\
    read (memory :> bytes64 (word_add conn (word 8))) s0 = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s0 = override /\
    read (memory :> bytes64 (word_add config (word 96))) s0 = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 8))) s0 = cp /\
    read (memory :> bytes16 cp) s0 = ncs /\
    read (memory :> bytes64 (word_add cp (word 8))) s0 = suites /\
    (\j. read (memory :> bytes64 (word_add suites (word (8 * j)))) s0) = cs /\
    (\i. read (memory :> bytes (cs i,104)) s0) = csv
    ==> read (memory :> bytes64 (word_add conn (word 8))) s1 = config /\
        read (memory :> bytes64 (word_add conn (word 16))) s1 = override /\
        read (memory :> bytes64 (word_add config (word 96))) s1 = cpolicy /\
        read (memory :> bytes64 (word_add pol (word 8))) s1 = cp /\
        read (memory :> bytes16 cp) s1 = ncs /\
        read (memory :> bytes64 (word_add cp (word 8))) s1 = suites /\
        (!i. i < val ncs
             ==> read (memory :> bytes64 (word_add suites (word (8 * i)))) s1 =
                 cs i /\
                 read (memory :> bytes (cs i,104)) s1 = csv i)`;;

let S2N_HCT_GROUP_G_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (pkv:num->int64->num option) (ka:int64) (kl:num)
   (config:int64) (override:int64) (cpolicy:int64) (pol:int64)
   (eccp:int64) (ecnt:byte) (ecurves:int64) (ecv:num->int64)
   (eids:num->int16).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms
      s0 WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    S2N_HCP_AGREE conn s0 s1 /\
    s2n_cfg_rel pkv ka kl conn cfg s0 /\
    read (memory :> bytes64 (word_add conn (word 8))) s0 = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s0 = override /\
    read (memory :> bytes64 (word_add config (word 96))) s0 = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 40))) s0 = eccp /\
    read (memory :> bytes8 eccp) s0 = ecnt /\
    read (memory :> bytes64 (word_add eccp (word 8))) s0 = ecurves /\
    (\i. read (memory :> bytes64 (word_add ecurves (word (8 * i)))) s0) =
    ecv /\
    (\i. read (memory :> bytes16 (ecv i)) s0) = eids
    ==> read (memory :> bytes64 (word_add conn (word 8))) s1 = config /\
        read (memory :> bytes64 (word_add conn (word 16))) s1 = override /\
        read (memory :> bytes64 (word_add config (word 96))) s1 = cpolicy /\
        read (memory :> bytes64 (word_add pol (word 40))) s1 = eccp /\
        read (memory :> bytes8 eccp) s1 = ecnt /\
        read (memory :> bytes64 (word_add eccp (word 8))) s1 = ecurves /\
        (!i. i < val ecnt
             ==> read (memory :> bytes64
                   (word_add ecurves (word (8 * i)))) s1 = ecv i /\
                 read (memory :> bytes16 (ecv i)) s1 = eids i)`;;

let S2N_HCT_CERT_G_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (pkv:num->int64->num option) (ka:int64) (kl:num)
   (config:int64) (override:int64) (cpolicy:int64) (pol:int64)
   (a_prefs:int64) (a_count:num) (a_sarr:int64) (a_sch:num->int64)
   (a_iana:num->int16) (a_hash:num->int32) (a_alg:num->int32)
   (a_minv:num->byte) (a_maxv:num->byte) (a_lnid:num->int16)
   (a_curve:num->int64) (a_cnid:num->int32) (a_pk:num->int64)
   (a_ch:num->int64) (a_hd:num->int64) (a_hpt:num->int32)
   (a_hnid:num->int32) (dc:num->int64).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms
      s0 WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    S2N_HCP_AGREE conn s0 s1 /\
    s2n_cfg_rel pkv ka kl conn cfg s0 /\
    s2n_cfg_ok pc conn s0 /\
    pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
    read (memory :> bytes64 (word_add conn (word 8))) s0 = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s0 = override /\
    read (memory :> bytes64 (word_add config (word 96))) s0 = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 24))) s0 = a_prefs /\
    val (read (memory :> bytes8 a_prefs) s0) = a_count /\
    read (memory :> bytes64 (word_add a_prefs (word 8))) s0 = a_sarr /\
    (\i. read (memory :> bytes64 (word_add a_sarr (word (8 * i)))) s0) =
    a_sch /\
    (\i. read (memory :> bytes16 (a_sch i)) s0) = a_iana /\
    (\i. read (memory :> bytes32 (word_add (a_sch i) (word 16))) s0) =
    a_hash /\
    (\i. read (memory :> bytes32 (word_add (a_sch i) (word 20))) s0) =
    a_alg /\
    (\i. read (memory :> bytes8 (word_add (a_sch i) (word 24))) s0) =
    a_minv /\
    (\i. read (memory :> bytes8 (word_add (a_sch i) (word 25))) s0) =
    a_maxv /\
    (\i. read (memory :> bytes16 (word_add (a_sch i) (word 26))) s0) =
    a_lnid /\
    (\i. read (memory :> bytes64 (word_add (a_sch i) (word 32))) s0) =
    a_curve /\
    (\i. read (memory :> bytes32 (word_add (a_curve i) (word 4))) s0) =
    a_cnid /\
    (\t. read (memory :> bytes64 (word_add config (word (24 + 8 * t)))) s0) =
    dc /\
    (\t. read (memory :> bytes64 (dc t)) s0) = a_ch /\
    (\t. read (memory :> bytes64 (word_add (dc t) (word 8))) s0) = a_pk /\
    (\t. read (memory :> bytes64 (word_add (a_ch t) (word 8))) s0) = a_hd /\
    (\t. read (memory :> bytes32 (a_hd t)) s0) = a_hpt /\
    (\t. read (memory :> bytes32 (word_add (a_hd t) (word 64))) s0) = a_hnid
    ==> a_count < 256 /\
        read (memory :> bytes64 (word_add conn (word 8))) s1 = config /\
        read (memory :> bytes64 (word_add conn (word 16))) s1 = override /\
        read (memory :> bytes64 (word_add config (word 96))) s1 = cpolicy /\
        read (memory :> bytes64 (word_add pol (word 24))) s1 = a_prefs /\
        read (memory :> bytes8 a_prefs) s1 = word a_count /\
        read (memory :> bytes64 (word_add a_prefs (word 8))) s1 = a_sarr /\
        (!i. i < a_count
             ==> read (memory :> bytes64 (word_add a_sarr (word (8 * i)))) s1 =
                 a_sch i) /\
        (!i. i < a_count
             ==> read (memory :> bytes16 (a_sch i)) s1 = a_iana i /\
                 read (memory :> bytes32 (word_add (a_sch i) (word 16))) s1 =
                 a_hash i /\
                 read (memory :> bytes32 (word_add (a_sch i) (word 20))) s1 =
                 a_alg i /\
                 read (memory :> bytes8 (word_add (a_sch i) (word 24))) s1 =
                 a_minv i /\
                 read (memory :> bytes8 (word_add (a_sch i) (word 25))) s1 =
                 a_maxv i /\
                 read (memory :> bytes16 (word_add (a_sch i) (word 26))) s1 =
                 a_lnid i /\
                 read (memory :> bytes64 (word_add (a_sch i) (word 32))) s1 =
                 a_curve i /\
                 read (memory :> bytes32 (word_add (a_curve i) (word 4))) s1 =
                 a_cnid i) /\
        (!t. t < 4
             ==> read (memory :> bytes64 (word_add config (word (24 + 8 * t))))
                   s1 = dc t) /\
        (!t. t < 4 /\ ~(dc t = word 0)
             ==> read (memory :> bytes64 (dc t)) s1 = a_ch t /\
                 read (memory :> bytes64 (word_add (dc t) (word 8))) s1 =
                 a_pk t) /\
        (!t. t < 4 /\ ~(dc t = word 0) /\ ~(a_ch t = word 0)
             ==> read (memory :> bytes64 (word_add (a_ch t) (word 8))) s1 =
                 a_hd t) /\
        (!t. t < 4 /\ ~(dc t = word 0) /\ ~(a_ch t = word 0) /\
             ~(a_hd t = word 0)
             ==> read (memory :> bytes32 (a_hd t)) s1 = a_hpt t /\
                 read (memory :> bytes32 (word_add (a_hd t) (word 64))) s1 =
                 a_hnid t)`;;

let S2N_HCT_DCSLOTS_G_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list) (config:int64)
   (dc:num->int64).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms
      s0 WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    S2N_HCP_AGREE conn s0 s1 /\
    read (memory :> bytes64 (word_add conn (word 8))) s0 = config /\
    (\t. read (memory :> bytes64 (word_add config (word (24 + 8 * t)))) s0) =
    dc
    ==> (!t. t < 4
             ==> read (memory :> bytes64
                   (word_add (read (memory :> bytes64
                               (word_add conn (word 8))) s0)
                     (word (24 + 8 * t)))) s1 = dc t) /\
        (!t. t < 4
             ==> read (memory :> bytes64
                   (word_add (read (memory :> bytes64
                               (word_add conn (word 8))) s1)
                     (word (24 + 8 * t)))) s1 = dc t)`;;

(* ------------------------------------------------------------------------- *)
(* The statements as assumed theorems (until the proofs of                   *)
(* s2n_hsl_ch_transport_proof.ml are linked).                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_READ_KEPT = assume_spec S2N_HCT_READ_KEPT_STMT;;

let S2N_HCT_STATIC_KEPT = assume_spec S2N_HCT_STATIC_KEPT_STMT;;

let S2N_HCT_CONN_KEPT = assume_spec S2N_HCT_CONN_KEPT_STMT;;

let S2N_HCT_SUITE_FOREIGN = assume_spec S2N_HCT_SUITE_FOREIGN_STMT;;

let S2N_HCT_GROUP_FOREIGN = assume_spec S2N_HCT_GROUP_FOREIGN_STMT;;

let S2N_HCT_SCHEME_FOREIGN = assume_spec S2N_HCT_SCHEME_FOREIGN_STMT;;

let S2N_HCT_DC_FOREIGN = assume_spec S2N_HCT_DC_FOREIGN_STMT;;

let S2N_HCT_SUITE = assume_spec S2N_HCT_SUITE_STMT;;

let S2N_HCT_GROUP = assume_spec S2N_HCT_GROUP_STMT;;

let S2N_HCT_CERT = assume_spec S2N_HCT_CERT_STMT;;

let S2N_HCT_DCSLOTS = assume_spec S2N_HCT_DCSLOTS_STMT;;

let S2N_HCT_SUITE_G = assume_spec S2N_HCT_SUITE_G_STMT;;

let S2N_HCT_GROUP_G = assume_spec S2N_HCT_GROUP_G_STMT;;

let S2N_HCT_CERT_G = assume_spec S2N_HCT_CERT_G_STMT;;

let S2N_HCT_DCSLOTS_G = assume_spec S2N_HCT_DCSLOTS_G_STMT;;
