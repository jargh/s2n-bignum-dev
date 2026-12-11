(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io: the proof of   *)
(* S2N_RRT_HEAD_EXTRA of s2n_rrt_stmts_spec.ml, and (through the same        *)
(* tactic, in s2n_rrs_head_extra_proof.ml) of S2N_RRS_HEAD_EXTRA of          *)
(* s2n_rrs_ant_spec.ml: the facts that the hypotheses and the precondition   *)
(* of s2n_read_full_record ask of the state at the call and that the head    *)
(* invariant of the driver gives, with the seven witnesses (the keyed MAC    *)
(* state of the null cipher, the algorithm and the key of the AEAD context). *)
(*                                                                           *)
(* In words, from the head invariant and the premises of the driver:         *)
(*  - the kTLS receive flag (bit 2 of the byte at the offset 2 of the        *)
(*    connection, in the configuration part s2n_cfg_ok) is bit 18 of the     *)
(*    first word;                                                            *)
(*  - the cursors of the stuffers (s2n_srv_in_rel): the cursor of buffer_in  *)
(*    is the number of header bytes when the header is incomplete, and with *)
(*    a complete header buffer_in has a block and nothing unread of its own; *)
(*  - the type word of the null cipher is 0 (s2n_lib_static) and the         *)
(*    protocol version is not SSLv3 (s2n_srv_fields_in: 0, TLS 1.2, 1.3);    *)
(*  - the block that the first receive allocates does not reach the end of  *)
(*    the address space (the allocator model and the regions of the          *)
(*    environment do not wrap around);                                       *)
(*  - the parse block p of the record is the initial block or the client's  *)
(*    block (the server mode). With the null cipher it is the initial block *)
(*    (S2N_RRT_OK_EXTRA): its suite, record algorithm and cipher are the     *)
(*    null ones, static objects of the data segment, and its record MAC is   *)
(*    the keyed HMAC state of the initial block (s2n_int_hashes). With any   *)
(*    other cipher it is the secure block, after a Finished message (the     *)
(*    null case gives p = initial, and the cipher of the initial block is    *)
(*    the null cipher): the suite is known (s2n_int_choice) and is one of    *)
(*    the three suites of TLS 1.3 (the table of the static suites), whose    *)
(*    record algorithm, cipher (AEAD, with the sizes 12, 0 and 16), decrypt  *)
(*    function and flags are those of the static data and of the relocated   *)
(*    slots of the loader; the AEAD context of the client's key (the         *)
(*    secure block, with one or two Finished messages: s2n_int_aead) holds   *)
(*    an algorithm that is not 0.                                            *)
(* The lemmas are the pure steps and the tables; the proof picks the parts   *)
(* of the head by their shapes (as S2N_RRT_OK_EXTRA does) and chains them.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_ok_extra_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_ok_extra_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* The kTLS flag: bit 2 of the byte at the offset 2 is bit 18 of the word.   *)
(* ------------------------------------------------------------------------- *)

let S2N_RRT_HX_BIT18 = prove
 (`!(b3:byte) (b2:byte) (b1:byte) (b0:byte).
     ~bit 2 b2
     ==> ~bit 18 (word_join (word_join b3 b2:int16) (word_join b1 b0:int16)
                  :int32)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BIT_WORD_JOIN; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_RRT_HX_KTLS = prove
 (`!(conn:int64) (s:armstate).
     ~bit 2 (read (memory :> bytes8 (word_add conn (word 2))) s)
     ==> ~bit 18 (read (memory :> bytes32 conn) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_MEMORY_BYTESIZED_SPLIT] THEN
  MATCH_ACCEPT_TAC S2N_RRT_HX_BIT18);;

(* ------------------------------------------------------------------------- *)
(* Containment in the data segment: of a numeral address, and the end of a   *)
(* block that lies in a region that does not wrap around. Two distinct       *)
(* numeral addresses are distinct words.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_RRT_HX_CONT = prove
 (`!(pc:num) (a:num) (n:num).
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     libs2n_data <= a /\ a + n <= libs2n_data + libs2n_data_size
     ==> contained (word (pc + a):int64,n)
                   (word (pc + libs2n_data):int64,libs2n_data_size)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[contained; contained_modulo; DIMINDEX_64; VAL_WORD] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `(a - libs2n_data) + i` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(pc + a) MOD 2 EXP 64 = pc + a /\
                (pc + libs2n_data) MOD 2 EXP 64 = pc + libs2n_data`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(pc + a) + i = (pc + libs2n_data) + ((a - libs2n_data) + i)`
    (fun th -> REWRITE_TAC[th; CONG_REFL]) THEN
  ASM_ARITH_TAC);;

let S2N_RRT_HX_CONT' = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) S2N_RRT_HX_CONT;;

let S2N_RRT_HX_CONT_END = prove
 (`!(x:int64) (m:num) (a:int64) (len:num).
     contained (x,m) (a,len) /\ val a + len < 2 EXP 64
     ==> val x + m < 2 EXP 64`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[contained; contained_modulo; DIMINDEX_64] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `val (x:int64) + m < 2 EXP 64` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `2 EXP 64 - 1 - val (x:int64)`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `((val (x:int64) + (2 EXP 64 - 1 - val x)) ==
                (val (a:int64) + j)) (mod (2 EXP 64))` THEN
  SUBGOAL_THEN `val (x:int64) + (2 EXP 64 - 1 - val x) = 2 EXP 64 - 1`
    SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  REWRITE_TAC[CONG] THEN
  SUBGOAL_THEN `(val (a:int64) + j) MOD 2 EXP 64 = val a + j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(2 EXP 64 - 1) MOD 2 EXP 64 = 2 EXP 64 - 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_RRT_HX_NEQ = prove
 (`!(pc:num) (a:num) (b:num).
     a < 2 EXP 64 /\ b < 2 EXP 64 /\ ~(a = b)
     ==> ~(word (pc + a):int64 = word (pc + b))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; GSYM CONG; CONG_ADD_LCANCEL_EQ] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`a:num`; `b:num`; `2 EXP 64`] CONG_IMP_EQ) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The block that the first receive allocates (16384 bytes) does not reach   *)
(* the end of the address space: a block of the allocator model lies in one  *)
(* of its regions, which do not wrap around.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_RRT_HX_ALLOC_AX = prove
 (`!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (h:H) (s:armstate) (n:num) (p:int64) (h':H).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ alloc h n = (p,h') /\ ~(p = word 0)
     ==> EX (contained (p,n)) regions`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN MESON_TAC[]);;

let S2N_RRT_HX_PB = prove
 (`!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions
     ==> val (FST (alloc h 16384)) + 16384 < 2 EXP 64`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `FST ((alloc:H->num->int64#H) h 16384) = word 0` THENL
   [ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                `s:armstate`; `16384`;
                `FST((alloc:H->num->int64#H) h 16384)`;
                `SND((alloc:H->num->int64#H) h 16384)`]
               S2N_RRT_HX_ALLOC_AX) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int64` (X_CHOOSE_THEN `len:num`
    STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions` THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:int64`; `len:num`]) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`FST((alloc:H->num->int64#H) h 16384)`; `16384`;
                `a:int64`; `len:num`] S2N_RRT_HX_CONT_END) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The static tables: a static suite whose IANA value is one of the three    *)
(* of TLS 1.3 is one of the three static suites of TLS 1.3.                  *)
(* ------------------------------------------------------------------------- *)

let rrt_hx_norm th =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC] th);;

let s2n_rrt_hx_su3_stmt =
 `!pc (su:int64) (s:armstate) (c16:int16).
     s2n_lib_static_tab pc s /\
     EX (\t. su = word(pc + FST t)) s2n_static_suites_gcc13_O2 /\
     s2n_rd_be16 (word_add su (word 24)) s = c16 /\
     (c16 = word 0x1301 \/ c16 = word 0x1302 \/ c16 = word 0x1303)
     ==> su = word(pc + data_s2n_tls13_aes_128_gcm_sha256) \/
         su = word(pc + data_s2n_tls13_aes_256_gcm_sha384) \/
         su = word(pc + data_s2n_tls13_chacha20_poly1305_sha256)`;;

let rrt_hx_su3_a : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `ALL (\(a,iana,auth,prf,minv).
          s2n_rd_be16 (word(pc + a + 24)) s =
          word(256 * (iana MOD 256) + iana DIV 256))
        s2n_static_suites_gcc13_O2` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if rrt_ox_has_const "s2n_lib_static_tab" (concl th) then
        MP_TAC(CONJUNCT1(REWRITE_RULE[s2n_lib_static_tab] th))
      else NO_TAC) THEN
    REWRITE_TAC[s2n_static_suites_gcc13_O2; ALL] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC S2N_RRT_OX_BE16_LE THEN
    (CONJ_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC NUM_REDUCE_CONV]);
    ALL_TAC];;

let rrt_hx_su3_b : tactic =
  rrt_hx_su3_a THEN
  FIRST_X_ASSUM(fun th ->
    if rrt_ox_has_const "s2n_lib_static_tab" (concl th) then ALL_TAC else
      NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_static_suites_gcc13_O2; ALL; EX; FST]) THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && (try lhand(lhand(concl th)) = `su:int64` with
      Failure _ -> false)
    then (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) th else NO_TAC);;

let rrt_hx_su3_case : tactic =
  RULE_ASSUM_TAC rrt_hx_norm THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `c16:int16`
    then SUBST_ALL_TAC (SYM th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && rrt_ox_has_const "s2n_rd_be16" (concl th)
    then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV;;

let S2N_RRT_HX_SU3 = prove(s2n_rrt_hx_su3_stmt,
  rrt_hx_su3_b THEN rrt_hx_su3_case);;

(* ------------------------------------------------------------------------- *)
(* The three suites of TLS 1.3: the record algorithm of each (the field of   *)
(* the suite), its cipher (the relocated slot of the loader), the AEAD       *)
(* object of the cipher (type 2, the sizes 12, 0 and 16), the decrypt        *)
(* function (AES-GCM or ChaCha20-Poly1305: the relocated slot of the cipher) *)
(* and the flags of the record algorithm (bit 2 set, bit 0 clear); the       *)
(* record algorithm and the cipher are in the data segment, and the cipher   *)
(* is not the null cipher.                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_rrt_hx_suite3_stmt =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate)
    (cs:int64) (ra:int64) (c:int64) (decf:int64) (flg:int32).
     s2n_srv_env pc imp hs12 sm12 s /\
     (cs = word(pc + data_s2n_tls13_aes_128_gcm_sha256) \/
      cs = word(pc + data_s2n_tls13_aes_256_gcm_sha384) \/
      cs = word(pc + data_s2n_tls13_chacha20_poly1305_sha256)) /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     read (memory :> bytes64 (word_add cs (word 48))) s = ra /\
     read (memory :> bytes64 ra) s = c /\
     read (memory :> bytes32 (word_add ra (word 12))) s = flg /\
     read (memory :> bytes64 (word_add c (word 16))) s = decf
     ==> contained (ra,24) (word(pc + libs2n_data),libs2n_data_size) /\
         contained (c,104) (word(pc + libs2n_data),libs2n_data_size) /\
         ~(c = word(pc + data_s2n_null_cipher)) /\
         read (memory :> bytes32 c) s = word 2 /\
         read (memory :> bytes8 (word_add c (word 8))) s = word 12 /\
         read (memory :> bytes8 (word_add c (word 9))) s = word 0 /\
         read (memory :> bytes8 (word_add c (word 10))) s = word 16 /\
         (decf = word(pc + s2n_aead_cipher_aes_gcm_decrypt) \/
          decf = word(pc + s2n_aead_chacha20_poly1305_decrypt)) /\
         bit 2 flg /\ ~bit 0 flg`;;

let rrt_hx_suite3_setup : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(fun th ->
    if rrt_ox_has_const "s2n_srv_env" (concl th) then
      MP_TAC(REWRITE_RULE[s2n_srv_env; s2n_lib_static; s2n_lib_init] th)
    else NO_TAC) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if rrt_ox_has_const "elf_relocated" (concl th) then
      MAP_EVERY ASSUME_TAC
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [1029224; 1029200; 1029176; 1016128;
                                  1016232; 1016544]) th)
    else NO_TAC);;

let rrt_hx_suite3_case : tactic =
  RULE_ASSUM_TAC rrt_hx_norm THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(rand(concl th)) &&
       mem (rand(concl th)) [`ra:int64`; `c:int64`; `decf:int64`; `flg:int32`]
    then SUBST_ALL_TAC(SYM th) else NO_TAC)) THEN
  REPEAT(CHANGED_TAC
    (ASM_REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC; WORD_ADD_0] THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV)));;

let rrt_hx_suite3_close : tactic =
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_RRT_HX_CONT' THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC S2N_RRT_HX_CONT' THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC S2N_RRT_HX_NEQ THEN CONV_TAC NUM_REDUCE_CONV];;

let S2N_RRT_HX_SUITE3 = prove(s2n_rrt_hx_suite3_stmt,
  rrt_hx_suite3_setup THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) &&
       (try lhand(lhand(concl th)) = `cs:int64` with Failure _ -> false)
    then (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) th else NO_TAC) THEN
  rrt_hx_suite3_case THEN rrt_hx_suite3_close);;

(* ------------------------------------------------------------------------- *)
(* The choices of the handshake: with messages, the suite of the secure      *)
(* block is a known suite of TLS 1.3. Pure steps: the case analysis of the   *)
(* parse block, the existence of the algorithm of the AEAD context, the      *)
(* hash of the primitives.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RRT_HX_CHOICE = prove
 (`!(cfg:tls_cfg) (conn:int64) (ms:(byte list)list) (s:armstate).
     ~(ms = []) /\ s2n_int_choice cfg conn ms s
     ==> tls_suite_known (s2n_conn_suite conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_int_choice cfg conn ms s` THEN
  REWRITE_TAC[s2n_int_choice; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `cert:tls_cert` (MP_TAC o CONJUNCT1)) THEN
  REWRITE_TAC[s2n_rel_choice] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o
    check (fun th -> rrt_ox_has_const "tls_suite_legal" (concl th))) THEN
  REWRITE_TAC[tls_suite_legal] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RRT_HX_LOGIC = prove
 (`!(p:int64) (ip:int64) (cp:int64) (r168:int64) (r176:int64) (nf:bool)
    (c:int64) (nl:int64).
     (p = ip \/ p = cp) /\ ip = r168 /\ cp = (if nf then r176 else r168) /\
     (p = r168 ==> c = nl)
     ==> c = nl \/ (nf /\ p = r176)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `nf:bool` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
                                  lhs(concl th) = `cp:int64`)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_RRT_HX_AEAD_NZ = prove
 (`!(c0:int16). ~(tls_suite_aead c0 = 0)`,
  GEN_TAC THEN REWRITE_TAC[tls_suite_aead] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let S2N_RRT_HX_AEAD = prove
 (`!(x:(num#byte list)option) (nf:num) (c0:int16) (k1:byte list)
    (k2:byte list).
     (nf = 1 ==> x = SOME(tls_suite_aead c0,k1)) /\
     (nf = 2 ==> x = SOME(tls_suite_aead c0,k2)) /\ 1 <= nf /\ nf <= 2
     ==> ?a k. x = SOME(a,k) /\ ~(a = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf = 1 \/ nf = 2` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_MESON_TAC[S2N_RRT_HX_AEAD_NZ]);;

let S2N_RRT_HX_PRIMS = prove
 (`!H SEAL OPEN pub pt dh ptv SIGN dps.
     tls_p_H (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) = H`,
  REWRITE_TAC[s2n_prims_of; tls_p_H]);;

(* ------------------------------------------------------------------------- *)
(* The proof from the head invariant. The premises are put among the         *)
(* assumptions (the head state is split by S2N_MP_HEAD_SPLIT), the parts     *)
(* that are used are picked by their shapes and the facts of the statement   *)
(* are proved one by one from them.                                          *)
(* ------------------------------------------------------------------------- *)

let rrt_hx_setup : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let hy = CONJUNCT1 th in
    let r1 = CONJUNCT2 th in
    let mid = CONJUNCT1 r1 in
    let defs = CONJUNCT2 r1 in
    rrt_ox_hy := hy;
    MAP_EVERY ASSUME_TAC ([hy; mid] @ rrt_pq_flatc mid @ rrt_pq_flatc defs));;

let rrt_hx_find (nm:string) (tm:term) (ths:thm list) : thm =
  try find (fun th -> aconv (concl th) tm) ths
  with Failure _ -> failwith ("rrt_hx_find " ^ nm);;

let rrt_hx_pq (nm:string) (asl:(string*thm) list) (c:term) (tac:tactic)
    : thm =
  rrt_ox_nm nm (fun () -> rrt_pq_prove asl c tac);;

let rrt_hx_head_parts (ths:thm list) : thm list * thm list =
  let head = rrt_ox_nm "head" (fun () ->
    find (rrt_ox_is_app "s2n_drv_head") ths) in
  let hpts = rrt_pq_flatc
    (MP (fst(EQ_IMP_RULE (SPEC_ALL S2N_MP_HEAD_SPLIT))) head) in
  let k = rrt_ox_nm "k" (fun () -> find (rrt_ox_is_app "s2n_mp_K") hpts) in
  let kparts = rrt_pq_flatc (REWRITE_RULE [s2n_mp_K] k) in
  (hpts,kparts);;

(* the facts of the head and of the premises that the proof uses, by name:  *)
(* those of S2N_RRT_OK_EXTRA, and the cursors of the stuffers, the kTLS      *)
(* flag, the protocol version, the null cipher, the suite, the AEAD          *)
(* contexts, the keyed MAC state, the allocator and the definitions of the   *)
(* ghosts                                                                    *)

let rrt_hx_facts (asl:(string*thm) list) : (string*thm) list =
  let base = rrt_ox_facts asl in
  let ths = map snd asl in
  let nmx n f = rrt_ox_nm n f in
  let (hpts,kparts) = rrt_hx_head_parts ths in
  let pick nm = nmx nm (fun () -> find (rrt_ox_is_app nm) kparts) in
  let inabs = nmx "inabs" (fun () ->
    find (rrt_ox_is_app "tls_inv_abs") hpts) in
  (* the cursors of the stuffers *)
  let inrel = nmx "inrel" (fun () ->
    find (rrt_ox_is_app "s2n_srv_in_rel") hpts) in
  let ip = rrt_pq_flatc
    (REWRITE_RULE [s2n_srv_in_rel; LET_DEF; LET_END_DEF] inrel) in
  let hw5 = `val (read (memory :> bytes32 (word_add conn (word 1660)))
                  (s:armstate)) = 5` in
  let hwlt = `val (read (memory :> bytes32 (word_add conn (word 1660)))
                   (s:armstate)) < 5` in
  let inrel3 = nmx "inrel3" (fun () -> find (fun th ->
    is_imp (concl th) && aconv (lhand (concl th)) hw5 &&
    is_conj (rand (concl th)) &&
    rrt_ox_has_const "bytes64" (lhand (rand (concl th))) &&
    can (find_term (fun u -> u = `1672`)) (concl th)) ip) in
  let inrel4 = nmx "inrel4" (fun () -> find (fun th ->
    is_imp (concl th) && aconv (lhand (concl th)) hwlt &&
    can (find_term (fun u -> u = `1696`)) (concl th) &&
    not(can (find_term (fun u -> u = `1736`)) (concl th))) ip) in
  (* the kTLS flag of the configuration *)
  let cfgok = pick "s2n_cfg_ok" in
  let cp = rrt_pq_flatc
    (REWRITE_RULE [s2n_cfg_ok; LET_DEF; LET_END_DEF] cfgok) in
  let ktls = rrt_hx_find "ktls"
    `~bit 2 (read (memory :> bytes8 (word_add conn (word 2)))
             (s:armstate))` cp in
  (* the version of the protocol *)
  let fi = pick "s2n_srv_fields_in" in
  let fp = rrt_pq_flatc
    (REWRITE_RULE [s2n_srv_fields_in; LET_DEF; LET_END_DEF] fi) in
  let apvf = rrt_hx_find "apvf"
    `val (read (memory :> bytes8 (word_add conn (word 163))) (s:armstate))
       = 0 \/
     val (read (memory :> bytes8 (word_add conn (word 163))) s) = 33 \/
     val (read (memory :> bytes8 (word_add conn (word 163))) s) = 34` fp in
  (* the environment: the type word of the null cipher *)
  let env = pick "s2n_srv_env" in
  let envparts = rrt_pq_flatc (REWRITE_RULE [s2n_srv_env] env) in
  let ls = nmx "ls" (fun () ->
    find (rrt_ox_is_app "s2n_lib_static") envparts) in
  let lsp = rrt_pq_flatc (REWRITE_RULE [s2n_lib_static] ls) in
  let nullty = rrt_hx_find "nullty"
    `read (memory :> bytes32 (word (pc + 1017784))) (s:armstate) = word 0`
    lsp in
  (* the suite of the secure block *)
  let suite = rrt_pq_flatc
    (REWRITE_RULE [s2n_int_suite; LET_DEF; LET_END_DEF; WORD_ADD_0]
       (pick "s2n_int_suite")) in
  let cont1 = el 0 (filter (rrt_ox_is_app "contained") suite) in
  (* the AEAD contexts *)
  let aead = rrt_pq_flatc
    (REWRITE_RULE [s2n_int_aead; LET_DEF; LET_END_DEF]
       (pick "s2n_int_aead")) in
  let aimp n = nmx ("aead " ^ string_of_int n) (fun () -> find (fun th ->
    is_imp (concl th) &&
    (let a = lhand (concl th) in
     is_eq a && rand a = mk_small_numeral n &&
     rrt_ox_has_const "tls_nfin" a) &&
    rrt_pq_has_var "aeadv" (rand (concl th)) &&
    (let eq = rand (concl th) in
     can (find_term (fun u -> u = `16`)) (lhand eq))) aead) in
  let aimp1 = aimp 1 and aimp2 = aimp 2 in
  (* the keyed MAC state of the initial parameters *)
  let hashes = rrt_pq_flatc
    (REWRITE_RULE [s2n_int_hashes; LET_DEF; LET_END_DEF]
       (pick "s2n_int_hashes")) in
  let hex = nmx "hashes_ex" (fun () -> find (fun th ->
    is_exists (concl th) &&
    rrt_ox_has_const "s2n_hmac_keyed_gcc13_O2" (concl th)) hashes) in
  (* the environment and the allocator *)
  let hyp_parts = rrt_pq_flatc
    (REWRITE_RULE [s2n_srv_env_hyp; s2n_srv_env_lib]
       (CONJUNCT1 !rrt_ox_hy)) in
  let amodel = nmx "amodel" (fun () ->
    find (rrt_ox_is_app "allocator_model") hyp_parts) in
  let regall = rrt_hx_find "regall"
    `ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions` hyp_parts in
  let prims = nmx "prims" (fun () -> find (fun th ->
    is_eq (concl th) && lhs (concl th) = `P:tls_prims`)
    (rrt_pq_flatc !rrt_ox_hy)) in
  let hrepr = rrt_hx_find "hrepr" `(heap_repr:H->armstate->bool) h s` ths in
  let dfn n = nmx ("def " ^ n) (fun () -> find (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = n && is_comb(rhs(concl th))) ths) in
  base @
  ["inabs",inabs; "inrel3",inrel3; "inrel4",inrel4; "ktls",ktls;
   "apvf",apvf; "env",env; "nullty",nullty; "cont1",cont1;
   "aimp1",aimp1; "aimp2",aimp2; "hashes_ex",hex; "amodel",amodel;
   "regall",regall; "prims",prims; "hrepr",hrepr;
   "dcfl",dfn "cfl"; "dhwc",dfn "hwc"; "dbrc",dfn "brc";
   "dbdata",dfn "bdata"; "dbwc",dfn "bwc"; "dapv",dfn "apv";
   "dpb",dfn "pb"; "dflg",dfn "flg"; "ddecf",dfn "decf";
   "dmac",dfn "mac"; "dkey",dfn "key"; "dactx",dfn "actx";
   "dam",dfn "am"];;

(* the facts that do not depend on the cipher: the kTLS flag, the cursors,   *)
(* the type word of the null cipher, the version, the allocated block        *)

let rrt_hx_indep (f:string->thm) : thm list =
  let th1 = rrt_hx_pq "ktls" ["kt",f "ktls"; "d",f "dcfl"] rrt_he_ktls
    (REWRITE_TAC[f "dcfl"] THEN MATCH_MP_TAC S2N_RRT_HX_KTLS THEN
     ACCEPT_TAC (f "ktls")) in
  let th2 = rrt_hx_pq "hwcbrc" ["i",f "inrel4"; "d1",f "dhwc";
                                "d2",f "dbrc"] rrt_he_hwcbrc
    (REWRITE_TAC[f "dhwc"; f "dbrc"] THEN ACCEPT_TAC (f "inrel4")) in
  let th3 = rrt_hx_pq "hdr" ["i",f "inrel3"; "d1",f "dhwc"; "d2",f "dbrc";
                             "d3",f "dbdata"; "d4",f "dbwc"] rrt_he_hdr
    (REWRITE_TAC[f "dhwc"; f "dbrc"; f "dbdata"; f "dbwc"] THEN
     ACCEPT_TAC (f "inrel3")) in
  let th7 = f "nullty" in
  let th8 = rrt_hx_pq "apv" ["a",f "apvf"; "d",f "dapv"] rrt_he_apv
    (DISCH_TAC THEN REWRITE_TAC[f "dapv"] THEN MP_TAC (f "apvf") THEN
     ARITH_TAC) in
  let pb = MATCH_MP S2N_RRT_HX_PB
    (CONJ (f "amodel") (CONJ (f "hrepr") (f "regall"))) in
  let th12 = rrt_hx_pq "pb" ["p",pb; "d",f "dpb"] rrt_he_pb
    (REWRITE_TAC[f "dpb"] THEN ACCEPT_TAC pb) in
  [th1; th2; th3; th7; th8; th12];;

(* the chain of the null parse block: with p the initial block, the suite   *)
(* is the null suite, the record algorithm the null one and the cipher the   *)
(* null cipher                                                               *)

let rrt_hx_r168 =
  `read (memory :> bytes64 (word_add conn (word 168))) (s:armstate)`;;
let rrt_hx_r176 =
  `read (memory :> bytes64 (word_add conn (word 176))) (s:armstate)`;;
let rrt_hx_nl = `word (pc + 1017784):int64`;;

let rrt_hx_nullchain (f:string->thm) (h_p:thm) : thm * thm * thm =
  let h_cs = TRANS (REWRITE_RULE [h_p] (f "dcs")) (f "suite_null") in
  let h_ra = TRANS (REWRITE_RULE [h_cs; S2N_RRT_OX_WADD] (f "dra"))
                   (f "null_ra") in
  let h_c = TRANS (REWRITE_RULE [h_ra] (f "dc")) (f "slot") in
  (h_cs,h_ra,h_c);;

(* the containment of a numeral address in the data segment *)

let rrt_hx_cont_inst (a:int) (n:int) (range:thm) : thm =
  let th = SPECL [`pc:num`; mk_small_numeral a; mk_small_numeral n]
                 S2N_RRT_HX_CONT in
  let [c1;c2;c3] = conjuncts (lhand (concl th)) in
  MP th (end_itlist CONJ [range; EQT_ELIM(NUM_REDUCE_CONV c2);
                          EQT_ELIM(NUM_REDUCE_CONV c3)]);;

let rrt_hx_mode0 (f:string->thm) : thm = TRANS (f "dmode") (f "mode0");;

let rrt_hx_hH (f:string->thm) : thm =
  TRANS (AP_TERM `tls_p_H` (f "prims")) (SPEC_ALL S2N_RRT_HX_PRIMS);;

let rrt_hx_inst (ws:term list) (t:term) : term = vsubst (zip ws rrt_ws) t;;

(* the end: the witnesses and the twelve facts *)

let rrt_hx_finish (ws:term list) (ths:thm list) : tactic =
  MAP_EVERY EXISTS_TAC ws THEN ACCEPT_TAC (end_itlist CONJ ths);;

(* case A: the cipher is the null cipher: the parse block is the initial     *)
(* block (S2N_RRT_OK_EXTRA, by the tactic of its proof), the keyed MAC state *)
(* is that of the head, the facts of an AEAD cipher are vacuous              *)

let rrt_hx_case_a (f:string->thm) (ind:thm list) (keyed:thm) (okx:thm)
    (hc:thm) (ws:term list) : tactic =
  let h_p = MP okx hc in
  let (h_cs,h_ra,h_c) = rrt_hx_nullchain f h_p in
  let range = f "range" in
  let [th1;th2;th3;th7;th8;th12] = ind in
  let th4 = rrt_hx_pq "A cs" ["h",h_cs] rrt_he_cs
    (REWRITE_TAC[h_cs] THEN ACCEPT_TAC (rrt_hx_cont_inst 1067208 104 range)) in
  let th5 = rrt_hx_pq "A ra" ["h",h_ra] rrt_he_ra
    (REWRITE_TAC[h_ra] THEN ACCEPT_TAC (rrt_hx_cont_inst 1029728 24 range)) in
  let th6 = rrt_hx_pq "A c" ["h",hc] rrt_he_c
    (REWRITE_TAC[hc] THEN ACCEPT_TAC (rrt_hx_cont_inst 1017784 104 range)) in
  let mode0 = rrt_hx_mode0 f in
  let hH = rrt_hx_hH f in
  let hmac = rrt_hx_pq "A mac" ["m",f "dmac"; "mode",mode0; "p",h_p]
    `mac = word_add (read (memory :> bytes64 (word_add conn (word 168)))
                      (s:armstate)) (word 40)`
    (REWRITE_TAC[f "dmac"; mode0; h_p; s2n_record_parse_peer_gcc13_O2] THEN
     CONV_TAC WORD_REDUCE_CONV) in
  let th9 = rrt_hx_pq "A keyed" ["k",keyed; "hH",hH; "am",f "dam";
                                 "mac",hmac]
    (rrt_hx_inst ws rrt_he_keyed)
    (DISCH_TAC THEN REWRITE_TAC[SYM hH; f "dam"; hmac] THEN
     ACCEPT_TAC keyed) in
  let th10 = rrt_hx_pq "A obj" ["c",hc] rrt_he_aead_obj (ASM_REWRITE_TAC[]) in
  let th11 = rrt_hx_pq "A ctx" ["c",hc] (rrt_hx_inst ws rrt_he_aead_ctx)
    (ASM_REWRITE_TAC[]) in
  rrt_hx_finish ws [th1;th2;th3;th4;th5;th6;th7;th8;th9;th10;th11;th12];;

(* case B: the cipher is not the null cipher: the parse block is the secure  *)
(* block (the case analysis of the block, with the null chain for the        *)
(* initial one), with a Finished message in the trace, a known suite, one of *)
(* the three suites of TLS 1.3, and an AEAD context that holds an algorithm  *)

let rrt_hx_case_b (f:string->thm) (ind:thm list) (keyed:thm) (hnc:thm)
    (ws5:term list) : tactic =
  let range = f "range" in
  let [th1;th2;th3;th7;th8;th12] = ind in
  let (pp,cp_if,[p;ip;cp]) = rrt_ox_parse f in
  let nf_tm = `1 <= tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost)))` in
  let hp_tm = mk_eq(p,rrt_hx_r168) in
  let (_,_,h_c0) = rrt_hx_nullchain f (ASSUME hp_tm) in
  let hnull = DISCH hp_tm h_c0 in
  let hlog = MP (SPECL [p; ip; cp; rrt_hx_r168; rrt_hx_r176; nf_tm;
                        `c:int64`; rrt_hx_nl] S2N_RRT_HX_LOGIC)
    (CONJ pp (CONJ (f "dip") (CONJ cp_if hnull))) in
  let nfp_tm = mk_conj(nf_tm,mk_eq(p,rrt_hx_r176)) in
  let nfp = rrt_hx_pq "B nfp" ["l",hlog; "n",hnc] nfp_tm (ASM_MESON_TAC[]) in
  let nf_th = CONJUNCT1 nfp and hp176 = CONJUNCT2 nfp in
  (* the trace is not empty, and the suite of the choices is known *)
  let ms_ne = REWRITE_RULE [f "fl"; APPEND_NIL]
    (MP (ISPEC `tls_ev_msgs (tls_g_tr (g:tls_ghost))` S2N_RRT_OX_NFIN)
        nf_th) in
  let choice' = REWRITE_RULE [f "fl"; APPEND_NIL] (f "choice") in
  let known = MP (SPECL [`cfg:tls_cfg`; `conn:int64`;
      `tls_ev_msgs (tls_g_tr (g:tls_ghost))`; `s:armstate`] S2N_RRT_HX_CHOICE)
    (CONJ ms_ne choice') in
  let known' = REWRITE_RULE [s2n_conn_suite; WORD_ADD_0; tls_suite_known]
    known in
  (* the suite is one of the three suites of TLS 1.3 *)
  let su = `read (memory :> bytes64 (read (memory :> bytes64
             (word_add conn (word 176))) (s:armstate))) s` in
  let be16 = lhand (lhand (concl known')) in
  let su3 = MP (SPECL [`pc:num`; su; `s:armstate`; be16] S2N_RRT_HX_SU3)
    (end_itlist CONJ [f "tab"; f "ex"; REFL be16; known']) in
  let hcs = REWRITE_RULE [hp176] (f "dcs") in
  let su3' = REWRITE_RULE [SYM hcs] su3 in
  let s3 = MP (SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                      `s:armstate`; `cs:int64`; `ra:int64`; `c:int64`;
                      `decf:int64`; `flg:int32`] S2N_RRT_HX_SUITE3)
    (end_itlist CONJ [f "env"; su3'; range; SYM (f "dra"); SYM (f "dc");
                      SYM (f "dflg"); SYM (f "ddecf")]) in
  let [c_ra;c_c;ne;t0;t8;t9;t10;dfd;b2;nb0] = rrt_pq_flatc s3 in
  (* the AEAD context of the client's key: the secure block, after one or *)
  (* two Finished messages (not more: the abstract invariant)             *)
  let le2 = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
                      S2N_RRT_NFIN_G) (CONJ (f "inabs") (f "fl")) in
  let hexist = MATCH_MP S2N_RRT_HX_AEAD
    (end_itlist CONJ [f "aimp1"; f "aimp2"; nf_th; le2]) in
  let mode0 = rrt_hx_mode0 f in
  let hactx = rrt_hx_pq "B actx" ["a",f "dactx"; "k",f "dkey"; "m",mode0;
                                  "p",hp176]
    `actx = read (memory :> bytes64 (word_add (read (memory :> bytes64
       (word_add conn (word 176))) (s:armstate)) (word 16))) s`
    (REWRITE_TAC[f "dactx"; f "dkey"; mode0; hp176;
                 s2n_record_parse_peer_gcc13_O2] THEN
     CONV_TAC WORD_REDUCE_CONV THEN
     REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
     CONV_TAC NUM_REDUCE_CONV) in
  X_CHOOSE_THEN `a':num` (X_CHOOSE_THEN `k':byte list` (fun hax ->
    let ws = ws5 @ [`a':num`; `k':byte list`] in
    let th4 = rrt_hx_pq "B cs" ["h",hcs; "c",f "cont1"] rrt_he_cs
      (REWRITE_TAC[hcs] THEN ACCEPT_TAC (f "cont1")) in
    let th9 = rrt_hx_pq "B keyed" ["n",hnc] (rrt_hx_inst ws rrt_he_keyed)
      (ASM_REWRITE_TAC[]) in
    let th10 = rrt_hx_pq "B obj" ["t0",t0; "t8",t8; "t9",t9; "t10",t10;
                                  "d",SYM (f "ddecf")] rrt_he_aead_obj
      (DISCH_TAC THEN ASM_REWRITE_TAC[]) in
    let th11 = rrt_hx_pq "B ctx" ["dfd",dfd; "b2",b2; "nb0",nb0;
                                  "hax",hax; "dam",f "dam";
                                  "hactx",hactx]
      (rrt_hx_inst ws rrt_he_aead_ctx)
      (DISCH_TAC THEN REWRITE_TAC[f "dam"; hactx] THEN ASM_REWRITE_TAC[]) in
    rrt_hx_finish ws [th1;th2;th3;th4;c_ra;c_c;th7;th8;th9;th10;th11;th12]))
    hexist;;

let rrt_hx_choose5 (th:thm) (k:thm -> tactic) : tactic =
  X_CHOOSE_THEN `ictx':int64` (X_CHOOSE_THEN `ikctx':int64`
    (X_CHOOSE_THEN `octx':int64` (X_CHOOSE_THEN `okctx':int64`
      (X_CHOOSE_THEN `mkey':byte list` k)))) th;;

(* the proof: the parse block of the null cipher is the initial block (the   *)
(* tactic of S2N_RRT_OK_EXTRA on its statement), the witnesses of the keyed  *)
(* MAC state are those of the head, and the two cases of the cipher          *)

let rrt_hx_main : tactic =
  SUBGOAL_THEN rrt_ok_extra_tm ASSUME_TAC THENL [rrt_ox_main; ALL_TAC] THEN
  W(fun (asl,w) ->
    let fs = rrt_hx_facts asl in
    let f n = assoc n fs in
    let ind = rrt_hx_indep f in
    let okx = rrt_hx_find "okx" rrt_ok_extra_tm (map snd asl) in
    rrt_hx_choose5 (f "hashes_ex") (fun hk ->
      let keyed = CONJUNCT1 hk in
      let ws5 = [`ictx':int64`; `ikctx':int64`; `octx':int64`;
                 `okctx':int64`; `mkey':byte list`] in
      let ws = ws5 @ [`0`; `[]:byte list`] in
      ASM_CASES_TAC `c = word (pc + 1017784):int64` THENL
       [W(fun (asl2,w2) ->
          let hc = rrt_hx_find "hc" `c = word (pc + 1017784):int64`
                     (map snd asl2) in
          rrt_hx_case_a f ind keyed okx hc ws);
        W(fun (asl2,w2) ->
          let hnc = rrt_hx_find "hnc" `~(c = word (pc + 1017784):int64)`
                      (map snd asl2) in
          rrt_hx_case_b f ind keyed hnc ws5)]));;

let S2N_RRT_HEAD_EXTRA = prove(S2N_RRT_HEAD_EXTRA_STMT,
  rrt_hx_setup THEN rrt_hx_main);;
