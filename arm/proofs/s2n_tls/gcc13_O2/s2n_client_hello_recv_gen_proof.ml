(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_hello_recv_gen_spec.ml.                *)
(*                                                                           *)
(* The function is proved by symbolic execution of its code. The call of the *)
(* heap-aware parse (s2n_parse_client_hello_keep) is used through its        *)
(* assumed theorem, with the numeric relation between the contents of the    *)
(* connection before and after the parse as a lemma                          *)
(* (S2N_CHRG_PARSED_OF_PARSE). The three exits of the parse and the exit of  *)
(* a failed retry comparison are closed on the spot. The success path splits *)
(* by the handshake type (a HelloRetryRequest handshake, the flag            *)
(* callback_invoked already set or not) and each case ends in the label      *)
(* 0x52980, where the connection holds the contents of the parse with the    *)
(* flags byte written. From there the code is the tail T_proc: the call of   *)
(* s2n_process_client_hello (used through its assumed theorem, for the       *)
(* carved model of the allocator) and the epilogue. The tail is proved once, *)
(* as a theorem about the state at the label, by composing three pieces of   *)
(* code with a lemma (S2N_CHRG_SEQ3), the instance of the process at the     *)
(* call being obtained from the antecedent of the tail (S2N_CHRG_PGANT2) and *)
(* the post of the process being transported to that of the function (a tree *)
(* of facts, transported fact by fact).                                      *)
(*                                                                           *)
(* The facts that the callees need about the data that the code reads        *)
(* through pointers (the policy, the cipher suites, the extension types, the *)
(* domain-name map and the like) are carried across the call of the parse as *)
(* a guard, a fact about all states with the same bytes in the regions that  *)
(* the callees keep, which the evidence of the statement (static data, the   *)
(* live blocks, the configuration extent) covers (s2n_chrg_ga_prove).        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_recv_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_decode.ml";;

let S2N_CHRG_EX = S2N_TLS_GCC13_O2_EXEC ["s2n_client_hello_recv"];;
(* ------------------------------------------------------------------------- *)
(* The statement, taken apart: its variables, antecedent, precondition,      *)
(* postcondition and frame, as terms.                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_chrg_has_str s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i+1)) in go 0;;
let s2n_chrg_short n t =
  let s = string_of_term t in
  let s = String.concat " " (List.filter (fun x -> x <> "")
    (String.split_on_char '\n' s)) in
  if String.length s > n then String.sub s 0 n ^ "..." else s;;

(* the statement *)
let s2n_chrg_c_stmt =
  S2N_CLIENT_HELLO_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let (s2n_chrg_c_vars, s2n_chrg_c_body) = strip_forall s2n_chrg_c_stmt;;
let (s2n_chrg_c_ant, s2n_chrg_c_ens) = dest_imp s2n_chrg_c_body;;
let s2n_chrg_c_ant_conjs = conjuncts s2n_chrg_c_ant;;
let (s2n_chrg_c_pre, s2n_chrg_c_post, s2n_chrg_c_frame) =
  match strip_comb s2n_chrg_c_ens with
    (_,[_;p;q;c]) -> (p,q,c) | _ -> failwith "ens";;
let s2n_chrg_c_pre_conjs = conjuncts (snd(dest_abs s2n_chrg_c_pre));;
let s2n_chrg_c_var nm = find (fun v -> fst(dest_var v) = nm) s2n_chrg_c_vars;;

(* ilist for a callee theorem: variables by name, with overrides *)
let s2n_chrg_ilist th rename =
  let vs = fst(strip_forall(concl th)) in
  map (fun v -> let nm = fst(dest_var v) in
         try assoc nm rename with Failure _ ->
         let w = (try s2n_chrg_c_var nm with Failure _ -> failwith ("no \
           variable "^nm)) in
         if type_of w = type_of v then w
         else failwith ("type mismatch for "^nm)) vs;;

(* ------------------------------------------------------------------------- *)
(* Lemmas on regions, bytes, and the allocator model.                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Lemmas about the message block and the allocator's regions (G1).          *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_EX_LIVE_REGIONS = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H)
    (s:armstate) (x:int64) (k:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ EX (contained (x,k)) (live h)
     ==> EX (contained (x,k)) regions`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALLOCATOR_MODEL_LIVE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `EX (contained (x:int64,k:num)) (live (h:H))` THEN
  REWRITE_TAC[GSYM EX_MEM; GSYM ALL_MEM; EXISTS_PAIR_THM; FORALL_PAIR_THM] THEN
  STRIP_TAC THEN DISCH_THEN(MP_TAC o SPECL [`p1:int64`; `p2:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_MESON_TAC[CONTAINED_TRANS]);;

(* the message bytes (bdata + rc, wc - rc) are apart from what regions are   *)
let S2N_CHRG_MSG_APART = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H)
    (s:armstate) (bdata:int64) (bsize:int32) (rc:int32) (wc:int32)
    (l:(int64#num)list).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\
     EX (contained (bdata,val bsize)) (live h) /\
     ALLPAIRS nonoverlapping l regions
     ==> ALL (nonoverlapping (word_add bdata (word(val rc)),
                              val(word_sub wc rc))) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ALLOC_IB_INSIDE_APART THEN
  MAP_EVERY EXISTS_TAC [`bdata:int64`; `val(bsize:int32)`;
                        `regions:(int64#num)list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_CHRG_EX_LIVE_REGIONS THEN
    MAP_EVERY EXISTS_TAC [`align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN `word_sub (word_add bdata (word(val(rc:int32)))) bdata =
                  word(val rc):int64` SUBST1_TAC THENL
     [CONV_TAC WORD_RULE; ALL_TAC] THEN
    SUBGOAL_THEN `val(word_sub wc rc:int32) = val wc - val rc`
      SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `val(rc:int32) MOD 2 EXP 64 = val rc` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `rc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      ARITH_TAC; ALL_TAC] THEN
    ASM_ARITH_TAC]);;

(* a range inside a live block is apart from what the regions are apart from *)
let S2N_CHRG_LIVE_APART = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H)
    (s:armstate) (b:int64) bn (c:int64) k (l:(int64#num)list).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (b,bn) (live h) /\ contained (c,k) (b,bn) /\
     ALLPAIRS nonoverlapping l regions
     ==> ALL (nonoverlapping (c,k)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ALLOC_IB_INSIDE_APART THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`; `regions:(int64#num)list`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_CHRG_EX_LIVE_REGIONS THEN
  MAP_EVERY EXISTS_TAC [`align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(b:int64,bn:num)` THEN
  ASM_REWRITE_TAC[CONTAINED_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The view of the struct s2n_client_hello in two memories (copied from the  *)
(* proof of s2n_parse_client_hello with the prefix S2N_CHRG_PV_).            *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_PV_MBYTES_EQ = prove
 (`!(a:int64) n (m1:int64->byte) m2.
     read (bytes(a,n)) m1 = read (bytes(a,n)) m2 <=>
     !i. i < n ==> m1 (word_add a (word i)) = m2 (word_add a (word i))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`;
                 `write memory (m2:int64->byte) ARB:armstate`;
                 `write memory (m1:int64->byte) ARB:armstate`]
                READ_MEMORY_BYTES_EQ_BYTES8) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT] THEN
  REWRITE_TAC[COMPONENT_READ_OVER_WRITE_CONV
   `read memory (write memory (m:int64->byte) s)`]);;

let S2N_CHRG_PV_MSUB = prove
 (`!(a:int64) n k j (m:int64->byte).
     k + j <= n
     ==> read (bytes(word_add a (word k),j)) m =
         (read (bytes(a,n)) m DIV 2 EXP (8 * k)) MOD 2 EXP (8 * j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CHRG_PV_MSUB_EQ = prove
 (`!(a:int64) b n k j (m1:int64->byte) (m2:int64->byte).
     read (bytes(a,n)) m1 = read (bytes(b,n)) m2 /\ k + j <= n
     ==> read (bytes(word_add a (word k),j)) m1 =
         read (bytes(word_add b (word k),j)) m2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_CHRG_PV_MSUB]);;

let S2N_CHRG_PV_MCONTAINED_EQ = prove
 (`!(q:int64) j md n (m1:int64->byte) (m2:int64->byte).
     contained (q,j) (md,n) /\ read (bytes(md,n)) m1 = read (bytes(md,n)) m2
     ==> read (bytes(q,j)) m1 = read (bytes(q,j)) m2`,
  REWRITE_TAC[S2N_CHRG_PV_MBYTES_EQ; CONTAINED] THEN MESON_TAC[]);;

let S2N_CHRG_PV_READN = prove
 (`(!(a:int64) (m:int64->byte).
      read (bytes64 a) m = word(read (bytes(a,8)) m)) /\
   (!(a:int64) (m:int64->byte).
      read (bytes32 a) m = word(read (bytes(a,4)) m)) /\
   (!(a:int64) (m:int64->byte).
      read (bytes16 a) m = word(read (bytes(a,2)) m)) /\
   (!(a:int64) (m:int64->byte).
      read (bytes8 a) m = word(read (bytes(a,1)) m)) /\
   (!(a:int64) n (m:int64->byte).
      read (bytelist(a,n)) m = bytelist_of_num n (read (bytes(a,n)) m))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytelist; READ_COMPONENT_COMPOSE;
              asword; through; read] THEN
  REWRITE_TAC[BYTES8_ELEMENT; READ_ELEMENT; READ_BYTES] THEN
  REWRITE_TAC[CONJUNCT1 LT; SING_GSPEC; NSUM_SING;
              ARITH_RULE `i < 1 <=> i = 0`; MULT_CLAUSES; EXP; WORD_ADD_0;
              WORD_VAL]);;

let S2N_CHRG_PV_BLOB_EQ = prove
 (`!(b1:int64) b2 md n (m1:int64->byte) (m2:int64->byte).
     read (bytes(b1,12)) m1 = read (bytes(b2,12)) m2 /\
     read (bytes(md,n)) m1 = read (bytes(md,n)) m2 /\
     s2n_pch_blob_in_gcc13_O2 b1 md n m1
     ==> s2n_pch_blob_gcc13_O2 b1 m1 = s2n_pch_blob_gcc13_O2 b2 m2 /\
         s2n_pch_blob_in_gcc13_O2 b2 md n m2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `read (bytes64 b1) (m1:int64->byte) = read (bytes64 b2) m2 /\
    read (bytes32(word_add b1 (word 8))) (m1:int64->byte) =
    read (bytes32(word_add b2 (word 8))) m2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[S2N_CHRG_PV_READN] THEN CONJ_TAC THEN AP_TERM_TAC THENL
     [ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
       `bytes(p:int64,8) = bytes(word_add p (word 0),8)`] THEN
      MATCH_MP_TAC S2N_CHRG_PV_MSUB_EQ THEN EXISTS_TAC `12` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC S2N_CHRG_PV_MSUB_EQ THEN EXISTS_TAC `12` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`s2n_pch_blob_in_gcc13_O2 b1 md n (m1:int64->byte)`] THEN
  REWRITE_TAC[s2n_pch_blob_gcc13_O2; s2n_pch_blob_in_gcc13_O2] THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  ASM_CASES_TAC
   `read (bytes32(word_add b2 (word 8))) (m2:int64->byte) = word 0`
  THEN ASM_REWRITE_TAC[VAL_WORD_0; S2N_CHRG_PV_READN] THENL
   [REWRITE_TAC[READ_BYTES; LT; EMPTY_GSPEC; NSUM_CLAUSES];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC S2N_CHRG_PV_MCONTAINED_EQ THEN
    MAP_EVERY EXISTS_TAC [`md:int64`; `n:num`] THEN ASM_REWRITE_TAC[]]);;

let S2N_CHRG_PV_VIEW_EQ = prove
 (`!(ch1:int64) ch2 md n (m1:int64->byte) (m2:int64->byte).
     read (bytes(ch1,840)) m1 = read (bytes(ch2,840)) m2 /\
     read (bytes(md,n)) m1 = read (bytes(md,n)) m2 /\
     s2n_pch_in_gcc13_O2 ch1 md n m1
     ==> s2n_pch_view_gcc13_O2 ch1 m1 = s2n_pch_view_gcc13_O2 ch2 m2 /\
         s2n_pch_in_gcc13_O2 ch2 md n m2`,
  let blobk_tac k =
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> t = `s2n_pch_blob_gcc13_O2`)) (concl th)
      then MP_TAC(SPEC k th) THEN ASSUME_TAC th else NO_TAC) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]; SIMP_TAC[]]
  and field_tac =
    REWRITE_TAC[S2N_CHRG_PV_READN] THEN AP_TERM_TAC THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        (let _,b = strip_forall(concl th) in is_imp b &&
         is_binary "<=" (lhand b))
      then MATCH_MP_TAC th else NO_TAC) THEN ASM_ARITH_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k j. k + j <= 840
          ==> read (bytes(word_add ch1 (word k),j)) (m1:int64->byte) =
              read (bytes(word_add ch2 (word k),j)) (m2:int64->byte)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CHRG_PV_MSUB_EQ THEN
    EXISTS_TAC `840` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k + 12 <= 840 /\
        s2n_pch_blob_in_gcc13_O2 (word_add ch1 (word k)) md n m1
        ==> s2n_pch_blob_gcc13_O2 (word_add ch1 (word k)) m1 =
            s2n_pch_blob_gcc13_O2 (word_add ch2 (word k)) m2 /\
            s2n_pch_blob_in_gcc13_O2 (word_add ch2 (word k)) md n m2`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC S2N_CHRG_PV_BLOB_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[s2n_pch_in_gcc13_O2] o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_pch_in_gcc13_O2"
    with Failure _ -> false)) THEN
  STRIP_TAC THEN
  REWRITE_TAC[s2n_pch_view_gcc13_O2; s2n_pch_in_gcc13_O2; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [field_tac; field_tac; blobk_tac `784`; blobk_tac `760`; blobk_tac `808`;
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN COND_CASES_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [blobk_tac `56 + 32 * k`; field_tac];
    blobk_tac `784`; blobk_tac `760`; blobk_tac `808`;
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN blobk_tac `56 + 32 * k`]);;

(* G2: the hrr view of the stored hello is a function of the bytes of the    *)
(* struct and of the stored message block                                    *)
let S2N_CHRG_VIEW_GLUE = prove
 (`!(ch:int64) (cdata:int64) n (m0:int64->byte) (m:int64->byte)
    (v:byte#byte list#(int32#byte list)#(int32#byte list)#(int32#byte list)#
       (num->(int32#byte list)#int16)) (hrr:bool).
     (hrr ==> s2n_pch_view_gcc13_O2 ch m0 = v /\
              s2n_pch_in_gcc13_O2 ch cdata n m0) /\
     read (bytes(ch,840)) m = read (bytes(ch,840)) m0 /\
     read (bytes(cdata,n)) m = read (bytes(cdata,n)) m0
     ==> (hrr ==> s2n_pch_view_gcc13_O2 ch m = v /\
                  s2n_pch_in_gcc13_O2 ch cdata n m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ch:int64`; `ch:int64`; `cdata:int64`; `n:num`;
                `m0:int64->byte`; `m:int64->byte`] S2N_CHRG_PV_VIEW_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

(* adjacent regions apart from X: the union is apart from X *)
let S2N_CHRG_NONOV_UNION = prove
 (`!(a:int64) m n (x:int64#num).
     nonoverlapping (a,m) x /\ nonoverlapping (word_add a (word m),n) x
     ==> nonoverlapping (a,m + n) x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[nonoverlapping; NONOVERLAPPING_MODULO_WORDWISE] THEN
  REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM;
              NOT_IN_EMPTY] THEN
  STRIP_TAC THEN X_GEN_TAC `y:int64` THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `i < m` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `y:int64`) THEN
    ASM_MESON_TAC[];
    SUBGOAL_THEN `?k. i = m + k /\ k < n` STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `i - m` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:int64`) THEN
    SUBGOAL_THEN `y:int64 = word_add (word_add a (word m)) (word k)`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]; ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

let S2N_CHRG_CONTAINED_WIN2 =
  let t1 = prove
   (`!sp:int64 k. word_sub (word_add (word_sub sp (word k)) (word 64))
                           (word_sub sp (word 65760)) =
                  word_sub (word 65824) (word k)`,
    REPEAT GEN_TAC THEN CONV_TAC WORD_RULE)
  and t2 = prove
   (`!k. k <= 65824 ==> word_sub (word 65824:int64) (word k) = word(65824 -
     k)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WORD_SUB]) in
  prove
   (`!(sp:int64) k. k <= 65824
       ==> contained (word_add (word_sub sp (word k)) (word 64),k)
                     (word_sub sp (word 65760),65824)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[t1] THEN ASM_SIMP_TAC[t2] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(65824 - k) MOD 2 EXP 64 = 65824 - k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* the window of the parse is apart from what the two pieces of it are       *)
let S2N_CHRG_WIN_APART = prove
 (`!(sp:int64) k (x:int64) (n:num).
     k <= 65824 /\
     nonoverlapping (word_sub sp (word 65760),65760) (x,n) /\
     nonoverlapping (sp,64) (x,n)
     ==> nonoverlapping (word_add (word_sub sp (word k)) (word 64),k) (x,n)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub (sp:int64) (word 65760),65824)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_CHRG_CONTAINED_WIN2 THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    REWRITE_TAC[ARITH_RULE `65824 = 65760 + 64`] THEN
    MATCH_MP_TAC S2N_CHRG_NONOV_UNION THEN
    ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub sp (word 65760)) (word 65760)
                               = sp`]]);;

(* the part of a region after its first 8 bytes *)
let S2N_CHRG_READ_TAIL8 = prove
 (`!(a:int64) k V (s:armstate).
     read (memory :> bytes(a,k)) s = V
     ==> read (memory :> bytes(word_add a (word 8),k - 8)) s = V DIV 2 EXP 64`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `k:num`; `V:num`; `s:armstate`]
    S2N_ERGA_READ_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_CASES_TAC `8 <= k` THENL
   [MP_TAC(SPECL [`a:int64`; `k:num`; `8`; `k - 8`;
      `read memory (s:armstate):int64->byte`] S2N_CHRG_PV_MSUB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ARITH_RULE `8 * 8 = 64`] THEN
    MATCH_MP_TAC MOD_LT THEN
    ASM_SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    SUBGOAL_THEN `2 EXP 64 * 2 EXP (8 * (k - 8)) = 2 EXP (8 * k)`
      SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `k - 8 = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `V DIV 2 EXP 64 = 0` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_LT THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP (8 * k)` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[LE_EXP] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]]);;

let S2N_CHRG_KEPT_OF = prove
 (`!(blocks:(int64#num)list) cont (sec:int64) (L:(int64#num)list)
    (s:armstate).
     (!b. MEM b blocks ==> MEM b L) /\
     ALL (\b. read (memory :> bytes b) s = cont b) L
     ==> S2N_CHV2_KEPT blocks cont sec s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_CHV2_KEPT] THEN
  SUBGOAL_THEN `!b. MEM b L ==> read (memory :> bytes b) (s:armstate) = cont b`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\b. read (memory :> bytes b) (s:armstate) = cont b) L`
     THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_CHRG_READ_TAIL8 THEN ASM_MESON_TAC[]]);;

let S2N_CHRG_MEMF = prove
 (`!(blocks:(int64#num)list) (L:(int64#num)list) cdata.
     (!b. MEM b blocks ==> MEM b L /\ ~(FST b = cdata))
     ==> (!b. MEM b blocks ==> MEM b (FILTER (\(q,n). ~(q = cdata)) L))`,
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST] THEN MESON_TAC[]);;

let S2N_CHRG_DECODED = prove
 (`!l:byte list. ~(s2n_get_client_hello_gcc13_O2 l = NONE)
   ==> ?hv hr hsid hcs hcm hes hrest.
        s2n_get_client_hello_gcc13_O2 l =
        SOME(ClientHello (hv:int16) (hr:byte list) (hsid:byte list)
               (hcs:int16 list) (hcm:byte list) (hes:tls_exts option),
             (hrest:byte list))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `s2n_get_client_hello_gcc13_O2 l` (cases "option")) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `hh:tls_client_hello#byte list` ASSUME_TAC) THEN
  MP_TAC(ISPEC `FST(hh:tls_client_hello#byte list)`
               (cases "tls_client_hello")) THEN
  STRIP_TAC THEN ASM_MESON_TAC[PAIR]);;

(* the result of the type check is the HelloRetryRequest test of the parse   *)
let S2N_CHRG_WAND16 = prove
 (`!h:int32. ~(word_and (word 16:int32) h = word 0) <=> bit 4 h`,
  GEN_TAC THEN BITBLAST_TAC);;

let S2N_CHRG_CHECK_RESULT = prove
 (`!(actual:byte) (mode:int32) (cv:byte) (cv':byte) (sv:byte)
    (htype:int32).
     ~(mode = word 1)
     ==> (if 33 < val(s2n_connection_protocol_version_gcc13_O2
                       actual mode cv' sv) /\
             ~(word_and (word 16:int32) htype = word 0)
          then word 1 else word 0):int64 =
         (if s2n_pch_hrr_gcc13_O2 actual mode cv sv htype
          then word 1 else word 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_pch_hrr_gcc13_O2; s2n_connection_protocol_version_gcc13_O2;
              S2N_CHRG_WAND16] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sub-ranges of regions with equal contents                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_AGREE_SUB = prove
 (`!(a:int64) k (b:int64) n (s:armstate) (s':armstate).
     contained (a,k) (b,n) /\
     read (memory :> bytes(b,n)) s = read (memory :> bytes(b,n)) s'
     ==> read (memory :> bytes(a,k)) s = read (memory :> bytes(a,k)) s'`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE; READ_BYTES_EQ;
    CONTAINED]) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_EQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    is_forall(concl th) && can (find_term (fun t -> t = `k:num`)) (concl th)))
      THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* a region at an offset from a base inside a larger one from the base *)
let S2N_CHRG_CONT_OFF = prove
 (`!(a:int64) i m k.
     i + m <= k /\ i < 2 EXP 64 ==> contained (word_add a (word i),m) (a,k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (a:int64) y) a = y`; VAL_WORD;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Helpers.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* helpers copied from s2n_client_hello_recv_proof.ml with prefix S2N_CHRG_ *)
let S2N_CHRG_UNGUARD_ONCE =
  W(fun (asl,w) ->
    let facts = map (fun (_,th) -> concl th) asl in
    let ok c =
      is_imp c &&
      (let p,q = dest_imp c in forall (fun x -> mem x facts) (conjuncts p)) in
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if not(ok c) then failwith "S2N_CHRG_UNGUARD_ONCE" else
      let p,q = dest_imp c in
      let ps = conjuncts p in
      STRIP_ASSUME_TAC(MP th (end_itlist CONJ
        (map (fun x -> snd(find (fun (_,t) -> concl t = x) asl)) ps)))));;

let S2N_CHRG_UNGUARD = REPEAT S2N_CHRG_UNGUARD_ONCE;;

let S2N_CHRG_EXPAND_COPIES =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let th' = REWRITE_RULE[ALL] th in
      if concl th' = concl th then failwith "same" else th') asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

let S2N_CHRG_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_CHRG_PC_SIMP ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_SIMP_TAC ths THEN DISCH_TAC);;

let S2N_CHRG_BITS = [S2N_CHRG_ZX_ZX; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32;
  DIMINDEX_64; ARITH];;

let S2N_CHRG_VALS =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    let c' = if is_neg c then dest_neg c else c in
    if is_eq c' && (let r = rand c' in is_comb r && is_const(rator r) &&
                    fst(dest_const(rator r)) = "word" && rand r = `0`) &&
       (let ty = type_of (lhand c') in
        match ty with Tyapp("word",_) -> true | _ -> false)
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* ALL, ALLPAIRS expanded copies of the pure assumptions *)
let S2N_CHRG_EXPAND_COPIES2 =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let th' = REWRITE_RULE[ALL; ALLPAIRS] th in
      if concl th' = concl th then failwith "same" else th') asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

let S2N_CHRG_WSUB_ADD = WORD_RULE
  `!x y z:int64. word_sub (word_add x y) z = word_add (word_sub x z) y`;;

(* debug version of S2N_ERGA_ALLOC_REBASE_TAC *)
(* the window of the parse (sk + 1296 bytes below the stack pointer after   *)
(* the prologue) inside the frame of the function (65856 bytes from sp -     *)
(* 65760)                                                                    *)
let S2N_CHRG_CONTAINED_WIN =
  let t1 = prove
   (`!sp:int64 k. word_sub (word_add (word_sub sp (word k)) (word 64))
                           (word_sub sp (word 65760)) =
                  word_sub (word 65824) (word k)`,
    REPEAT GEN_TAC THEN CONV_TAC WORD_RULE)
  and t2 = prove
   (`!k. k <= 65824 ==> word_sub (word 65824:int64) (word k) = word(65824 -
     k)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WORD_SUB]) in
  prove
   (`!(sp:int64) k. k <= 65824
       ==> contained (word_add (word_sub sp (word k)) (word 64),k)
                     (word_sub sp (word 65760),65856)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[t1] THEN ASM_SIMP_TAC[t2] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(65824 - k) MOD 2 EXP 64 = 65824 - k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_CHRG_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_ERGA_CONTAINED_TAC ORELSE
     S2N_ERGA_CONTAINED_DATA_TAC ORELSE S2N_ERGA_CONTAINED_ADD_TAC ORELSE
     (MATCH_MP_TAC S2N_CHRG_CONTAINED_WIN THEN FIRST_ASSUM ACCEPT_TAC)) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_CHRG_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_CHRG_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CHRG_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_CHRG_ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

(* the call of a heap-aware callee theorem at the state s(n-1): copy of      *)
(* S2N_ERGA_SUB_TAC with the stack window normalised                         *)
let s2n_chrg_dbg = ref false;;
let S2N_CHRG_DBG (msg:string) : tactic =
  fun g -> (if !s2n_chrg_dbg then Printf.printf "DBGSTEP %s\n%!" msg); ALL_TAC
    g;;

let S2N_CHRG_SUB_TAC_X extra (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_ERGA_IDEMPOT_TAC THEN
    S2N_CHRG_DBG "idempot" THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    S2N_CHRG_DBG "snapshot update" THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      let th2 = REWRITE_RULE[S2N_CHRG_WSUB_ADD] (REWRITE_RULE extra th1) in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_ERGA_STACK_NORM_CONV) th2))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_ERGA_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    S2N_CHRG_DBG "before bigstep" THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_CHRG_DBG "after bigstep" THEN
    S2N_CHRG_ALLOC_REBASE_TAC sv sv' THEN
    S2N_CHRG_DBG "after rebase" THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    S2N_CHRG_DBG "after call update" THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_ERGA_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* the snapshot of the allocator at the state s0, for the list (live h)      *)
let S2N_CHRG_SNAP0_TAC =
  S2N_ERGA_SNAPSHOT_TAC `s0:armstate` THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                 `s0:armstate`; `(live:H->(int64#num)list) h`]
                S2N_ERGA_BLOCKS_CONTAINED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

(* resolve the pc of the current state with only the given facts (the *)
(* assumption-based simplification is far too slow with 300 assumptions)     *)
let S2N_CHRG_PC_SIMP2 ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    SIMP_TAC ths THEN DISCH_TAC);;

let S2N_CHRG_PC_SIMP3 ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct
      then ASSUME_TAC(SIMP_RULE ths th) else NO_TAC));;


let S2N_CHRG_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_CHRG_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_CHRG_FINAL_TAC sv =
  S2N_ERGA_IDEMPOT_TAC THEN S2N_CHRG_ALLOC_FINAL_STATE_TAC sv;;

let S2N_CHRG_ALL_FILTER = prove
 (`!P Q (l:A list). ALL P l ==> ALL P (FILTER Q l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL_FILTER] THEN MATCH_MP_TAC MONO_ALL THEN
  SIMP_TAC[]);;

(* after the call of the parse: the blocks of the snapshot (the live blocks *)
(* but the stored hello) are in the regions *)
let S2N_CHRG_AFTER_A5 =
  MP_TAC(ISPECL [`\b:int64#num. EX (contained b) regions`;
                 `\(q:int64,n:num). ~(q = cdata)`;
                 `(live:H->(int64#num)list) h`] S2N_CHRG_ALL_FILTER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

let S2N_CHRG_SUB_TAC = S2N_CHRG_SUB_TAC_X [];;

let S2N_CHRG_STK32 = WORD_RULE
  `!x:int64. word_sub (word_add x (word 64)) (word 32) = word_add x (word
    32)`;;

(* ------------------------------------------------------------------------- *)
(* The statements of the pure lemmas of the success path, and their lemmas.  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The pure lemmas of the success path (statements; proofs to do).           *)
(* ------------------------------------------------------------------------- *)

let s2n_chrg_hello_tm =
  `ClientHello (hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
               (hcm:byte list) (hes:tls_exts option)`;;

(* PL1: the numeric relation after the parse, from the facts of its post     *)
let S2N_CHRG_PARSED_OF_PARSE_STMT =
  `!(conn:int64) (p:int64) (wc:int32) (rc:int32) (c0e:num) (c1:num) (fp:byte)
    (hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
    (hcm:byte list) (hes:tls_exts option) (hrest:byte list) (l:byte list)
    (s:armstate).
     ~(p = word 0) /\
     read (memory :> bytes(conn,4280)) s = c1 /\
     s2n_elp_bytes_gcc13_O2 c1 0 128 = s2n_elp_bytes_gcc13_O2 c0e 0 128 /\
     s2n_elp_bytes_gcc13_O2 c1 162 1734 = s2n_elp_bytes_gcc13_O2 c0e 162 1734
       /\
     s2n_elp_bytes_gcc13_O2 c1 1900 852 = s2n_elp_bytes_gcc13_O2 c0e 1900 852
       /\
     s2n_elp_bytes_gcc13_O2 c1 3592 688 = s2n_elp_bytes_gcc13_O2 c0e 3592 688
       /\
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
     read (memory :> bytes64(word_add conn (word 2752))) s = p /\
     read (memory :> bytes32(word_add conn (word(2752 + 8)))) s =
       word_sub wc rc /\
     read (memory :> bytes32(word_add conn (word(2752 + 12)))) s =
       word_sub wc rc /\
     bit 0 (read (memory :> bytes8(word_add conn (word(2752 + 16)))) s) /\
     read (memory :> bytes32(word_add conn (word(1872 + 24)))) s = wc /\
     read (memory :> bytes8(word_add conn (word 3586))) s = fp /\
     read (memory :> bytelist(p,val(word_sub wc rc))) s = S2N_CHV2_ERASED l /\
     s2n_client_hello_fields_gcc13_O2 (word_add conn (word 2752)) p
       (ClientHello hv hr hsid hcs hcm hes) s /\
     s2n_pch_conn_gcc13_O2 conn p (ClientHello hv hr hsid hcs hcm hes) s /\
     s2n_pch_in_gcc13_O2 (word_add conn (word 2752)) p (val(word_sub wc rc))
       (read memory s)
     ==> S2N_CHV2_PARSED c0e c1 p (val(word_sub wc rc)) wc fp
           (ClientHello hv hr hsid hcs hcm hes)`;;


(* PL3: the view of the struct after the parse is that of the decoded hello  *)
let S2N_CHRG_HVIEW_STMT =
  `!(conn:int64) (p:int64) (wc:int32) (rc:int32)
    (hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
    (hcm:byte list) (hes:tls_exts option) (hrest:byte list) (l:byte list)
    (s:armstate).
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
     read (memory :> bytelist(p,val(word_sub wc rc))) s = S2N_CHV2_ERASED l /\
     s2n_client_hello_fields_gcc13_O2 (word_add conn (word 2752)) p
       (ClientHello hv hr hsid hcs hcm hes) s /\
     s2n_pch_in_gcc13_O2 (word_add conn (word 2752)) p (val(word_sub wc rc))
       (read memory s)
     ==> s2n_pch_view_gcc13_O2 (word_add conn (word 2752)) (read memory s) =
         S2N_CHV2_HVIEW (ClientHello hv hr hsid hcs hcm hes)`;;

(* ========================================================================= *)
(* Reads of the connection as numbers: the fields of the state predicates of *)
(* the parse and the numeric relation PARSED (S2N_CHV2_PARSED)               *)
(* ========================================================================= *)

let S2N_CHRG_ELP_LT = prove
 (`!c k l. s2n_elp_bytes_gcc13_O2 c k l < 2 EXP (8 * l)`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

(* the fields of the region of the connection as words of the number *)
let S2N_CHRG_CRD = prove
 (`(!(conn:int64) c (s:armstate) k.
     read (memory :> bytes(conn,4280)) s = c /\ k + 8 <= 4280
     ==> read (memory :> bytes64(word_add conn (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 c k 8)) /\
   (!(conn:int64) c (s:armstate) k.
     read (memory :> bytes(conn,4280)) s = c /\ k + 4 <= 4280
     ==> read (memory :> bytes32(word_add conn (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 c k 4)) /\
   (!(conn:int64) c (s:armstate) k.
     read (memory :> bytes(conn,4280)) s = c /\ k + 2 <= 4280
     ==> read (memory :> bytes16(word_add conn (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 c k 2)) /\
   (!(conn:int64) c (s:armstate) k.
     read (memory :> bytes(conn,4280)) s = c /\ k + 1 <= 4280
     ==> read (memory :> bytes8(word_add conn (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 c k 1))`,
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`; `c:num`; `k:num`; `s:armstate`]
      S2N_CHB_READ_BYTES64);
    MP_TAC(SPECL [`conn:int64`; `4280`; `c:num`; `k:num`; `s:armstate`]
      S2N_CHB_READ_BYTES32);
    MP_TAC(SPECL [`conn:int64`; `4280`; `c:num`; `k:num`; `s:armstate`]
      S2N_CHB_READ_BYTES16);
    MP_TAC(SPECL [`conn:int64`; `4280`; `c:num`; `k:num`; `s:armstate`]
      S2N_CHB_READ_BYTES8)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; DIMINDEX_32; DIMINDEX_16; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_CHRG_WORD32_EQ0 = prove
 (`!x. x < 2 EXP 32 ==> ((word x:int32 = word 0) <=> x = 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32;
                                    VAL_WORD_0] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* instances of the conversion for the fields of a blob *)
let s2n_chrg_crd_inst c_conn k =
  let (th64,th32,th16,th8) =
    match CONJUNCTS S2N_CHRG_CRD with [a;b;c;d] -> (a,b,c,d) | _ -> failwith
      "crd" in
  (th64,th32,th16,th8);;

let s2n_chrg_hc_t =
  `read (memory :> bytes(conn:int64,4280)) (s:armstate) = (c:num)`;;

let S2N_CHRG_BLOB_EQV = prove
 (`!(conn:int64) c (s:armstate) off (data:int64) n.
     read (memory :> bytes(conn,4280)) s = c /\ off + 17 <= 4280
     ==> (s2n_client_hello_blob_gcc13_O2 (word_add conn (word off)) data n s
       <=>
          S2N_CHV2_BLOB c off data n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_client_hello_blob_gcc13_O2; S2N_CHV2_BLOB;
              GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `(off + 16) + 1 <= 4280 /\ (off + 12) + 4 <= 4280 /\
                (off + 8) + 4 <= 4280 /\ off + 8 <= 4280`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off:num`]
         (CONJUNCT1 S2N_CHRG_CRD)) (CONJ (ASSUME s2n_chrg_hc_t)
                                         (ASSUME `off + 8 <= 4280`))) THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off + 8`]
         (CONJUNCT1(CONJUNCT2 S2N_CHRG_CRD)))
         (CONJ (ASSUME s2n_chrg_hc_t) (ASSUME `(off + 8) + 4 <= 4280`))) THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off + 12`]
         (CONJUNCT1(CONJUNCT2 S2N_CHRG_CRD)))
         (CONJ (ASSUME s2n_chrg_hc_t) (ASSUME `(off + 12) + 4 <= 4280`))) THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off + 16`]
         (CONJUNCT2(CONJUNCT2(CONJUNCT2 S2N_CHRG_CRD))))
         (CONJ (ASSUME s2n_chrg_hc_t) (ASSUME `(off + 16) + 1 <= 4280`))) THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(SPEC `s2n_elp_bytes_gcc13_O2 c (off + 12) 4` S2N_CHRG_WORD32_EQ0) THEN
  ANTS_TAC THENL [MP_TAC(SPECL [`c:num`; `off + 12`; `4`] S2N_CHRG_ELP_LT) THEN
                  CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let S2N_CHRG_WORD8_EQ0 = prove
 (`!x. x < 2 EXP 8 ==> ((word x:byte = word 0) <=> x = 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8;
                                    VAL_WORD_0] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_CHRG_PEXT_EQV = prove
 (`!(conn:int64) c (s:armstate) off (data:int64) (t:int16) (d:byte list) w.
     read (memory :> bytes(conn,4280)) s = c /\ off + 29 <= 4280
     ==> (s2n_parsed_extension_gcc13_O2 (word_add conn (word off)) data (t,d) w
       s
          <=> S2N_CHV2_PEXT c off data (t,d) w)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_parsed_extension_gcc13_O2; S2N_CHV2_PEXT;
              GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `(off + 28) + 1 <= 4280 /\ (off + 26) + 2 <= 4280 /\
                (off + 24) + 2 <= 4280 /\ (off + 16) + 1 <= 4280 /\
                (off + 12) + 4 <= 4280 /\ (off + 8) + 4 <= 4280 /\
                off + 8 <= 4280` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off:num`]
         (CONJUNCT1 S2N_CHRG_CRD)) (CONJ (ASSUME s2n_chrg_hc_t)
                                         (ASSUME `off + 8 <= 4280`))) THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off + 8`]
         (CONJUNCT1(CONJUNCT2 S2N_CHRG_CRD)))
         (CONJ (ASSUME s2n_chrg_hc_t) (ASSUME `(off + 8) + 4 <= 4280`))) THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off + 12`]
         (CONJUNCT1(CONJUNCT2 S2N_CHRG_CRD)))
         (CONJ (ASSUME s2n_chrg_hc_t) (ASSUME `(off + 12) + 4 <= 4280`))) THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off + 16`]
         (CONJUNCT2(CONJUNCT2(CONJUNCT2 S2N_CHRG_CRD))))
         (CONJ (ASSUME s2n_chrg_hc_t) (ASSUME `(off + 16) + 1 <= 4280`))) THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off + 24`]
         (CONJUNCT1(CONJUNCT2(CONJUNCT2 S2N_CHRG_CRD))))
         (CONJ (ASSUME s2n_chrg_hc_t) (ASSUME `(off + 24) + 2 <= 4280`))) THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off + 26`]
         (CONJUNCT1(CONJUNCT2(CONJUNCT2 S2N_CHRG_CRD))))
         (CONJ (ASSUME s2n_chrg_hc_t) (ASSUME `(off + 26) + 2 <= 4280`))) THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off + 28`]
         (CONJUNCT2(CONJUNCT2(CONJUNCT2 S2N_CHRG_CRD))))
         (CONJ (ASSUME s2n_chrg_hc_t) (ASSUME `(off + 28) + 1 <= 4280`))) THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(SPEC `s2n_elp_bytes_gcc13_O2 c (off + 12) 4` S2N_CHRG_WORD32_EQ0) THEN
  ANTS_TAC THENL [MP_TAC(SPECL [`c:num`; `off + 12`; `4`] S2N_CHRG_ELP_LT) THEN
                  CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `s2n_elp_bytes_gcc13_O2 c (off + 28) 1` S2N_CHRG_WORD8_EQ0) THEN
  ANTS_TAC THENL [MP_TAC(SPECL [`c:num`; `off + 28`; `1`] S2N_CHRG_ELP_LT) THEN
                  CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let S2N_CHRG_PEXT_EQV2 = prove
 (`!(conn:int64) c (s:armstate) off (data:int64) (x:int16#byte list) w.
     read (memory :> bytes(conn,4280)) s = c /\ off + 29 <= 4280
     ==> (s2n_parsed_extension_gcc13_O2 (word_add conn (word off)) data x w s
          <=> S2N_CHV2_PEXT c off data x w)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_CHRG_PEXT_EQV THEN ASM_REWRITE_TAC[]);;

(* the bytes of the region of 32 bytes at an offset as the number *)
let S2N_CHRG_BYTES_EQV = prove
 (`!(conn:int64) c (s:armstate) k m.
     read (memory :> bytes(conn,4280)) s = c /\ k + m <= 4280
     ==> read (memory :> bytes(word_add conn (word k),m)) s =
         s2n_elp_bytes_gcc13_O2 c k m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ERGA_READ_BYTES THEN
  EXISTS_TAC `4280` THEN ASM_REWRITE_TAC[]);;

let S2N_CHRG_PEL_EQV = prove
 (`!(conn:int64) c (s:armstate) toff (base:int64) (es:tls_exts).
     read (memory :> bytes(conn,4280)) s = c /\ toff + 704 <= 4280
     ==> (s2n_parsed_extensions_list_gcc13_O2 (word_add conn (word toff)) base
            es s <=> S2N_CHV2_PEL c toff base es)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_parsed_extensions_list_gcc13_O2; S2N_CHV2_PEL;
              GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  (* the entries *)
  W(fun (asl,w) ->
    let (l,r) = dest_eq w in
    let a1 = hd(conjuncts l) and b1 = hd(conjuncts r) in
    let (j,ab) = dest_forall a1 and (j',bb) = dest_forall b1 in
    let (p,x) = dest_imp ab and (_,y) = dest_imp (vsubst [j,j'] bb) in
    let stm = mk_forall(j, mk_imp(p, mk_eq(x,y))) in
    SUBGOAL_THEN stm ASSUME_TAC THENL
     [X_GEN_TAC j THEN STRIP_TAC THEN
      MATCH_MP_TAC S2N_CHRG_PEXT_EQV2 THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `FST(EL (j:num) (es:tls_exts))` S2N_CHB_ID_MEM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_ARITH_TAC;
      ALL_TAC]) THEN
  (* the zero entries *)
  SUBGOAL_THEN
   `!k. k < 21 ==> read (memory :> bytes(word_add conn (word (toff + 32 *
     k)),32)) s =
                   s2n_elp_bytes_gcc13_O2 c (toff + 32 * k) 32`
   ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_CHRG_BYTES_EQV THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* the last fields *)
  MP_TAC(SPECL [`conn:int64`; `c:num`; `s:armstate`; `toff + 672`]
         (CONJUNCT1 S2N_CHRG_CRD)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `c:num`; `s:armstate`; `toff + 680`]
         (CONJUNCT1(CONJUNCT2 S2N_CHRG_CRD))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `c:num`; `s:armstate`; `toff + 684`]
         (CONJUNCT1(CONJUNCT2 S2N_CHRG_CRD))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `c:num`; `s:armstate`; `toff + 688`]
         (CONJUNCT2(CONJUNCT2(CONJUNCT2 S2N_CHRG_CRD)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `c:num`; `s:armstate`; `toff + 696`]
         (CONJUNCT1(CONJUNCT2(CONJUNCT2 S2N_CHRG_CRD)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPEC `s2n_elp_bytes_gcc13_O2 c (toff + 684) 4` S2N_CHRG_WORD32_EQ0)
    THEN
  ANTS_TAC THENL [MP_TAC(SPECL [`c:num`; `toff + 684`; `4`] S2N_CHRG_ELP_LT)
    THEN
                  CONV_TAC NUM_REDUCE_CONV; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_CHRG_FIELDS_EQV = prove
 (`!(conn:int64) c (s:armstate) ch (md:int64) (v:int16) (r:byte list)
    (sid:byte list) (cs:int16 list) (m:byte list) (e:tls_exts option).
     read (memory :> bytes(conn,4280)) s = c /\ ch + 840 <= 4280 /\
     LENGTH r = 32
     ==> (s2n_client_hello_fields_gcc13_O2 (word_add conn (word ch)) md
            (ClientHello v r sid cs m e) s <=>
          S2N_CHV2_FIELDS c ch md (ClientHello v r sid cs m e))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_client_hello_fields_gcc13_O2; S2N_CHV2_FIELDS;
              GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  MP_TAC(SPECL [`conn:int64`; `c:num`; `s:armstate`; `ch + 784`; `word_add md
    (word 35):int64`; `LENGTH(sid:byte list)`] S2N_CHRG_BLOB_EQV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `c:num`; `s:armstate`; `ch + 760`; `word_add md
    (word(37 + LENGTH(sid:byte list))):int64`; `2 * LENGTH(cs:int16 list)`]
    S2N_CHRG_BLOB_EQV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `c:num`; `s:armstate`; `ch + 808`; `word_add md
    (word(38 + LENGTH(sid:byte list) + 2 * LENGTH(cs:int16 list))):int64`;
    `LENGTH(m:byte list)`] S2N_CHRG_BLOB_EQV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `c:num`; `s:armstate`; `ch + 832`]
         (CONJUNCT2(CONJUNCT2(CONJUNCT2 S2N_CHRG_CRD)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytelist(word_add conn (word(ch + 24)),32)) s =
    r <=>
                s2n_elp_bytes_gcc13_O2 c (ch + 24) 32 = num_of_bytelist r`
   ASSUME_TAC THENL
   [REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
    MP_TAC(SPECL [`conn:int64`; `c:num`; `s:armstate`; `ch + 24`; `32`]
           S2N_CHRG_BYTES_EQV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!md':int64 es'.
      s2n_parsed_extensions_list_gcc13_O2 (word_add conn (word (ch + 56))) md'
        es' s <=> S2N_CHV2_PEL c (ch + 56) md' es'` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_CHRG_PEL_EQV THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHRG_BLOB_IN_EQV = prove
 (`!(conn:int64) c (s:armstate) off (md:int64) n.
     read (memory :> bytes(conn,4280)) s = c /\ off + 12 <= 4280
     ==> (s2n_pch_blob_in_gcc13_O2 (word_add conn (word off)) md n
            (read memory s) <=> S2N_CHV2_BLOB_IN c off md n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_pch_blob_in_gcc13_O2; S2N_CHV2_BLOB_IN;
              GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN `(off + 8) + 4 <= 4280 /\ off + 8 <= 4280`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off:num`]
         (CONJUNCT1 S2N_CHRG_CRD)) (CONJ (ASSUME s2n_chrg_hc_t)
                                         (ASSUME `off + 8 <= 4280`))) THEN
  MP_TAC(MP (SPECL [`conn:int64`; `c:num`; `s:armstate`; `off + 8`]
         (CONJUNCT1(CONJUNCT2 S2N_CHRG_CRD)))
         (CONJ (ASSUME s2n_chrg_hc_t) (ASSUME `(off + 8) + 4 <= 4280`))) THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(SPEC `s2n_elp_bytes_gcc13_O2 c (off + 8) 4` S2N_CHRG_WORD32_EQ0) THEN
  ANTS_TAC THENL [MP_TAC(SPECL [`c:num`; `off + 8`; `4`] S2N_CHRG_ELP_LT) THEN
                  CONV_TAC NUM_REDUCE_CONV; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(word(s2n_elp_bytes_gcc13_O2 c (off + 8) 4):int32) =
                s2n_elp_bytes_gcc13_O2 c (off + 8) 4` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(SPECL [`c:num`; `off + 8`; `4`] S2N_CHRG_ELP_LT) THEN
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[]]);;

let S2N_CHRG_IN_EQV = prove
 (`!(conn:int64) c (s:armstate) ch (md:int64) n.
     read (memory :> bytes(conn,4280)) s = c /\ ch + 840 <= 4280
     ==> (s2n_pch_in_gcc13_O2 (word_add conn (word ch)) md n (read memory s)
          <=> S2N_CHV2_IN c ch md n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_pch_in_gcc13_O2; S2N_CHV2_IN;
              GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `!off. off + 12 <= 4280 ==>
      (s2n_pch_blob_in_gcc13_O2 (word_add conn (word off)) md n (read memory s)
       <=> S2N_CHV2_BLOB_IN c off md n)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CHRG_BLOB_IN_EQV THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `ch + 840 <= 4280 ==> (ch + 784) + 12 <= 4280`] THEN
  SUBGOAL_THEN `!k. k < 21 ==> (ch + 56 + 32 * k) + 12 <= 4280`
    ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> try
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    (match concl th with Comb(Const("!",_),Abs(v,b)) -> v = `off:num` | _ ->
      false) with Failure _ -> false)) THEN
  ASM_SIMP_TAC[ARITH_RULE `ch + 840 <= 4280 ==> (ch + 760) + 12 <= 4280`;
               ARITH_RULE `ch + 840 <= 4280 ==> (ch + 808) + 12 <= 4280`]) THEN
  ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The message with the random erased, for a decoded hello                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_SUBLIST_RIGHT = prove
 (`!(l1:A list) l2 k m. LENGTH l1 <= k
     ==> SUB_LIST(k,m) (APPEND l1 l2) = SUB_LIST(k - LENGTH l1,m) l2`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; LENGTH; SUB_0] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:num` num_CASES) THEN STRIP_TAC THENL
   [UNDISCH_TAC `SUC (LENGTH (t:A list)) <= k` THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[SUB_LIST_CLAUSES; SUB_SUC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let S2N_CHRG_ERASED_DEC = prove
 (`!l (v:int16) (r:byte list) (rest:byte list).
     LENGTH r = 32 /\ l = APPEND (tls_u16 v) (APPEND r rest)
     ==> S2N_CHV2_ERASED l =
         APPEND (tls_u16 v) (APPEND (REPLICATE 32 (word 0:byte)) rest)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_ERASED] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16] THEN
  SUBGOAL_THEN `SUB_LIST(0,2) (APPEND (tls_u16 v) (APPEND r rest)) =
                tls_u16 v` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`tls_u16 (v:int16)`; `APPEND (r:byte list) (rest:byte
     list)`; `2`] SUB_LIST_APPEND_LEFT) THEN
    REWRITE_TAC[LENGTH_TLS_U16; LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPEC `tls_u16 v` SUB_LIST_LENGTH) THEN
    REWRITE_TAC[LENGTH_TLS_U16] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `SUB_LIST(34,(2 + LENGTH(r:byte list) + LENGTH(rest:byte list))
    - 34)
      (APPEND (tls_u16 v) (APPEND r rest)) = rest` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`tls_u16 (v:int16)`; `APPEND (r:byte list) (rest:byte
     list)`; `34`;
      `(2 + LENGTH(r:byte list) + LENGTH(rest:byte list)) - 34`]
      S2N_CHRG_SUBLIST_RIGHT) THEN
    REWRITE_TAC[LENGTH_TLS_U16] THEN ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:byte list`; `rest:byte list`; `32`;
      `(2 + LENGTH(r:byte list) + LENGTH(rest:byte list)) - 34`]
      S2N_CHRG_SUBLIST_RIGHT) THEN
    ASM_REWRITE_TAC[LE_REFL; ARITH_RULE `34 - 2 = 32`] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `34 - 2 = 32 /\ 32 - 32 = 0` STRIP_ASSUME_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `rest:byte list` SUB_LIST_LENGTH) THEN
    SUBGOAL_THEN `(2 + 32 + LENGTH(rest:byte list)) - 34 = LENGTH rest`
      SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[APPEND_ASSOC]);;

let S2N_CHRG_HELLO_PREFIX = prove
 (`!l (v:int16) (r:byte list) (sid:byte list) (cs:int16 list) (m:byte list)
    (e:tls_exts option) (rest:byte list).
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello v r sid cs m e,rest)
     ==> LENGTH r = 32 /\ LENGTH sid <= 32 /\
         ?tail. l = APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
           tail))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `e:tls_exts option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `es:tls_exts`
    SUBST1_TAC)) THEN
  DISCH_TAC THENL
   [MP_TAC(SPECL [`l:byte list`; `v:int16`; `r:byte list`; `sid:byte list`;
                  `cs:int16 list`; `m:byte list`; `rest:byte list`]
           S2N_CHB_HELLO_BYTES_NONE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `APPEND (tls_vector 2 (tls_list tls_u16 (cs:int16 list)))
                  (APPEND (tls_vector 1 (m:byte list)) (rest:byte list))` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`l:byte list`; `v:int16`; `r:byte list`; `sid:byte list`;
                  `cs:int16 list`; `m:byte list`; `es:tls_exts`;
                  `rest:byte list`] S2N_CHB_HELLO_BYTES_SOME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `APPEND (tls_vector 2 (tls_list tls_u16 (cs:int16 list)))
                  (APPEND (tls_vector 1 (m:byte list))
                     (APPEND (tls_extensions (es:tls_exts)) (rest:byte list)))`
                       THEN
    ASM_REWRITE_TAC[]]);;

let S2N_CHRG_SID_BYTES = prove
 (`!(md:int64) (v:int16) (sid:byte list) (tail:byte list) s.
     read (memory :> bytelist(md,
       LENGTH(APPEND (tls_u16 v) (APPEND (REPLICATE 32 (word 0:byte))
              (APPEND (tls_vector 1 sid) tail))))) s =
     APPEND (tls_u16 v) (APPEND (REPLICATE 32 (word 0:byte))
              (APPEND (tls_vector 1 sid) tail))
     ==> read (memory :> bytelist(word_add md (word 35),LENGTH sid)) s = sid`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`md:int64`;
    `APPEND (tls_u16 (v:int16)) (APPEND (REPLICATE 32 (word 0:byte))
       (tls_uint 1 (LENGTH(sid:byte list))))`;
    `sid:byte list`; `tail:byte list`; `s:armstate`] S2N_CHB_BYTELIST_MID) THEN
  SUBGOAL_THEN
   `APPEND (APPEND (tls_u16 (v:int16)) (APPEND (REPLICATE 32 (word 0:byte))
       (tls_uint 1 (LENGTH(sid:byte list)))))
     (APPEND sid (tail:byte list)) =
    APPEND (tls_u16 v) (APPEND (REPLICATE 32 (word 0:byte))
              (APPEND (tls_vector 1 sid) tail))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[tls_vector; APPEND_ASSOC]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_UINT;
              LENGTH_REPLICATE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC);;

let S2N_CHRG_SID_BYTES2 = prove
 (`!l (p:int64) (v:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
    (hcm:byte list) (hes:tls_exts option) (hrest:byte list) (s:armstate) n.
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello v hr hsid hcs hcm hes,hrest) /\
     read (memory :> bytelist(p,n)) s = S2N_CHV2_ERASED l
     ==> read (memory :> bytes(word_add p (word 35),LENGTH hsid)) s =
         num_of_bytelist hsid`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:byte list`; `v:int16`; `hr:byte list`; `hsid:byte list`;
                `hcs:int16 list`; `hcm:byte list`; `hes:tls_exts option`;
                `hrest:byte list`] S2N_CHRG_HELLO_PREFIX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `tail:byte list` ASSUME_TAC))) THEN
  MP_TAC(SPECL [`l:byte list`; `v:int16`; `hr:byte list`;
        `APPEND (tls_vector 1 (hsid:byte list)) (tail:byte list)`]
        S2N_CHRG_ERASED_DEC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[APPEND_ASSOC]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `read (memory :> bytelist(p:int64,
     LENGTH(S2N_CHV2_ERASED (l:byte list)))) (s:armstate) = S2N_CHV2_ERASED l`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> try
      lhand(concl th) = `read (memory :> bytelist(p:int64,n:num)) (s:armstate)`
      with Failure _ -> false)) THEN
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:int64`; `v:int16`; `hsid:byte list`; `tail:byte list`;
                `s:armstate`] S2N_CHRG_SID_BYTES) THEN
  ANTS_TAC THENL [FIRST_X_ASSUM(MP_TAC o check (fun th -> try
      lhand(concl th) = `read (memory :> bytelist(p:int64,
         LENGTH(S2N_CHV2_ERASED (l:byte list)))) (s:armstate)` with Failure _
           -> false)) THEN
      ASM_REWRITE_TAC[APPEND_ASSOC] THEN SIMP_TAC[];
      ALL_TAC] THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The relation between the connection's contents before and after the write *)
(* of the flags byte.                                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* PARSED from the postcondition of the parse                                *)
(* ------------------------------------------------------------------------- *)

let s2n_chrg_hc1_t =
  `read (memory :> bytes(conn:int64,4280)) (s:armstate) = (c1:num)`;;

let s2n_chrg_crd_of size kt =
  let th = match CONJUNCTS S2N_CHRG_CRD with
      [a;b;c;d] -> (match size with 8 -> d | 16 -> c | 32 -> b | _ -> a)
    | _ -> failwith "crd" in
  let side = mk_comb(mk_comb(`(<=):num->num->bool`,
               mk_comb(mk_comb(`(+):num->num->num`,kt),mk_small_numeral (size /
                 8))),
               `4280`) in
  let sth = EQT_ELIM(NUM_REDUCE_CONV side) in
  MP (SPECL [`conn:int64`; `c1:num`; `s:armstate`; kt] th)
     (CONJ (ASSUME s2n_chrg_hc1_t) sth);;

let s2n_chrg_crd_ths =
  map (fun (n,k) -> s2n_chrg_crd_of n k)
   [32, `1872 + 24`; 8, `160`; 8, `161`; 8, `3586`; 64, `2752`;
    32, `2752 + 8`; 32, `2752 + 12`; 8, `2752 + 16`];;

let S2N_CHRG_PARSED_OF_PARSE_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_PARSED] THEN
  MP_TAC(SPECL [`l:byte list`; `hv:int16`; `hr:byte list`; `hsid:byte list`;
                `hcs:int16 list`; `hcm:byte list`; `hes:tls_exts option`;
                `hrest:byte list`] S2N_CHRG_HELLO_PREFIX) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE s2n_chrg_crd_ths) THEN
  MP_TAC(SPECL [`l:byte list`; `p:int64`; `hv:int16`; `hr:byte list`;
                `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                `hes:tls_exts option`; `hrest:byte list`; `s:armstate`;
                `val(word_sub (wc:int32) rc)`] S2N_CHRG_SID_BYTES2) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `c1:num`; `s:armstate`; `2752`; `p:int64`;
                `hv:int16`; `hr:byte list`; `hsid:byte list`; `hcs:int16 list`;
                `hcm:byte list`; `hes:tls_exts option`] S2N_CHRG_FIELDS_EQV)
                  THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC]
    THEN
  MP_TAC(SPECL [`conn:int64`; `c1:num`; `s:armstate`; `2752`; `p:int64`;
                `val(word_sub (wc:int32) rc)`] S2N_CHRG_IN_EQV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC]
    THEN
  MP_TAC(SPECL [`conn:int64`; `c1:num`; `s:armstate`; `128`;
                `LENGTH(hsid:byte list)`] S2N_CHRG_BYTES_EQV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  UNDISCH_TAC `s2n_pch_conn_gcc13_O2 conn p
      (ClientHello hv hr hsid hcs hcm hes) s` THEN
  REWRITE_TAC[s2n_pch_conn_gcc13_O2] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE s2n_chrg_crd_ths) THEN
  REWRITE_TAC[S2N_CHV2_PARSE_KEEP; ALL; WORD_VAL] THEN
  REPEAT CONJ_TAC THEN FIRST [ASM_REWRITE_TAC[] THEN NO_TAC; ASM_MESON_TAC[]];;

let S2N_CHRG_PARSED_OF_PARSE = prove(S2N_CHRG_PARSED_OF_PARSE_STMT,
  S2N_CHRG_PARSED_OF_PARSE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The write of the flags byte keeps the other fields of the relation        *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_PUT_AVOID = prove
 (`!c v k l. k + l <= 3586
     ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 c 3586 1 v) k l =
         s2n_elp_bytes_gcc13_O2 c k l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:num`; `3586`; `1`; `v:num`; `k:num`; `l:num`]
         (CONJUNCT1 S2N_CHB_ELP_BYTES_PUT)) THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHRG_PUT_AVOID2 = prove
 (`!c v k l. 3587 <= k
     ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 c 3586 1 v) k l =
         s2n_elp_bytes_gcc13_O2 c k l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:num`; `3586`; `1`; `v:num`; `k:num`; `l:num`]
         (CONJUNCT1(CONJUNCT2 S2N_CHB_ELP_BYTES_PUT))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

let S2N_CHRG_BLOB_PUT = prove
 (`!c v off (data:int64) n. off + 17 <= 3586
     ==> (S2N_CHV2_BLOB (s2n_elp_put_gcc13_O2 c 3586 1 v) off data n <=>
          S2N_CHV2_BLOB c off data n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_BLOB] THEN
  SUBGOAL_THEN `off + 8 <= 3586 /\ (off + 8) + 4 <= 3586 /\
                (off + 12) + 4 <= 3586 /\ (off + 16) + 1 <= 3586`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_CHRG_PUT_AVOID]);;

let S2N_CHRG_PEXT_PUT = prove
 (`!c v off (data:int64) x w. off + 29 <= 3586
     ==> (S2N_CHV2_PEXT (s2n_elp_put_gcc13_O2 c 3586 1 v) off data x w <=>
          S2N_CHV2_PEXT c off data x w)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_CHV2_PEXT] THEN
  SUBGOAL_THEN `off + 8 <= 3586 /\ (off + 8) + 4 <= 3586 /\
                (off + 12) + 4 <= 3586 /\ (off + 16) + 1 <= 3586 /\
                (off + 24) + 2 <= 3586 /\ (off + 26) + 2 <= 3586 /\
                (off + 28) + 1 <= 3586` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_CHRG_PUT_AVOID]);;

let S2N_CHRG_PEL_PUT = prove
 (`!c v toff (base:int64) es. toff + 704 <= 3586
     ==> (S2N_CHV2_PEL (s2n_elp_put_gcc13_O2 c 3586 1 v) toff base es <=>
          S2N_CHV2_PEL c toff base es)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_PEL] THEN
  SUBGOAL_THEN `!j. j < LENGTH (es:tls_exts) /\
                    MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2
                ==> (toff + 32 * s2n_extension_id_gcc13_O2(FST(EL j es))) + 29
                    <= 3586` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `FST(EL (j:num) (es:tls_exts))` S2N_CHB_ID_MEM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k < 21 ==> (toff + 32 * k) + 32 <= 3586`
    ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(toff + 672) + 8 <= 3586 /\ (toff + 680) + 4 <= 3586 /\
                (toff + 684) + 4 <= 3586 /\ (toff + 688) + 1 <= 3586 /\
                (toff + 696) + 2 <= 3586` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  (* the entries *)
  W(fun (asl,w) ->
    let (l,r) = dest_eq w in
    let a1 = hd(conjuncts l) and b1 = hd(conjuncts r) in
    let (j,ab) = dest_forall a1 and (j',bb) = dest_forall b1 in
    let (p,x) = dest_imp ab and (_,y) = dest_imp (vsubst [j,j'] bb) in
    let stm = mk_forall(j, mk_imp(p, mk_eq(x,y))) in
    SUBGOAL_THEN stm ASSUME_TAC THENL
     [X_GEN_TAC j THEN STRIP_TAC THEN
      MATCH_MP_TAC S2N_CHRG_PEXT_PUT THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  (* the zero entries *)
  W(fun (asl,w) ->
    let (l,r) = dest_eq w in
    let a2 = el 1 (conjuncts l) and b2 = el 1 (conjuncts r) in
    let (k,ab) = dest_forall a2 and (k',bb) = dest_forall b2 in
    let (p,x) = dest_imp ab and (_,y) = dest_imp (vsubst [k,k'] bb) in
    let stm = mk_forall(k, mk_imp(p, mk_eq(x,y))) in
    SUBGOAL_THEN stm ASSUME_TAC THENL
     [X_GEN_TAC k THEN STRIP_TAC THEN
      MP_TAC(SPECL [`c:num`; `v:num`; `toff + 32 * (k:num)`; `32`]
             S2N_CHRG_PUT_AVOID) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC]) THEN
  ASM_SIMP_TAC[S2N_CHRG_PUT_AVOID] THEN ASM_MESON_TAC[]);;

let S2N_CHRG_BLOB_IN_PUT = prove
 (`!c v off (md:int64) n. off + 12 <= 3586
     ==> (S2N_CHV2_BLOB_IN (s2n_elp_put_gcc13_O2 c 3586 1 v) off md n <=>
          S2N_CHV2_BLOB_IN c off md n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_BLOB_IN] THEN
  SUBGOAL_THEN `off + 8 <= 3586 /\ (off + 8) + 4 <= 3586`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_CHRG_PUT_AVOID]);;

(* second part of the put lemmas: IN and FIELDS *)

let S2N_CHRG_IN_PUT = prove
 (`!c v ch (md:int64) n. ch + 833 <= 3586
     ==> (S2N_CHV2_IN (s2n_elp_put_gcc13_O2 c 3586 1 v) ch md n <=>
          S2N_CHV2_IN c ch md n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_IN] THEN
  SUBGOAL_THEN
   `(S2N_CHV2_BLOB_IN (s2n_elp_put_gcc13_O2 c 3586 1 v) (ch + 784) md n <=>
     S2N_CHV2_BLOB_IN c (ch + 784) md n) /\
    (S2N_CHV2_BLOB_IN (s2n_elp_put_gcc13_O2 c 3586 1 v) (ch + 760) md n <=>
     S2N_CHV2_BLOB_IN c (ch + 760) md n) /\
    (S2N_CHV2_BLOB_IN (s2n_elp_put_gcc13_O2 c 3586 1 v) (ch + 808) md n <=>
     S2N_CHV2_BLOB_IN c (ch + 808) md n) /\
    (!k. k < 21
         ==> (S2N_CHV2_BLOB_IN (s2n_elp_put_gcc13_O2 c 3586 1 v)
                (ch + 56 + 32 * k) md n <=>
              S2N_CHV2_BLOB_IN c (ch + 56 + 32 * k) md n))`
   MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_CHRG_BLOB_IN_PUT THEN ASM_ARITH_TAC;
      MATCH_MP_TAC S2N_CHRG_BLOB_IN_PUT THEN ASM_ARITH_TAC;
      MATCH_MP_TAC S2N_CHRG_BLOB_IN_PUT THEN ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CHRG_BLOB_IN_PUT THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  MESON_TAC[]);;

let S2N_CHRG_FIELDS_PUT = prove
 (`!c vv ch (md:int64) (v:int16) (r:byte list) (sid:byte list)
    (cs:int16 list) (m:byte list) (e:tls_exts option). ch + 833 <= 3586
     ==> (S2N_CHV2_FIELDS (s2n_elp_put_gcc13_O2 c 3586 1 vv) ch md
            (ClientHello v r sid cs m e) <=>
          S2N_CHV2_FIELDS c ch md (ClientHello v r sid cs m e))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_FIELDS] THEN
  SUBGOAL_THEN `(ch + 832) + 1 <= 3586 /\ (ch + 24) + 32 <= 3586`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(ch + 784) + 17 <= 3586 /\ (ch + 760) + 17 <= 3586 /\
                (ch + 808) + 17 <= 3586 /\ (ch + 56) + 704 <= 3586`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_CHRG_PUT_AVOID; S2N_CHRG_BLOB_PUT; S2N_CHRG_PEL_PUT]);;

(* the relation after the write of the flags byte (3586)                     *)

let S2N_CHRG_PUT_SELF = prove
 (`!c (fl:byte).
     word(s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 c 3586 1 (val fl))
            3586 1):byte = fl`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_CHB_ELP_BYTES_PUT)] THEN
  MP_TAC(ISPEC `fl:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(fl:byte) MOD 2 EXP (8 * 1) = val fl`
    SUBST1_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[WORD_VAL]]);;

let S2N_CHRG_PARSED_PUT = prove
 (`!l c0e c1 p n wc fp fl v r sid cs m e rest.
     s2n_get_client_hello_gcc13_O2 l = SOME(ClientHello v r sid cs m e,rest) /\
     S2N_CHV2_PARSED c0e c1 p n wc fp (ClientHello v r sid cs m e)
     ==> S2N_CHV2_PARSED c0e (s2n_elp_put_gcc13_O2 c1 3586 1 (val fl)) p n wc
           fl (ClientHello v r sid cs m e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:byte list`; `v:int16`; `r:byte list`; `sid:byte list`;
                `cs:int16 list`; `m:byte list`; `e:tls_exts option`;
                `rest:byte list`] S2N_CHRG_HELLO_PREFIX) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `128 + LENGTH(sid:byte list) <= 3586` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `S2N_CHV2_PARSED c0e c1 p n wc fp
                 (ClientHello v r sid cs m e)` THEN
  REWRITE_TAC[S2N_CHV2_PARSED; S2N_CHV2_PARSE_KEEP; ALL] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_SIMP_TAC[S2N_CHRG_PUT_AVOID; S2N_CHRG_PUT_AVOID2; S2N_CHRG_FIELDS_PUT;
               S2N_CHRG_IN_PUT; S2N_CHRG_PUT_SELF; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The view of the stored hello, and the message parts.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The view of the parsed hello (HVIEW): the bytes of the message parts      *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_METHODS_BYTES = prove
 (`!(md:int64) v r sid cs m tail s.
     LENGTH r = 32 /\
     read (memory :> bytelist(md,
       LENGTH(APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
              (APPEND (tls_vector 2 (tls_list tls_u16 cs))
                (APPEND (tls_vector 1 m) tail))))))) s =
     APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
              (APPEND (tls_vector 2 (tls_list tls_u16 cs))
                (APPEND (tls_vector 1 m) tail))))
     ==> read (memory :> bytelist(
            word_add md (word(38 + LENGTH sid + 2 * LENGTH cs)),
            LENGTH m)) s = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`md:int64`;
    `APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
       (APPEND (tls_vector 2 (tls_list tls_u16 cs))
          (tls_uint 1 (LENGTH(m:byte list))))))`;
    `m:byte list`; `tail:byte list`; `s:armstate`]
    S2N_CHB_BYTELIST_MID) THEN
  SUBGOAL_THEN
   `APPEND (APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
       (APPEND (tls_vector 2 (tls_list tls_u16 cs))
          (tls_uint 1 (LENGTH(m:byte list)))))))
     (APPEND m tail) =
    APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
       (APPEND (tls_vector 2 (tls_list tls_u16 cs))
          (APPEND (tls_vector 1 m) tail))))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[tls_vector; APPEND_ASSOC]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_UINT;
              LENGTH_TLS_VECTOR; S2N_CHB_LENGTH_LIST_U16] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 + 32 + (1 + LENGTH(sid:byte list)) +
                (2 + 2 * LENGTH(cs:int16 list)) + 1 =
                38 + LENGTH sid + 2 * LENGTH cs` (fun th -> REWRITE_TAC[th])
                  THEN
  ARITH_TAC);;

let S2N_CHRG_MSG_PARTS = prove
 (`!l (p:int64) v hr hsid hcs hcm hes hrest (s:armstate) n.
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello v hr hsid hcs hcm hes,hrest) /\
     read (memory :> bytelist(p,n)) s = S2N_CHV2_ERASED l
     ==> read (memory :> bytelist(word_add p (word 35),LENGTH hsid)) s =
         hsid /\
         read (memory :> bytelist(word_add p (word(37 + LENGTH hsid)),
                                  2 * LENGTH hcs)) s = tls_list tls_u16 hcs /\
         read (memory :> bytelist(
            word_add p (word(38 + LENGTH hsid + 2 * LENGTH hcs)),
            LENGTH hcm)) s = hcm /\
         (!es. hes = SOME es
               ==> read (memory :> bytelist(
                      word_add p (word(40 + LENGTH hsid + 2 * LENGTH hcs +
                                       LENGTH hcm)),
                      LENGTH(tls_list tls_extension es))) s =
                   tls_list tls_extension es /\
                   40 + LENGTH hsid + 2 * LENGTH hcs + LENGTH hcm +
                   LENGTH(tls_list tls_extension es) <= n) /\
         LENGTH hsid <= 32 /\ LENGTH hcm <= 255 /\ 2 * LENGTH hcs <= 65534 /\
         1 <= LENGTH hcs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytelist(p:int64,
     LENGTH(S2N_CHV2_ERASED (l:byte list)))) (s:armstate) =
     S2N_CHV2_ERASED l` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> try
      lhand(concl th) = `read (memory :> bytelist(p:int64,n:num)) (s:armstate)`
      with Failure _ -> false)) THEN
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(S2N_CHV2_ERASED (l:byte list)) = n` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> try
      lhand(concl th) = `read (memory :> bytelist(p:int64,n:num)) (s:armstate)`
      with Failure _ -> false)) THEN
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `hes:tls_exts option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `es:tls_exts` SUBST_ALL_TAC)) THENL
   [MP_TAC(SPECL [`l:byte list`; `v:int16`; `hr:byte list`; `hsid:byte list`;
                  `hcs:int16 list`; `hcm:byte list`; `hrest:byte list`]
           S2N_CHB_HELLO_BYTES_NONE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`l:byte list`; `v:int16`; `hr:byte list`;
      `APPEND (tls_vector 1 (hsid:byte list))
         (APPEND (tls_vector 2 (tls_list tls_u16 (hcs:int16 list)))
            (APPEND (tls_vector 1 (hcm:byte list)) (hrest:byte list)))`]
      S2N_CHRG_ERASED_DEC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
      `S2N_CHV2_ERASED (l:byte list) =
       APPEND (tls_u16 v) (APPEND (REPLICATE 32 (word 0:byte))
         (APPEND (tls_vector 1 (hsid:byte list))
           (APPEND (tls_vector 2 (tls_list tls_u16 (hcs:int16 list)))
              (APPEND (tls_vector 1 (hcm:byte list)) (hrest:byte list)))))`])
                THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:int64`; `v:int16`; `hsid:byte list`;
      `APPEND (tls_vector 2 (tls_list tls_u16 (hcs:int16 list)))
         (APPEND (tls_vector 1 (hcm:byte list)) (hrest:byte list))`;
      `s:armstate`] S2N_CHRG_SID_BYTES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL [`p:int64`; `v:int16`; `REPLICATE 32 (word 0:byte)`;
      `hsid:byte list`; `hcs:int16 list`;
      `APPEND (tls_vector 1 (hcm:byte list)) (hrest:byte list)`;
      `s:armstate`] S2N_CHB_SUITES_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_REPLICATE]; DISCH_TAC] THEN
    MP_TAC(SPECL [`p:int64`; `v:int16`; `REPLICATE 32 (word 0:byte)`;
      `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
      `hrest:byte list`; `s:armstate`] S2N_CHRG_METHODS_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_REPLICATE]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[option_DISTINCT] THEN
    MP_TAC(SPEC `hcs:int16 list` S2N_CHB_LENGTH_LIST_U16) THEN
    SUBGOAL_THEN `2 EXP 16 - 2 = 65534` ASSUME_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tls_bounded]) THEN
    DISCH_TAC THEN CONJ_TAC THEN ASM_ARITH_TAC;
    MP_TAC(SPECL [`l:byte list`; `v:int16`; `hr:byte list`; `hsid:byte list`;
                  `hcs:int16 list`; `hcm:byte list`; `es:tls_exts`;
                  `hrest:byte list`] S2N_CHB_HELLO_BYTES_SOME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`l:byte list`; `v:int16`; `hr:byte list`;
      `APPEND (tls_vector 1 (hsid:byte list))
         (APPEND (tls_vector 2 (tls_list tls_u16 (hcs:int16 list)))
            (APPEND (tls_vector 1 (hcm:byte list))
               (APPEND (tls_extensions es) (hrest:byte list))))`]
      S2N_CHRG_ERASED_DEC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
      `S2N_CHV2_ERASED (l:byte list) =
       APPEND (tls_u16 v) (APPEND (REPLICATE 32 (word 0:byte))
         (APPEND (tls_vector 1 (hsid:byte list))
           (APPEND (tls_vector 2 (tls_list tls_u16 (hcs:int16 list)))
              (APPEND (tls_vector 1 (hcm:byte list))
                (APPEND (tls_extensions es) (hrest:byte list))))))`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:int64`; `v:int16`; `hsid:byte list`;
      `APPEND (tls_vector 2 (tls_list tls_u16 (hcs:int16 list)))
         (APPEND (tls_vector 1 (hcm:byte list))
            (APPEND (tls_extensions es) (hrest:byte list)))`;
      `s:armstate`] S2N_CHRG_SID_BYTES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL [`p:int64`; `v:int16`; `REPLICATE 32 (word 0:byte)`;
      `hsid:byte list`; `hcs:int16 list`;
      `APPEND (tls_vector 1 (hcm:byte list))
         (APPEND (tls_extensions es) (hrest:byte list))`;
      `s:armstate`] S2N_CHB_SUITES_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_REPLICATE]; DISCH_TAC] THEN
    MP_TAC(SPECL [`p:int64`; `v:int16`; `REPLICATE 32 (word 0:byte)`;
      `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
      `APPEND (tls_extensions es) (hrest:byte list)`; `s:armstate`]
      S2N_CHRG_METHODS_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_REPLICATE]; DISCH_TAC] THEN
    MP_TAC(SPECL [`p:int64`; `v:int16`; `REPLICATE 32 (word 0:byte)`;
      `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`; `es:tls_exts`;
      `hrest:byte list`; `s:armstate`] S2N_CHB_EXT_BLOCK_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_REPLICATE]; DISCH_TAC] THEN
    SUBGOAL_THEN `40 + LENGTH(hsid:byte list) + 2 * LENGTH(hcs:int16 list) +
                  LENGTH(hcm:byte list) +
                  LENGTH(tls_list tls_extension (es:tls_exts)) <= n`
      ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if (try rhs(concl th) = `n:num` with Failure _ -> false)
        then MP_TAC th else NO_TAC) THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_VECTOR;
                  LENGTH_REPLICATE; tls_extensions;
                  S2N_CHB_LENGTH_LIST_U16] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[option_INJ] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `hcs:int16 list` S2N_CHB_LENGTH_LIST_U16) THEN
      SUBGOAL_THEN `2 EXP 16 - 2 = 65534` ASSUME_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[tls_bounded]) THEN
      DISCH_TAC THEN CONJ_TAC THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The view of the parsed hello (HVIEW): blobs and table entries             *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_HV_BLOB = prove
 (`!(b:int64) (data:int64) (n:num) (bl:byte list) (s:armstate).
     read (memory :> bytes64 b) s = data /\
     read (memory :> bytes32 (word_add b (word 8))) s = word n /\
     n < 2 EXP 32 /\
     read (memory :> bytelist(data,n)) s = bl
     ==> s2n_pch_blob_gcc13_O2 b (read memory s) = ((word n:int32),bl)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_pch_blob_gcc13_O2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  SUBGOAL_THEN `val(word n:int32) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let s2n_chrg_min_tm =
  `minimal j. j < LENGTH (es:tls_exts) /\
              MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2 /\
              s2n_extension_id_gcc13_O2(FST(EL j es)) = (k:num)`;;

let s2n_chrg_el_min =
  mk_comb(mk_comb(`EL:num->(int16#byte list)list->int16#byte list`,
                  s2n_chrg_min_tm),`es:tls_exts`);;

let S2N_CHRG_EXTENT_PRESENT = prove
 (`!(es:tls_exts) (k:num).
     (?j. j < LENGTH es /\
          MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2 /\
          s2n_extension_id_gcc13_O2(FST(EL j es)) = k)
     ==> ?j (t:int16) (d:byte list).
           j < LENGTH es /\ EL j es = (t,d) /\
           MEM t s2n_supported_extensions_gcc13_O2 /\
           s2n_extension_id_gcc13_O2 t = k /\
           S2N_CHV2_EXTENT (SOME es) k = (((word(LENGTH d):int32),d),t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[MINIMAL]) THEN
  MP_TAC(ISPEC s2n_chrg_el_min PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int16` (X_CHOOSE_THEN `d:byte list`
    ASSUME_TAC)) THEN
  EXISTS_TAC s2n_chrg_min_tm THEN EXISTS_TAC `t:int16` THEN
  EXISTS_TAC `d:byte list` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(fun th ->
      if (try fst(dest_const(rator(rator(concl th)))) = "MEM"
          with Failure _ -> false) then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[FST];
    FIRST_X_ASSUM(fun th ->
      if (try fst(dest_const(rator(lhs(concl th)))) =
              "s2n_extension_id_gcc13_O2"
          with Failure _ -> false) then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[FST];
    REWRITE_TAC[S2N_CHV2_EXTENT; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[FST; SND]]);;

let S2N_CHRG_ENT_ADDR = prove
 (`!(ch:int64) k. word_add ch (word(56 + 32 * k)) =
                  word_add (word_add ch (word 56)) (word(32 * k))`,
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]);;

let S2N_CHRG_TYP_ADDR = prove
 (`!(ch:int64) k. word_add ch (word(56 + (24 + 32 * k))) =
                  word_add (word_add (word_add ch (word 56))
                                     (word(32 * k))) (word 24)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The entry k of the table of a parsed hello as the view reads it           *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_HV_ENTRY = prove
 (`!(ch:int64) (base:int64) (es:tls_exts) (s:armstate) (k:num).
     k < 21 /\
     s2n_parsed_extensions_list_gcc13_O2 (word_add ch (word 56)) base es s /\
     read (memory :> bytelist(base,LENGTH(tls_list tls_extension es))) s =
       tls_list tls_extension es /\
     LENGTH(tls_list tls_extension es) < 2 EXP 32
     ==> (s2n_pch_blob_gcc13_O2 (word_add ch (word(56 + 32 * k)))
            (read memory s),
          read (bytes16(word_add ch (word(56 + (24 + 32 * k)))))
            (read memory s)) =
         S2N_CHV2_EXTENT (SOME es) k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?j. j < LENGTH (es:tls_exts) /\
      MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2 /\
      s2n_extension_id_gcc13_O2(FST(EL j es)) = (k:num)` THENL
   [FIRST_ASSUM(fun th ->
      if is_exists(concl th) then
        X_CHOOSE_THEN `j0:num` (X_CHOOSE_THEN `t:int16`
          (X_CHOOSE_THEN `d:byte list` STRIP_ASSUME_TAC))
          (MATCH_MP S2N_CHRG_EXTENT_PRESENT th)
      else NO_TAC) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      REWRITE_RULE[s2n_parsed_extensions_list_gcc13_O2] o
      check (fun th -> try fst(dest_const(repeat rator (concl th))) =
                           "s2n_parsed_extensions_list_gcc13_O2"
                       with Failure _ -> false)) THEN
    DISCH_THEN(MP_TAC o SPEC `j0:num`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[FST]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[FST; s2n_parsed_extension_gcc13_O2] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`base:int64`; `es:tls_exts`; `j0:num`; `t:int16`;
                  `d:byte list`; `s:armstate`] S2N_CHB_EXT_DATA_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`es:tls_exts`; `j0:num`; `t:int16`; `d:byte list`]
                 S2N_CHB_EXT_LENGTHS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`word_add ch (word(56 + 32 * k)):int64`;
      `word_add base (word(LENGTH(tls_list tls_extension
         (SUB_LIST(0,j0) (es:tls_exts))) + 4)):int64`;
      `LENGTH (d:byte list)`; `d:byte list`; `s:armstate`]
      S2N_CHRG_HV_BLOB) THEN
    REWRITE_TAC[S2N_CHRG_ENT_ADDR] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[PAIR_EQ; S2N_CHRG_ENT_ADDR; S2N_CHRG_TYP_ADDR;
                    GSYM READ_COMPONENT_COMPOSE];
    REWRITE_TAC[S2N_CHV2_EXTENT; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!j. j < LENGTH (es:tls_exts)
        ==> ~(s2n_extension_id_gcc13_O2(FST(EL j es)) = (k:num))`
      ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN DISCH_TAC THEN
      ASM_CASES_TAC `MEM (FST(EL j (es:tls_exts)))
                        s2n_supported_extensions_gcc13_O2` THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_neg(concl th) && is_exists(rand(concl th)))) THEN
        REWRITE_TAC[] THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`s2n_supported_extensions_gcc13_O2`;
                      `FST(EL j (es:tls_exts))`] S2N_CHB_INDEX_NOT_MEM) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `s2n_extension_id_gcc13_O2 (FST(EL j (es:tls_exts))) =
                     (k:num)` THEN
        REWRITE_TAC[s2n_extension_id_gcc13_O2;
                    s2n_supported_extensions_gcc13_O2; LENGTH] THEN
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[s2n_parsed_extensions_list_gcc13_O2] o
      check (fun th -> try fst(dest_const(repeat rator (concl th))) =
                           "s2n_parsed_extensions_list_gcc13_O2"
                       with Failure _ -> false)) THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MAP_EVERY (fun (lem,off) ->
        MP_TAC(SPECL [`word_add (word_add ch (word 56)) (word(32 * k)):int64`;
                      `32`; `0`; off; `s:armstate`] lem) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[th] THEN CONV_TAC NUM_REDUCE_CONV;
                        DISCH_TAC])
       [S2N_CHB_READ_BYTES64,`0`; S2N_CHB_READ_BYTES32,`8`;
        S2N_CHB_READ_BYTES16,`24`]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DIV_0; WORD_ADD_0; MULT_CLAUSES;
                                ADD_CLAUSES]) THEN
    MP_TAC(SPECL [`word_add ch (word(56 + 32 * k)):int64`; `word 0:int64`;
                  `0`; `[]:byte list`; `s:armstate`] S2N_CHRG_HV_BLOB) THEN
    REWRITE_TAC[S2N_CHRG_ENT_ADDR] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; num_of_bytelist;
                      READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
      CONV_TAC NUM_REDUCE_CONV;
      DISCH_TAC] THEN
    ASM_REWRITE_TAC[PAIR_EQ; S2N_CHRG_ENT_ADDR; S2N_CHRG_TYP_ADDR;
                    GSYM READ_COMPONENT_COMPOSE]]);;

(* ------------------------------------------------------------------------- *)
(* PL3: the view of the struct after the parse is that of the decoded hello  *)
(* ------------------------------------------------------------------------- *)

let s2n_chrg_blob_tac b data n bl =
  MP_TAC(SPECL [b; data; n; bl; `s:armstate`] S2N_CHRG_HV_BLOB) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           SUBGOAL_THEN `2 EXP 32 = 4294967296` ASSUME_TAC THENL
            [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN ASM_ARITH_TAC];
    DISCH_THEN ACCEPT_TAC];;

let s2n_chrg_hv_fixed =
  REWRITE_TAC[s2n_pch_version_gcc13_O2; GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[];;

let s2n_chrg_hv_rand =
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[];;

let s2n_chrg_hv_blobs =
  s2n_chrg_blob_tac `word_add (word_add conn (word 2752)) (word 784):int64`
    `word_add p (word 35):int64` `LENGTH (hsid:byte list)`
    `hsid:byte list`;;
let s2n_chrg_hv_blobs2 =
  s2n_chrg_blob_tac `word_add (word_add conn (word 2752)) (word 760):int64`
    `word_add p (word (37 + LENGTH (hsid:byte list))):int64`
    `2 * LENGTH (hcs:int16 list)` `tls_list tls_u16 (hcs:int16 list)`;;
let s2n_chrg_hv_blobs3 =
  s2n_chrg_blob_tac `word_add (word_add conn (word 2752)) (word 808):int64`
    `word_add p (word (38 + LENGTH (hsid:byte list) +
                       2 * LENGTH (hcs:int16 list))):int64`
    `LENGTH (hcm:byte list)` `hcm:byte list`;;

let S2N_CHRG_HVIEW = prove(S2N_CHRG_HVIEW_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `hes:tls_exts option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `es:tls_exts` SUBST_ALL_TAC)) THENL
   [(* no extensions *)
    MP_TAC(SPECL [`l:byte list`; `p:int64`; `hv:int16`; `hr:byte list`;
                  `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                  `NONE:tls_exts option`; `hrest:byte list`; `s:armstate`;
                  `val(word_sub (wc:int32) rc)`] S2N_CHRG_MSG_PARTS) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    UNDISCH_TAC `s2n_client_hello_fields_gcc13_O2
      (word_add conn (word 2752)) p
      (ClientHello hv hr hsid hcs hcm NONE) s` THEN
    REWRITE_TAC[s2n_client_hello_fields_gcc13_O2;
                s2n_client_hello_blob_gcc13_O2; option_DISTINCT;
                option_INJ] THEN STRIP_TAC THEN
    REWRITE_TAC[s2n_pch_view_gcc13_O2; S2N_CHV2_HVIEW; PAIR_EQ] THEN
    REPEAT CONJ_TAC THENL
     [s2n_chrg_hv_fixed; s2n_chrg_hv_rand; s2n_chrg_hv_blobs;
      s2n_chrg_hv_blobs2; s2n_chrg_hv_blobs3;
      ABS_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(SPECL [`word_add conn (word 2752):int64`;
        `word_add p (word (38 + LENGTH (hsid:byte list) +
                           2 * LENGTH (hcs:int16 list) +
                           LENGTH (hcm:byte list))):int64`;
        `[]:tls_exts`; `s:armstate`; `k:num`] S2N_CHRG_HV_ENTRY) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; READ_BYTELIST_EQ_BYTES;
                        num_of_bytelist; READ_COMPONENT_COMPOSE;
                        READ_BYTES_TRIVIAL] THEN
        CONV_TAC NUM_REDUCE_CONV;
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[S2N_CHV2_EXTENT; LENGTH; LT]];
    (* extensions es *)
    MP_TAC(SPECL [`l:byte list`; `p:int64`; `hv:int16`; `hr:byte list`;
                  `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                  `SOME(es:tls_exts)`; `hrest:byte list`; `s:armstate`;
                  `val(word_sub (wc:int32) rc)`] S2N_CHRG_MSG_PARTS) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th)
                            then MP_TAC(SPEC `es:tls_exts` th)
                            else NO_TAC) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `s2n_client_hello_fields_gcc13_O2
      (word_add conn (word 2752)) p
      (ClientHello hv hr hsid hcs hcm (SOME es)) s` THEN
    REWRITE_TAC[s2n_client_hello_fields_gcc13_O2;
                s2n_client_hello_blob_gcc13_O2; option_DISTINCT;
                option_INJ] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `es:tls_exts` o
                  check (fun th -> is_forall(concl th))) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[s2n_pch_view_gcc13_O2; S2N_CHV2_HVIEW; PAIR_EQ] THEN
    REPEAT CONJ_TAC THENL
     [s2n_chrg_hv_fixed; s2n_chrg_hv_rand; s2n_chrg_hv_blobs;
      s2n_chrg_hv_blobs2; s2n_chrg_hv_blobs3;
      ABS_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `val(word_sub (wc:int32) rc) < 2 EXP 32` ASSUME_TAC THENL
       [MP_TAC(ISPEC `word_sub (wc:int32) rc` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32]; ALL_TAC] THEN
      MP_TAC(SPECL [`word_add conn (word 2752):int64`;
        `word_add p (word (40 + LENGTH (hsid:byte list) +
                           2 * LENGTH (hcs:int16 list) +
                           LENGTH (hcm:byte list))):int64`;
        `es:tls_exts`; `s:armstate`; `k:num`] S2N_CHRG_HV_ENTRY) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
        DISCH_THEN ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* The start of the main proof: the prefix, the call of the parse, the       *)
(* exits.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* the start of the main proof: strip, init, snapshot, glue *)
let S2N_CHRG_START =
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_CHRG_EXPAND_COPIES2 THEN S2N_CHRG_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_CHRG_VALS THEN
  S2N_CHRG_UNGUARD THEN S2N_CHRG_SNAP0_TAC;;

(* G1: the message bytes are apart from the stack frame of the function      *)
let S2N_CHRG_G1 =
  SUBGOAL_THEN
   `nonoverlapping (word_add bdata (word(val(rc:int32))),
                    val(word_sub (wc:int32) rc))
                   (word_add (stackpointer:int64) (word 64),32)`
   ASSUME_TAC THENL
   [ASM_CASES_TAC `wc:int32 = rc` THENL
     [ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN
      MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[];
      S2N_CHRG_UNGUARD THEN
      MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s0:armstate`;
        `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
        `[word_add (stackpointer:int64) (word 64),32]`]
        S2N_CHRG_MSG_APART) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS; ALL]; ALL_TAC] THEN
      REWRITE_TAC[ALL] THEN SIMP_TAC[]];
    ALL_TAC];;

(* G3: the stored first hello (cdata,csize) is apart from the stack frame    *)
let S2N_CHRG_G3 =
  SUBGOAL_THEN
   `nonoverlapping (cdata:int64,val(csize:int32))
                   (word_add (stackpointer:int64) (word 64),32)`
   ASSUME_TAC THENL
   [ASM_CASES_TAC `cdata:int64 = word 0` THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `cdata:int64 = word 0`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN ASM_REWRITE_TAC[VAL_WORD_0];
      S2N_CHRG_UNGUARD THEN
      MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s0:armstate`;
        `cdata:int64`; `val(calloc:int32)`; `cdata:int64`; `val(csize:int32)`;
        `[word_add (stackpointer:int64) (word 64),32]`]
        S2N_CHRG_LIVE_APART) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[ALLPAIRS; ALL] THEN
        MATCH_MP_TAC S2N_ERGA_CONTAINED_SAME THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ALL] THEN SIMP_TAC[]]];
    ALL_TAC];;

(* G2: the view facts of the stored hello (pre of the parse in the case of a *)
(* HelloRetryRequest) as a state-free fact about any state with the same     *)
(* bytes in the struct and in the stored message; with the two numbers as    *)
(* facts to carry through the steps                                          *)
let S2N_CHRG_G2 =
  ABBREV_TAC `y0 = read (bytes(word_add (conn:int64) (word 2752),840))
                       (read memory (s0:armstate))` THEN
  ABBREV_TAC `y1 = read (bytes(cdata:int64,val(csize:int32)))
                       (read memory (s0:armstate))` THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word 2752),840))
                     (s0:armstate) = y0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(cdata:int64,val(csize:int32)))
                     (s0:armstate) = y1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:armstate.
      read (memory :> bytes(word_add (conn:int64) (word 2752),840)) s = y0 /\
      read (memory :> bytes(cdata:int64,val(csize:int32))) s = y1
      ==> (s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0 htype0
           ==> s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
                (read memory s) = (lv0,r0,sid0,cs0,cm0,e0) /\
               s2n_pch_in_gcc13_O2 (word_add conn (word 2752)) cdata
                (val csize) (read memory s))`
   ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`word_add (conn:int64) (word 2752)`; `cdata:int64`;
      `val(csize:int32)`; `read memory (s0:armstate):int64->byte`;
      `read memory (s:armstate):int64->byte`;
      `((lv0:byte),(r0:byte list),(sid0:int32#byte list),
        (cs0:int32#byte list),(cm0:int32#byte list),
        (e0:num->(int32#byte list)#int16))`;
      `s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0 htype0`]
      S2N_CHRG_VIEW_GLUE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `y0:num` &&
    can (find_term (fun t -> t = `read memory (s0:armstate)`)) (concl th)))
      THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `y1:num` &&
    can (find_term (fun t -> t = `read memory (s0:armstate)`)) (concl th)));;

(* the prefix: steps 1 to 8 (up to the bl of the parse)                      *)
let S2N_CHRG_PREFIX =
  ARM_STEPS_TAC S2N_CHRG_EX (1--4) THEN
  S2N_CHRG_PC_SIMP3 (S2N_CHRG_BITS @ [ASSUME `~bit 2 (fle:byte)`]) THEN
  ARM_STEPS_TAC S2N_CHRG_EX (5--7) THEN
  S2N_CHRG_PC_SIMP3 (S2N_CHRG_BITS @ [ASSUME `~bit 4 (fle:byte)`]) THEN
  ARM_STEPS_TAC S2N_CHRG_EX [8];;

(* the instance of the state-free fact G2 at the call state                  *)
let S2N_CHRG_G2_AT sv =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Const("!",_),Abs(m,_)) when type_of m = `:armstate` &&
        can (find_term (fun t -> t = `s2n_pch_view_gcc13_O2`)) (concl th) ->
        MP_TAC(SPEC sv th)
    | _ -> NO_TAC) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC];;

(* G4: the window of the parse is apart from the pieces that the function    *)
(* keeps across the call (the callee's statement does not list them)         *)
let S2N_CHRG_G4 =
  MAP_EVERY (fun x ->
    let tm = subst [x,`X:int64#num`]
      `nonoverlapping (word_add (word_sub (stackpointer:int64)
                                   (word (sk + 1296))) (word 64),sk + 1296)
                      (X:int64#num)` in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_CHRG_WIN_APART THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC])
   [`(ka:int64,kl:num)`; `(xa:int64,xl:num)`; `(word 0:int64,4096)`];;

(* G5: the bytes of the connection that the parse keeps, from the whole      *)
(* region, as facts about parts of it that the simulation carries            *)
let S2N_CHRG_G5 =
  MAP_EVERY (fun (k,l) ->
    MP_TAC(ISPECL [`conn:int64`; `4280`; `c0e:num`;
                   mk_small_numeral k; mk_small_numeral l; `s0:armstate`]
                  S2N_ERGA_READ_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th)))
   [0,128; 162,1734; 1900,852; 3592,688];;

(* the page 0 as a piece: a number and its contents at s0                    *)
let S2N_CHRG_G6 =
  SUBGOAL_THEN `?v0. read (memory :> bytes(word 0:int64,4096)) s0 = v0`
    (X_CHOOSE_TAC `v0:num`) THENL [MESON_TAC[]; ALL_TAC];;

(* the error path after the parse (the cases with the result -1): the     *)
(* steps of the exit and the final state                                  *)
let S2N_CHRG_ERR_STEPS =
  ARM_STEPS_TAC S2N_CHRG_EX [10] THEN
  ARM_STEPS_TAC S2N_CHRG_EX (11--15) THEN
  W(fun (asl,w) -> S2N_CHRG_FINAL_TAC (rand w));;

(* the closing of the exits with the result -1 after the parse: the heap is  *)
(* h2 with the blocks of the snapshot, whose live blocks contain those of    *)
(* blocks                                                                    *)
let S2N_CHRG_BLOCKS_FACT =
  FIRST_X_ASSUM(fun th ->
    if (try is_forall(concl th) &&
         can (find_term (fun t -> t = `FST:int64#num->int64`)) (concl th) &&
         can (find_term (fun t -> t = `cdata:int64`)) (concl th)
        with _ -> false)
    then ASSUME_TAC(MATCH_MP S2N_CHRG_MEMF th) else NO_TAC);;

let S2N_CHRG_HEAP_MEM =
  X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[MEM] THEN
  FIRST [(FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num` o check (fun th ->
            try is_forall(concl th) &&
                (lhand(snd(dest_forall(concl th)))) = `MEM (b:int64#num)
                  blocks`
            with _ -> false)) THEN ASM_REWRITE_TAC[] THEN NO_TAC);
         (DISJ2_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num` o check (fun th ->
            try is_forall(concl th) &&
                (lhand(snd(dest_forall(concl th)))) = `MEM (b:int64#num)
                  blocks`
            with _ -> false)) THEN ASM_REWRITE_TAC[] THEN NO_TAC)];;

let S2N_CHRG_ERR_CLOSE =
  S2N_CHRG_BLOCKS_FACT THEN
  CONJ_TAC THENL [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISJ1_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (EXISTS_TAC `h2:H` THEN CONJ_TAC THENL
           [ASM_REWRITE_TAC[]; S2N_CHRG_HEAP_MEM]);
         (MATCH_MP_TAC S2N_CHRG_KEPT_OF THEN
          EXISTS_TAC `FILTER (\(q:int64,n:num). ~(q = (cdata:int64)))
            ((live:H->(int64#num)list) (h:H))` THEN
          CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC])];;


(* the success of the parse: the decoded hello, the instance of the         *)
(* hello implication, the relation PARSED for the contents c1 of the         *)
(* connection at the state s9, and the view of the retry comparison          *)
let s2n_chrg_hello_t =
  `ClientHello (hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
               (hcm:byte list) (hes:tls_exts option)`;;

let S2N_CHRG_SUCC_HELLO =
  STRIP_ASSUME_TAC(MP (SPEC `l:byte list` S2N_CHRG_DECODED)
    (ASSUME `~(s2n_get_client_hello_gcc13_O2 l = NONE)`)) THEN
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Const("!",_),Abs(v,_)) when v = `hv:int16` &&
        can (find_term (fun t -> t = `S2N_CHV2_EXTD`)) (concl th) ->
        STRIP_ASSUME_TAC(MP (SPECL [`hv:int16`; `hr:byte list`;
          `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
          `hes:tls_exts option`; `hrest:byte list`] th)
          (ASSUME `s2n_get_client_hello_gcc13_O2 l =
                   SOME(ClientHello (hv:int16) (hr:byte list) (hsid:byte list)
                        (hcs:int16 list) (hcm:byte list)
                        (hes:tls_exts option),(hrest:byte list))`))
    | _ -> NO_TAC);;

let s2n_chrg_hrr_t = `s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0 htype0`;;

let S2N_CHRG_SUCC_PARSED =
  (* the fields and the connection facts of the post for the decoded hello *)
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Const("!",_),Abs(v,_)) when v = `h:tls_client_hello` &&
        can (find_term (fun t -> t = `s2n_pch_conn_gcc13_O2`)) (concl th) ->
        STRIP_ASSUME_TAC(MP (SPECL [`ClientHello (hv:int16) (hr:byte list)
          (hsid:byte list) (hcs:int16 list) (hcm:byte list)
          (hes:tls_exts option)`; `hrest:byte list`] th)
          (ASSUME `s2n_get_client_hello_gcc13_O2 l =
                   SOME(ClientHello (hv:int16) (hr:byte list) (hsid:byte list)
                        (hcs:int16 list) (hcm:byte list)
                        (hes:tls_exts option),(hrest:byte list))`))
    | _ -> NO_TAC) THEN
  ABBREV_TAC `c1 = read (memory :> bytes(conn:int64,4280)) (s9:armstate)` THEN
  SUBGOAL_THEN `(c1:num) < 2 EXP (8 * 4280)` ASSUME_TAC THENL
   [EXPAND_TAC "c1" THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND];
    ALL_TAC] THEN
  MAP_EVERY (fun (k,l) ->
    SUBGOAL_THEN
      (mk_eq(list_mk_comb(`s2n_elp_bytes_gcc13_O2`,
               [`c1:num`; mk_small_numeral k; mk_small_numeral l]),
             list_mk_comb(`s2n_elp_bytes_gcc13_O2`,
               [`c0e:num`; mk_small_numeral k; mk_small_numeral l])))
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [`conn:int64`; `4280`; `c1:num`; mk_small_numeral k;
                     mk_small_numeral l; `s9:armstate`] S2N_ERGA_READ_BYTES)
                       THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                      ALL_TAC] THEN
      REWRITE_TAC[WORD_ADD_0] THEN
      FIRST_ASSUM(fun th ->
        if (try lhand(concl th) = list_mk_comb(`read:(armstate,num)component->
              armstate->num`,[mk_comb(mk_comb(`(:>):(armstate,int64->byte)
              component->(int64->byte,num)component->(armstate,num)component`,
              `memory:(armstate,int64->byte)component`),
              mk_comb(`bytes:int64#num->(int64->byte,num)component`,
                mk_pair((if k = 0 then `conn:int64`
                         else mk_comb(mk_comb(`word_add:int64->int64->int64`,
                              `conn:int64`),mk_comb(`word:num->int64`,
                              mk_small_numeral k))), mk_small_numeral l)));
              `s9:armstate`])
         with _ -> false)
        then DISCH_THEN(fun th2 -> MP_TAC(TRANS (SYM th2) th)) else NO_TAC)
          THEN
      REWRITE_TAC[];
      ALL_TAC])
   [0,128; 162,1734; 1900,852; 3592,688];;

let s2n_chrg_fp_t =
  `(if s2n_pch_hrr_gcc13_O2 (actual0:byte) (mode:int32) (cv0:byte) (sv0:byte)
        (htype0:int32) then word 0 else (fle:byte)):byte`;;

let S2N_CHRG_SUCC_PARSED2 =
  MP_TAC(SPECL [`conn:int64`; `p:int64`; `wc:int32`; `rc:int32`; `c0e:num`;
                `c1:num`; s2n_chrg_fp_t; `hv:int16`; `hr:byte list`;
                `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                `hes:tls_exts option`; `hrest:byte list`; `l:byte list`;
                `s9:armstate`] S2N_CHRG_PARSED_OF_PARSE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `p:int64`; `wc:int32`; `rc:int32`;
                `hv:int16`; `hr:byte list`;
                `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                `hes:tls_exts option`; `hrest:byte list`; `l:byte list`;
                `s9:armstate`] S2N_CHRG_HVIEW) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* facts about parts of the connection before the writes of the flags byte:  *)
(* the parts below and above the byte; the fields of the parse as reads      *)
let S2N_CHRG_SUCC_PARTS =
  MAP_EVERY (fun (k,l) ->
    MP_TAC(ISPECL [`conn:int64`; `4280`; `c1:num`; mk_small_numeral k;
                   mk_small_numeral l; `s9:armstate`] S2N_ERGA_READ_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th)))
   [0,3586; 3587,693] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_pch_conn_gcc13_O2]);;

let S2N_CHRG_SPLIT_PCHCONN =
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && vfree_in `s9:armstate` (concl th) &&
       can (find_term (fun t -> t = `word 161:int64`)) (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC);;

(* the case of the HelloRetryRequest handshake: the flags byte after the     *)
(* parse is 0                                                                *)
let S2N_CHRG_FLAGS_FACT_TAC case_tm =
  FIRST_X_ASSUM(fun th ->
    if (try lhand(concl th) = `read (memory :> bytes8 (word_add (conn:int64)
        (word 3586))) (s9:armstate)` with _ -> false)
    then ASSUME_TAC(REWRITE_RULE[ASSUME case_tm; COND_CLAUSES] th) else
      NO_TAC);;

let s2n_chrg_retry_c =
  `~s2n_pch_hrr_gcc13_O2 (actual0:byte) (mode:int32) (cv0:byte) (sv0:byte)
    (htype0:int32) \/ s2n_pch_retry_ok_gcc13_O2 (bit 0 (uint:byte) \/ bit 0
    (vint:byte)) ((lv0:byte),(r0:byte list),(sid0:int32#byte
    list),(cs0:int32#byte list),(cm0:int32#byte list),(e0:num->(int32#byte
    list)#int16)) (s2n_pch_view_gcc13_O2 (word_add (conn:int64) (word 2752))
    (read memory (s9:armstate)))`;;

let S2N_CHRG_SUCC_X0 =
  FIRST_X_ASSUM(fun th -> if is_cond(concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME s2n_chrg_retry_c; COND_CLAUSES] th)
    else NO_TAC);;

(* the call of s2n_handshake_type_check_tls13_flag(conn,16) at 0x528c8: the  *)
(* steps 16 to 19 (or 17 to 19) and the call; n is the number of the step    *)
(* of the bl                                                                 *)
let s2n_chrg_check_thm =
  S2N_HANDSHAKE_TYPE_CHECK_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_chrg_cv_new =
  `(if val(s2n_pch_version_gcc13_O2 (hv:int16)) <= 33
    then s2n_pch_version_gcc13_O2 hv else word 33):byte`;;

let s2n_chrg_check_il =
 [`conn:int64`; `word 16:int32`; `actual0:byte`; `mode:int32`;
  s2n_chrg_cv_new; `sv0:byte`; `htype0:int32`; `pc:num`; `read X30 s:int64`;
  `read SP s:int64`];;

let S2N_CHRG_CHECK_CALL nbl =
  let sv = mk_var("s"^string_of_int nbl,`:armstate`) in
  SUBGOAL_THEN (subst [sv,`s0:armstate`]
    `read W1 s0 = (word 16:int32)`) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 16 (word_add (stackpointer:int64) (word 64))`
    ASSUME_TAC THENL
   [CONV_TAC NORMALIZE_ALIGNED_WORD_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_CHRG_EX,
    s2n_chrg_check_thm) s2n_chrg_check_il (nbl + 1);;

(* the result of the check, in terms of the HelloRetryRequest test           *)
let S2N_CHRG_CHECK_X0 sv =
  let l = mk_comb(`read X0:armstate->int64`,sv) in
  MP_TAC(SPECL [`actual0:byte`; `mode:int32`; `cv0:byte`; s2n_chrg_cv_new;
                `sv0:byte`; `htype0:int32`] S2N_CHRG_CHECK_RESULT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun lem ->
      FIRST_X_ASSUM(fun th ->
        if (try lhand(concl th) = l with _ -> false)
        then ASSUME_TAC(REWRITE_RULE[lem] th) else NO_TAC))];;

(* G7: the new block of the message (the stored ClientHello of the retry    *)
(* is freed) is apart from the frames of the later steps and calls           *)
let s2n_chrg_l7 =
  `[word 0:int64,4096; word pc,libs2n_size;
    word(pc + libs2n_data),libs2n_data_size; ea:int64,el:num;
    xa:int64,xl:num; tlsb:int64,libs2n_tls_size; ka:int64,kl:num;
    word_sub (stackpointer:int64) (word 65760),65760;
    conn:int64,s2n_connection_size; stackpointer:int64,64;
    word_add (stackpointer:int64) (word 64),32]`;;

let S2N_CHRG_G7 =
  SUBGOAL_THEN
   (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
     `nonoverlapping (p:int64,val(word_sub (wc:int32) rc))`),s2n_chrg_l7))
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `h2:H`; `s9:armstate`;
      `p:int64`; `val(word_sub (wc:int32) rc)`; `p:int64`;
      `val(word_sub (wc:int32) rc)`; s2n_chrg_l7] S2N_CHRG_LIVE_APART) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[MEM];
        REWRITE_TAC[CONTAINED_REFL];
        ASM_REWRITE_TAC[ALLPAIRS; ALL]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;


(* the three cases after the parse                                           *)
let s2n_chrg_nhrr_t = `~s2n_pch_hrr_gcc13_O2 (actual0:byte) (mode:int32)
  (cv0:byte) (sv0:byte) (htype0:int32)`;;

(* H: a HelloRetryRequest: the flags byte after the parse is 0, the check    *)
(* says yes *)
let S2N_CHRG_CASE_H =
  S2N_CHRG_FLAGS_FACT_TAC s2n_chrg_hrr_t THEN
  ARM_STEPS_TAC S2N_CHRG_EX (10--19) THEN
  S2N_CHRG_CHECK_CALL 19 THEN
  S2N_CHRG_CHECK_X0 `s20:armstate` THEN
  ARM_STEPS_TAC S2N_CHRG_EX [21];;


(* the contents of the stored message block as a number (the bytelist fact   *)
(* is dropped by the steps), and the facts of the path that are pure         *)
let s2n_chrg_pbytelist_l =
  `read (memory :> bytelist(p:int64,val(word_sub (wc:int32) rc)))
    (s9:armstate)`;;

let S2N_CHRG_SUCC_PBYTES =
  FIRST_ASSUM(fun th ->
    if (try lhand(concl th) = s2n_chrg_pbytelist_l with Failure _ -> false)
    then STRIP_ASSUME_TAC(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th)
    else NO_TAC);;

(* ~(wc = rc) and ~(p = word 0) from the negation of the test of the exit    *)
let S2N_CHRG_SUCC_NEQ =
  FIRST_ASSUM(fun th ->
    if (try concl th = `~((wc:int32) = rc \/ (p:int64) = word 0)`
        with Failure _ -> false)
    then STRIP_ASSUME_TAC(REWRITE_RULE[DE_MORGAN_THM] th) else NO_TAC);;

(* the retry comparison for the decoded hello, as an implication             *)
let s2n_chrg_view_eq_lhs =
  `s2n_pch_view_gcc13_O2 (word_add (conn:int64) (word 2752))
     (read memory (s9:armstate))`;;

let S2N_CHRG_IMP_DISJ = TAUT `!a b. (a ==> b) <=> (~a \/ b)`;;

let S2N_CHRG_SUCC_RETRY =
  FIRST_ASSUM(fun hv ->
  if not (try lhs(concl hv) = s2n_chrg_view_eq_lhs with Failure _ -> false)
  then NO_TAC else
  FIRST_ASSUM(fun rc_th ->
    if not (concl rc_th = s2n_chrg_retry_c) then NO_TAC else
    let th = REWRITE_RULE[hv; GSYM S2N_CHRG_IMP_DISJ] rc_th in
    ASSUME_TAC th));;

(* the stored message block is apart from the byte of the flags: the        *)
(* simulation needs the fact for the pair, to keep the contents of the block *)
let S2N_CHRG_P_BYTE_APART = prove
 (`!(conn:int64) (p:int64) n.
     val conn + 4280 <= 2 EXP 64 /\ nonoverlapping (p,n) (conn,4280)
     ==> nonoverlapping (p,n) (word_add conn (word 3586),1)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(conn:int64,4280)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ALLOC_IB_CONTAINED_BYTE;
                WORD_RULE `word_sub (word_add (x:int64) y) x = y`;
                VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[]]);;

let s2n_chrg_g7_c =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
     `nonoverlapping (p:int64,val(word_sub (wc:int32) rc))`),s2n_chrg_l7);;

let S2N_CHRG_SUCC_PNONOV =
  FIRST_ASSUM(fun g7 ->
    if concl g7 = s2n_chrg_g7_c then
      MP_TAC(SPECL [`conn:int64`; `p:int64`; `val(word_sub (wc:int32) rc)`]
               S2N_CHRG_P_BYTE_APART) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MP_TAC(REWRITE_RULE[ALL] g7) THEN SIMP_TAC[]];
        DISCH_TAC]
    else NO_TAC);;

(* the windows of the callees of the stack below the saved registers are     *)
(* apart from the stored message block, in the forms of the simulation       *)
let S2N_CHRG_SUCC_WNONOV =
  SUBGOAL_THEN `nonoverlapping (p:int64,val(word_sub (wc:int32) rc))
                               (stackpointer:int64,64)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun g7 ->
      if concl g7 = s2n_chrg_g7_c then
        MP_TAC(REWRITE_RULE[ALL] g7) THEN SIMP_TAC[]
      else NO_TAC);
    ALL_TAC] THEN
  MAP_EVERY (fun w ->
    SUBGOAL_THEN (mk_comb(`nonoverlapping (p:int64,val(word_sub (wc:int32)
      rc))`,w))
      ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC])
   [`(word_add (stackpointer:int64) (word 32),32)`;
    `(word_sub (word_add (stackpointer:int64) (word 64)) (word 32),32)`;
    `(word_add (word_sub (stackpointer:int64) (word 32)) (word 64),32)`];;

(* the byte 162 of the entry contents, as the pre gives it *)
let S2N_CHRG_BYTE162 = prove
 (`!(conn:int64) (c0e:num) (sv0:byte) (s:armstate).
     read (memory :> bytes(conn,4280)) s = c0e /\
     read (memory :> bytes8(word_add conn (word 162))) s = sv0
     ==> word(s2n_elp_bytes_gcc13_O2 c0e 162 1) = sv0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`; `c0e:num`; `162`; `1`; `s:armstate`]
         S2N_ERGA_READ_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
    THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try lhand(concl th) = `read (memory :> bytes8(word_add (conn:int64) (word
      162))) (s:armstate)`
    with Failure _ -> false)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_CHRG_PV_READN] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try lhand(concl th) = `read (memory :> bytes(word_add (conn:int64) (word
      162),1)) (s:armstate)`
    with Failure _ -> false)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The statement of the tail T_proc (from the label 0x52980).                *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The statement of the tail T_proc (from the label 0x52980, the call of     *)
(* s2n_process_client_hello and the epilogue), built from the statement.     *)
(* ========================================================================= *)

let s2n_chrg_s = `s:armstate`;;

let s2n_chrg_new_vars =
  [`hv:int16`; `hr:byte list`; `hsid:byte list`; `hcs:int16 list`;
   `hcm:byte list`; `hes:tls_exts option`; `hrest:byte list`;
   `c0:num`; `cci:num`; `ccx:num`; `pt:num`; `v0:num`];;

let s2n_chrg_tvars = s2n_chrg_c_vars @ s2n_chrg_new_vars;;

(* the hello implication of the antecedent and its parts *)
let s2n_chrg_ant_main = butlast s2n_chrg_c_ant_conjs;;
let s2n_chrg_hello_imp = last s2n_chrg_c_ant_conjs;;
let s2n_chrg_hvars = fst(strip_forall s2n_chrg_hello_imp);;
let s2n_chrg_hello_th =
  let th = SPECL (map (fun v -> find (fun w -> fst(dest_var w) = fst(dest_var
    v))
                  s2n_chrg_new_vars) s2n_chrg_hvars)
             (ASSUME s2n_chrg_hello_imp) in
  th;;
let s2n_chrg_hello_g = lhand(concl s2n_chrg_hello_th);;
let s2n_chrg_hello_h = rand(concl s2n_chrg_hello_th);;
let s2n_chrg_h_conjs = conjuncts s2n_chrg_hello_h;;
let s2n_chrg_h_first = butlast s2n_chrg_h_conjs;;
let s2n_chrg_c0_imp = last s2n_chrg_h_conjs;;
(* !c0. PARSED ==> (!cci ccx pt. E ==> K) at the variables c0 cci ccx pt *)
let s2n_chrg_parsed_th =
  SPEC `c0:num` (ASSUME s2n_chrg_c0_imp);;
let s2n_chrg_parsed_tm = lhand(concl s2n_chrg_parsed_th);;
let s2n_chrg_ek_th =
  SPECL [`cci:num`; `ccx:num`; `pt:num`] (ASSUME (rand(concl
    s2n_chrg_parsed_th)));;
let s2n_chrg_e_conjs = conjuncts (lhand(concl s2n_chrg_ek_th));;
let s2n_chrg_k_conjs = conjuncts (rand(concl s2n_chrg_ek_th));;

(* the atoms of the precondition of the process that the pre of the function *)
(* has too, and the table of the extension types of the function's pre       *)
let s2n_chrg_pg_pre_conjs =
  let pg_stmt =
    S2N_PROCESS_CLIENT_HELLO_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let (_,pg_body) = strip_forall pg_stmt in
  let (_,pg_ens) = dest_imp pg_body in
  match strip_comb pg_ens with
    (_,[_;p;_;_]) -> conjuncts (snd(dest_abs p)) | _ -> failwith "pg";;

let s2n_chrg_heap_atom =
  mk_comb(mk_comb(s2n_chrg_c_var "heap_repr",s2n_chrg_c_var "h"),s2n_chrg_s);;

let s2n_chrg_atoms87 =
  filter (fun t -> exists (aconv t) s2n_chrg_c_pre_conjs && not (aconv t
    s2n_chrg_heap_atom))
         s2n_chrg_pg_pre_conjs;;

let s2n_chrg_table6 =
  find (fun t -> is_forall t && s2n_chrg_has_str (string_of_term t) "tys j" &&
                 not (exists (aconv t) s2n_chrg_pg_pre_conjs))
                   s2n_chrg_c_pre_conjs;;

(* the atoms that the pieces of the memory determine: not the registers,     *)
(* not the fields of the connection (its contents are in the precondition)   *)
(* and not the pieces themselves                                             *)
let s2n_chrg_has_const nm t =
  can (find_term (fun u -> is_const u && fst(dest_const u) = nm)) t;;
let s2n_chrg_has_var nm t =
  can (find_term (fun u -> is_var u && fst(dest_var u) = nm)) t;;
let s2n_chrg_is_reg t =
  exists (fun nm -> s2n_chrg_has_const nm t)
    ["PC"; "SP"; "X0"; "X19"; "X20"; "X29"; "X30"; "aligned_bytes_loaded"];;

let s2n_chrg_pieces_fwd = ref ([] : term list);;

let s2n_chrg_atoms_g0 =
  filter (fun t -> not (s2n_chrg_is_reg t) && not (s2n_chrg_has_var "conn" t))
    (s2n_chrg_atoms87 @ [s2n_chrg_table6]);;

(* the pieces of the memory that the callees keep *)
let s2n_chrg_pieces =
 [`aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`;
  `read (memory :> bytes(word 0:int64,4096)) s = (v0:num)`;
  `read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
    (dv:num)`;
  `read (memory :> bytes(ea:int64,el:num)) s = (ev:num)`;
  `read (memory :> bytes(xa:int64,xl:num)) s = (xv:num)`;
  `read (memory :> bytes(ka:int64,kl:num)) s = (m:num)`;
  `ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
       (blocks:(int64#num)list)`];;

let s2n_chrg_atoms_g =
  filter (fun t -> not (exists (aconv t) s2n_chrg_pieces)) s2n_chrg_atoms_g0;;

let s2n_chrg_g_atoms =
  mk_forall(s2n_chrg_s, mk_imp(list_mk_conj s2n_chrg_pieces, list_mk_conj
    s2n_chrg_atoms_g));;

(* the facts of the path that the tail needs: the block was allocated (the   *)
(* message is not empty, the pointer is not NULL), and the comparison of     *)
(* the two hellos of a retry for the decoded hello                           *)
let s2n_chrg_retry_imp =
  `s2n_pch_hrr_gcc13_O2 (actual0:byte) (mode:int32) (cv0:byte) (sv0:byte)
      (htype0:int32)
   ==> s2n_pch_retry_ok_gcc13_O2 (bit 0 (uint:byte) \/ bit 0 (vint:byte))
        ((lv0:byte),(r0:byte list),(sid0:int32#byte list),(cs0:int32#byte
          list),
         (cm0:int32#byte list),(e0:num->(int32#byte list)#int16))
        (S2N_CHV2_HVIEW (ClientHello (hv:int16) (hr:byte list)
           (hsid:byte list) (hcs:int16 list) (hcm:byte list)
           (hes:tls_exts option)))`;;

let s2n_chrg_path_facts =
  [`~((wc:int32) = rc)`; `~((p:int64) = word 0)`; s2n_chrg_retry_imp;
   `word(s2n_elp_bytes_gcc13_O2 (c0e:num) 162 1) = (sv0:byte)`;
   `(live:H->(int64#num)list) (h2:H) =
    CONS (p:int64,val(word_sub (wc:int32) rc))
         (FILTER (\(q:int64,n:num). ~(q = (cdata:int64))) (live (h:H)))`];;

let s2n_chrg_tproc_ant =
  s2n_chrg_ant_main @ [s2n_chrg_hello_g] @ s2n_chrg_path_facts @
  s2n_chrg_h_first @
  [s2n_chrg_parsed_tm] @ s2n_chrg_e_conjs @ s2n_chrg_k_conjs @
    [s2n_chrg_g_atoms];;

let s2n_chrg_tproc_pre =
  let regs =
   [`read PC s = word(pc + 338304)`;
    `read SP s = word_add (stackpointer:int64) (word 64)`;
    `read X19 s = (conn:int64)`; `read X20 s = (x20_init:int64)`;
    `read X29 s = word_add (stackpointer:int64) (word 64)`;
    `read (memory :> bytes64 (word_add (stackpointer:int64) (word 64))) s =
     (x29_init:int64)`;
    `read (memory :> bytes64 (word_add (stackpointer:int64) (word 72))) s =
     (returnaddress:int64)`;
    `read (memory :> bytes64 (word_add (stackpointer:int64) (word 80))) s =
     (x19_init:int64)`;
    `read (memory :> bytes(conn:int64,4280)) s = (c0:num)`;
    mk_comb(mk_comb(s2n_chrg_c_var "heap_repr2",s2n_chrg_c_var
      "h2"),s2n_chrg_s);
    `read (memory :> bytelist(p:int64,val(word_sub (wc:int32) rc))) s =
     S2N_CHV2_ERASED (l:byte list)`] in
  mk_abs(s2n_chrg_s, list_mk_conj (s2n_chrg_pieces @ regs));;

let s2n_chrg_tproc_stmt =
  let (ens,[arm;_;post;frame]) = strip_comb s2n_chrg_c_ens in
  let ens' = list_mk_comb(ens,[arm; s2n_chrg_tproc_pre; s2n_chrg_c_post;
    s2n_chrg_c_frame]) in
  list_mk_forall(s2n_chrg_tvars, mk_imp(list_mk_conj s2n_chrg_tproc_ant,
    ens'));;

(* the values of the connection's contents at the label *)
let s2n_chrg_c0_val = `s2n_elp_put_gcc13_O2 (c1:num) 3586 1 (val (fl8:byte))`;;
let s2n_chrg_cci_val = vsubst [s2n_chrg_c0_val,`c0:num`] (rand(el 0
  s2n_chrg_e_conjs));;
let s2n_chrg_ccx_val = vsubst [s2n_chrg_cci_val,`cci:num`] (rand(el 1
  s2n_chrg_e_conjs));;
let s2n_chrg_pt_val = vsubst [s2n_chrg_ccx_val,`ccx:num`] (rand(el 2
  s2n_chrg_e_conjs));;

let s2n_chrg_tproc_vals =
  map (fun v -> match fst(dest_var v) with
      "c0" -> s2n_chrg_c0_val | "cci" -> s2n_chrg_cci_val
    | "ccx" -> s2n_chrg_ccx_val | "pt" -> s2n_chrg_pt_val | _ -> v)
    s2n_chrg_tvars;;


(* ------------------------------------------------------------------------- *)
(* The junction: facts at the label.                                         *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The junction at the label 0x52980 and the application of the tail T_proc  *)
(* ========================================================================= *)

(* the end of the proof from the theorem of the tail: eventually for the *)
(* frame since the label, and the frame since the entry; the postcondition   *)
(* of the goal is that of the tail rewritten by the equations of the context *)
let S2N_CHRG_TAIL_LEMMA = prove
 (`!(step:A->A->bool) (QA:A->bool) (QB:A->bool) (FR:A->A->bool) s0 s1.
     (!x y z. FR x y /\ FR y z ==> FR x z) /\ FR s0 s1 /\
     (!s'. QA s' ==> QB s') /\
     eventually step (\s'. QA s' /\ FR s1 s') s1
     ==> eventually step (\s'. QB s' /\ FR s0 s') s1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`step:A->A->bool`;
                 `\s':A. (QA:A->bool) s' /\ (FR:A->A->bool) s1 s'`;
                 `\s':A. (QB:A->bool) s' /\ (FR:A->A->bool) s0 s'`]
         EVENTUALLY_MONO) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISCH_THEN(MP_TAC o SPEC `s1:A`) THEN ASM_REWRITE_TAC[]]);;

let S2N_CHRG_IMP_REFL = TAUT `!p. (p ==> p) <=> T`;;

(* transitivity of an idempotent frame *)
let S2N_CHRG_FRAME_TRANS = prove
 (`!(FR:A->A->bool). (FR ,, FR = FR) ==> (!x y z. FR x y /\ FR y z ==> FR x
   z)`,
  REWRITE_TAC[FUN_EQ_THM; seq] THEN MESON_TAC[]);;

(* the facts about the connection and the instances of the hello implication *)
(* at the label                                                              *)
let s2n_chrg_fl8_t = `fl8:byte`;;

let S2N_CHRG_BYTE1 = prove
 (`!(a:int64) (s:armstate) (b:byte).
     read (memory :> bytes8 a) s = b
     ==> read (memory :> bytes(a,1)) s = val b`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_CHRG_PV_READN; VAL_WORD;
              DIMINDEX_8] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`a:int64`; `1`; `read memory (s:armstate)`] READ_BYTES_BOUND)
    THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHRG_SPLICE_3586 = prove
 (`!(c:num) (a:int64) (s:armstate) (v:num).
     c < 2 EXP (8 * 4280) /\ v < 2 EXP 8 /\
     read (memory :> bytes(a,3586)) s = s2n_elp_bytes_gcc13_O2 c 0 3586 /\
     read (memory :> bytes(word_add a (word 3586),1)) s = v /\
     read (memory :> bytes(word_add a (word 3587),693)) s =
       s2n_elp_bytes_gcc13_O2 c 3587 693
     ==> read (memory :> bytes(a,4280)) s = s2n_elp_put_gcc13_O2 c 3586 1 v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `4280`; `c:num`; `3586`; `1`; `v:num`;
                `s:armstate`] S2N_ERGA_SPLICE) THEN
  REWRITE_TAC[ARITH_RULE `3586 + 1 = 3587`; ARITH_RULE `4280 - 3587 = 693`;
              ARITH_RULE `8 * 1 = 8`; ARITH_RULE `3586 + 1 <= 4280`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The junction                                                              *)
(* ------------------------------------------------------------------------- *)


let s2n_chrg_mem_s sv tm = subst [sv,`s0:armstate`] tm;;

(* the byte 3586 of the connection at sv is fl8 (the equation tac proves the *)
(* value of the engine equal to fl8)                                         *)
let S2N_CHRG_JBYTE sv eq_tac =
  let l = s2n_chrg_mem_s sv `read (memory :> bytes8 (word_add (conn:int64)
                                    (word 3586))) (s0:armstate)` in
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> try lhand(concl th) = l with Failure _ ->
      false)
                      asl) in
    let v = rand(concl th) in
    SUBGOAL_THEN (mk_eq(v,`fl8:byte`)) (fun eq ->
      ASSUME_TAC(TRANS th eq)) THENL [eq_tac; ALL_TAC]);;

(* the contents of the connection at sv                                      *)
let S2N_CHRG_JSPLICE sv =
  let b8 = s2n_chrg_mem_s sv `read (memory :> bytes8 (word_add (conn:int64)
                                 (word 3586))) (s0:armstate) = (fl8:byte)` in
  let bound = `val (fl8:byte) < 2 EXP 8` in
  SUBGOAL_THEN bound ASSUME_TAC THENL
   [MP_TAC(ISPEC `fl8:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = b8 then
    ASSUME_TAC(MATCH_MP S2N_CHRG_BYTE1 th) else NO_TAC) THEN
  MP_TAC(SPECL [`c1:num`; `conn:int64`; sv; `val(fl8:byte)`]
         S2N_CHRG_SPLICE_3586) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* the decode fact of the hello (from the call of the parse)                 *)
let s2n_chrg_decode_t =
  `s2n_get_client_hello_gcc13_O2 (l:byte list) =
   SOME(ClientHello (hv:int16) (hr:byte list) (hsid:byte list)
          (hcs:int16 list) (hcm:byte list) (hes:tls_exts option),
        (hrest:byte list))`;;

(* PARSED for the contents after the write of the byte                       *)
let S2N_CHRG_JPARSED =
  FIRST_ASSUM(fun dec ->
    if concl dec <> s2n_chrg_decode_t then NO_TAC else
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Comb(Comb(Comb(Comb(Const("S2N_CHV2_PARSED",_),
        Var("c0e",_)),Var("c1",_)),_),_),_),fp),hello) ->
        ASSUME_TAC(MP (SPECL [`l:byte list`; `c0e:num`; `c1:num`; `p:int64`;
          `val(word_sub (wc:int32) rc)`; `wc:int32`; fp; `fl8:byte`;
          `hv:int16`; `hr:byte list`; `hsid:byte list`; `hcs:int16 list`;
          `hcm:byte list`; `hes:tls_exts option`; `hrest:byte list`]
          S2N_CHRG_PARSED_PUT) (CONJ dec th))
    | _ -> NO_TAC));;

let S2N_CHRG_JKFACTS =
  FIRST_ASSUM(fun dec ->
    if concl dec <> s2n_chrg_decode_t then NO_TAC else
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Const("!",_),Abs(v,bod)) when v = `hv:int16` &&
          aconv (concl th) s2n_chrg_hello_imp ->
        let th0 = MP (SPECL [`hv:int16`; `hr:byte list`; `hsid:byte list`;
                             `hcs:int16 list`; `hcm:byte list`;
                             `hes:tls_exts option`; `hrest:byte list`] th) dec
                               in
        let cl = last(CONJUNCTS th0) in
        let th1 = SPEC s2n_chrg_c0_val cl in
        MP_TAC th1 THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(fun th2 ->
            let th3 = SPECL [s2n_chrg_cci_val; s2n_chrg_ccx_val;
                             s2n_chrg_pt_val] th2 in
            MP_TAC th3 THEN ANTS_TAC THENL
             [REPEAT CONJ_TAC THEN REFL_TAC;
              DISCH_THEN(fun th4 -> MAP_EVERY ASSUME_TAC (CONJUNCTS th4))])]
    | _ -> NO_TAC));;

let S2N_CHRG_ALL_SUB = prove
 (`!(P:A->bool) (l':A list) (bl:A list).
     ALL P l' /\ (!b. MEM b bl ==> MEM b l') ==> ALL P bl`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

(* the heap and the blocks at the label: the snapshot of the allocator,      *)
(* the model with the block carved (heap_repr2 h2) and the contents of the   *)
(* blocks that the process keeps                                             *)
let s2n_chrg_ant71 =
  `!b:int64#num. MEM b (blocks:(int64#num)list) ==>
                 MEM b ((live:H->(int64#num)list) h) /\ ~(FST b =
                   cdata:int64)`;;

let S2N_CHRG_JHEAP sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  MP_TAC(ISPECL
    [mk_abs(`b:int64#num`,
       s2n_chrg_mem_s sv `read (memory :> bytes b) (s0:armstate) =
                          (cont:int64#num->num) b`);
     `FILTER (\(q:int64,n:num). ~(q = cdata)) ((live:H->(int64#num)list) h)`;
     `blocks:(int64#num)list`] S2N_CHRG_ALL_SUB) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(MP_TAC o MATCH_MP S2N_CHRG_MEMF o
                  check (fun th -> concl th = s2n_chrg_ant71)) THEN
      DISCH_THEN ACCEPT_TAC];
    DISCH_TAC];;

let s2n_chrg_heap_repr2_c = `heap_repr2:H->armstate->bool`;;
let s2n_chrg_h2_c = `h2:H`;;
let s2n_chrg_live_c = `live:H->(int64#num)list`;;

let S2N_CHRG_JHEAP2 sv =
  W(fun (asl,w) ->
    let find_asm f =
      snd(find (fun (_,th) -> try f (concl th) with Failure _ -> false) asl) in
    let e73 = find_asm (fun c -> is_eq c && lhs c = s2n_chrg_heap_repr2_c) in
    let e62 = find_asm (fun c -> is_eq c && lhs c = s2n_chrg_h2_c) in
    let lv = find_asm (fun c -> is_eq c && is_comb(lhs c) &&
                       rator(lhs c) = s2n_chrg_live_c &&
                       is_cond(rand(lhs c))) in
    SUBGOAL_THEN (s2n_chrg_mem_s sv `(heap_repr2:H->armstate->bool) (h2:H)
                                     (s0:armstate)`) ASSUME_TAC THENL
     [REWRITE_TAC[e73; alloc_ib_repr; e62; lv; MEM] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]);;

let S2N_CHRG_JPBYTES sv =
  SUBGOAL_THEN (s2n_chrg_mem_s sv `read (memory :> bytelist(p:int64,
                  val(word_sub (wc:int32) rc))) (s0:armstate) =
                  S2N_CHV2_ERASED (l:byte list)`) ASSUME_TAC THENL
   [REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The terms and facts for the proof of the tail.                            *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* Terms for the proof of the tail T_proc (derived from the statements)      *)
(* ========================================================================= *)

(* the process, the theorem of its spec and its variables *)
let s2n_chrg_pg_th =
  S2N_PROCESS_CLIENT_HELLO_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let s2n_chrg_pg_stmt0 =
  S2N_PROCESS_CLIENT_HELLO_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let (s2n_chrg_pg_vars, s2n_chrg_pg_body0) = strip_forall s2n_chrg_pg_stmt0;;

(* its instance at the call in the tail: the carved model of the allocator,  *)
(* the return address of the bl, the callee-saved registers as the tail has  *)
(* them                                                                      *)
let s2n_chrg_pg_rename =
 [("regions", `regions2:(int64#num)list`);
  ("heap_repr", `heap_repr2:H->armstate->bool`);
  ("live", `live2:H->(int64#num)list`);
  ("h", `h2:H`);
  ("returnaddress", `word(pc + 338312):int64`);
  ("x19_init", `conn:int64`);
  ("x29_init", `word_add (stackpointer:int64) (word 64)`)];;

let s2n_chrg_pg_inst_vals =
  map (fun v -> let nm = fst(dest_var v) in
         try assoc nm s2n_chrg_pg_rename with Failure _ ->
         find (fun w -> fst(dest_var w) = nm && type_of w = type_of v)
              s2n_chrg_tvars) s2n_chrg_pg_vars;;

let s2n_chrg_pg_inst_th = SPECL s2n_chrg_pg_inst_vals s2n_chrg_pg_th;;
let (s2n_chrg_pg_ant_i, s2n_chrg_pg_ens_i) = dest_imp (concl
  s2n_chrg_pg_inst_th);;
let (s2n_chrg_pg_pre_i, s2n_chrg_pg_post_i, s2n_chrg_pg_frame_i) =
  match snd(strip_comb s2n_chrg_pg_ens_i) with
    [_;p;q;c] -> (p,q,c) | _ -> failwith "pg ens";;
let s2n_chrg_pg_ant_i_conjs = conjuncts s2n_chrg_pg_ant_i;;
let s2n_chrg_pg_pre_i_conjs = conjuncts (snd(dest_abs s2n_chrg_pg_pre_i));;

(* the registers at the call (after mov x0,x19; bl), and the memory facts   *)
let s2n_chrg_call_regs =
 [`read PC s = word(pc + 333376)`;
  `read SP s = word_add (stackpointer:int64) (word 64)`;
  `read X30 s = word(pc + 338312):int64`;
  `read X0 s = (conn:int64)`; `read X19 s = (conn:int64)`;
  `read X20 s = (x20_init:int64)`;
  `read X29 s = word_add (stackpointer:int64) (word 64)`];;

let s2n_chrg_saved3 =
 [`read (memory :> bytes64 (word_add (stackpointer:int64) (word 64))) s =
   (x29_init:int64)`;
  `read (memory :> bytes64 (word_add (stackpointer:int64) (word 72))) s =
   (returnaddress:int64)`;
  `read (memory :> bytes64 (word_add (stackpointer:int64) (word 80))) s =
   (x19_init:int64)`];;

let s2n_chrg_conn_c0 = `read (memory :> bytes(conn:int64,4280)) s = (c0:num)`;;
let s2n_chrg_heap2_fact = mk_comb(mk_comb(s2n_chrg_c_var
  "heap_repr2",s2n_chrg_c_var "h2"),s2n_chrg_s);;
let s2n_chrg_pbytes_fact =
  `read (memory :> bytelist(p:int64,val(word_sub (wc:int32) rc))) s =
   S2N_CHV2_ERASED (l:byte list)`;;

(* the memory part of the precondition of the tail *)
let s2n_chrg_jmem = s2n_chrg_pieces @ [s2n_chrg_conn_c0; s2n_chrg_heap2_fact;
                                       s2n_chrg_pbytes_fact];;

(* ========================================================================= *)
(* The tail T_proc: the segments of the code (mov x0,x19; bl process) and    *)
(* the epilogue, with the frames and the invariants                          *)
(* ========================================================================= *)



(* the keep recipe: from the frame hypothesis to the equality of reads       *)
let S2N_CHRG_KEEP_FRAME_TAC : tactic =
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,A)component) R1 R2.
         (!s s'. R1 s s' ==> read c s' = read c s) /\
         (!s s'. R2 s s' ==> read c s' = read c s)
         ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
      REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac;;

(* a frame of registers only keeps the memory *)
let S2N_CHRG_REGS_MEM = prove
 (`(!s s':armstate. (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                     MAYCHANGE [X30]) s s' ==> read memory s' = read memory s)
                       /\
   (!s s':armstate. (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                     MAYCHANGE [X19; X29; X30; SP]) s s'
                    ==> read memory s' = read memory s)`,
  CONJ_TAC THEN S2N_CHRG_KEEP_FRAME_TAC);;

(* the first segment: mov x0,x19; bl process *)
let S2N_CHRG_SEG1_BASE_STMT =
 `!(pc:num) (stackpointer:int64) (conn:int64) (x20_init:int64).
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
          read PC s = word(pc + 338304) /\
          read SP s = word_add stackpointer (word 64) /\
          read X19 s = conn /\ read X20 s = x20_init /\
          read X29 s = word_add stackpointer (word 64))
     (\s. read PC s = word(pc + 333376) /\
          read SP s = word_add stackpointer (word 64) /\
          read X30 s = word(pc + 338312) /\
          read X0 s = conn /\ read X19 s = conn /\
          read X20 s = x20_init /\
          read X29 s = word_add stackpointer (word 64))
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30])`;;

let S2N_CHRG_SEG1_BASE = prove(S2N_CHRG_SEG1_BASE_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC S2N_CHRG_EX (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;
    S2N_MONOTONE_MAYCHANGE_TAC; ALL_TAC]);;

(* the epilogue: ldr x19,[sp,16]; asr w0,w0,#31; ldp x29,x30,[sp],#32; ret   *)
let S2N_CHRG_EPC_STMT =
 `!(pc:num) (stackpointer:int64) (conn:int64) (x20_init:int64)
   (xr:int64) (returnaddress:int64) (x29_init:int64) (x19_init:int64).
    aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
    aligned 16 stackpointer /\ val stackpointer + 96 <= 2 EXP 64
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
          read PC s = word(pc + 338312) /\
          read SP s = word_add stackpointer (word 64) /\
          read X30 s = word(pc + 338312) /\
          read X19 s = conn /\ read X20 s = x20_init /\
          read X29 s = word_add stackpointer (word 64) /\
          read X0 s = xr /\
          read (memory :> bytes64 (word_add stackpointer (word 64))) s =
          x29_init /\
          read (memory :> bytes64 (word_add stackpointer (word 72))) s =
          returnaddress /\
          read (memory :> bytes64 (word_add stackpointer (word 80))) s =
          x19_init)
     (\s. read PC s = returnaddress /\
          read SP s = word_add stackpointer (word 96) /\
          read X30 s = returnaddress /\ read X19 s = x19_init /\
          read X20 s = x20_init /\ read X29 s = x29_init /\
          read X0 s = word_zx(word_ishr(word_zx xr:int32) 31):int64)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X19; X29; X30; SP])`;;

let S2N_CHRG_EPC = prove(S2N_CHRG_EPC_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC S2N_CHRG_EX (1--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;
    S2N_MONOTONE_MAYCHANGE_TAC; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The antecedent of the process at the call.                                *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The antecedent of the process at the call, from the antecedent of the     *)
(* tail and the facts of the state at the label                              *)
(* ========================================================================= *)

let s2n_chrg_pgant_stmt =
  let s = `s:armstate` in
  list_mk_forall(s2n_chrg_tvars @ [s],
    mk_imp(list_mk_conj (s2n_chrg_tproc_ant @
             [subst [s,`s:armstate`] s2n_chrg_heap2_fact;
              subst [s,`s:armstate`] s2n_chrg_pbytes_fact]),
           list_mk_conj s2n_chrg_pg_ant_i_conjs));;

(* the blocks that the caller passes stay live in the carved model *)
let S2N_CHRG_BLOCKS_LIVE2 = prove
 (`!(blocks:(int64#num)list) (live:H->(int64#num)list) (h:H) (h2:H)
     (live2:H->(int64#num)list) (p:int64) (n:num) (cdata:int64).
     (!b. MEM b blocks ==> MEM b (live h) /\ ~(FST b = cdata)) /\
     live h2 = CONS (p,n) (FILTER (\(q:int64,m:num). ~(q = cdata)) (live h)) /\
     PAIRWISE (\(p:int64,m:num) (q:int64,k:num). ~(p = q)) (live h2) /\
     live2 = alloc_ib_live live p
     ==> (!b. MEM b blocks ==> MEM b (live2 h2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[alloc_ib_live] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM (q:int64,m:num) ((live:H->(int64#num)list) (h:H)) /\
                ~(q = (cdata:int64))` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(q:int64,m:num)` o
                  check (fun th -> is_forall(concl th))) THEN
    ASM_REWRITE_TAC[FST]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (q:int64,m:num) (FILTER (\(q:int64,m:num).
                  ~(q = (cdata:int64))) ((live:H->(int64#num)list) (h:H)))`
    ASSUME_TAC THENL
   [REWRITE_TAC[MEM_FILTER] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if (try rator(rator(concl th)) =
            `PAIRWISE:(int64#num->int64#num->bool)->(int64#num)list->bool`
        with Failure _ -> false) then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[PAIRWISE; GSYM ALL_MEM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if (is_forall(concl th) &&
        (let (v,b) = dest_forall(concl th) in
         is_imp b && s2n_chrg_has_str (s2n_chrg_short 80 (lhand b)) "FILTER"))
    then MP_TAC(SPEC `(q:int64,m:num)` th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN DISCH_TAC THEN
  REWRITE_TAC[MEM_FILTER; MEM] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* a small lemma on the size of the message *)
let S2N_CHRG_POS_SUB = prove
 (`!(x:int32) y. ~(x = y) ==> 0 < val(word_sub x y)`,
  REWRITE_TAC[LT_NZ; VAL_EQ_0; WORD_SUB_EQ_0]);;

let s2n_chrg_asm_find tm =
  FIRST_ASSUM(fun th -> if aconv (concl th) tm then ACCEPT_TAC th else
    NO_TAC);;

(* ALL (nonoverlapping (word 0,1)) regions from the list of the carve        *)
let S2N_CHRG_W0_TAC =
  FIRST_ASSUM(fun th ->
    let th' = REWRITE_RULE[ALLPAIRS] th in
    if (try rand(rator(concl(CONJUNCT1 th'))) =
            `nonoverlapping (word 0:int64,1)` with Failure _ -> false)
    then ASSUME_TAC(CONJUNCT1 th') else NO_TAC);;

let s2n_chrg_live_eq_t =
  `(live:H->(int64#num)list) (h2:H) =
   CONS (p:int64,val(word_sub (wc:int32) rc))
        (FILTER (\(q:int64,n:num). ~(q = (cdata:int64))) (live (h:H)))`;;

let s2n_chrg_model_t =
  `allocator_model regions align (heap_repr:H->armstate->bool)
                   (live:H->(int64#num)list) alloc free`;;

let s2n_chrg_asm_lhs c =
  FIRST_ASSUM(fun th -> if (try lhs(concl th) = c with Failure _ -> false)
                        then ACCEPT_TAC th else NO_TAC);;

let S2N_CHRG_CARVE_TAC f =
  SUBGOAL_THEN f ASSUME_TAC THENL
   [FIRST_ASSUM(fun e72 ->
      if (try lhs(concl e72) = `regions2:(int64#num)list`
          with Failure _ -> false) then
        REWRITE_TAC[e72] THEN MATCH_MP_TAC ALLOC_IB_CARVE_ALLPAIRS THEN
        REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               (FIRST_ASSUM(fun th ->
                  ACCEPT_TAC(REWRITE_RULE[GSYM e72] th)) THEN NO_TAC)]
      else NO_TAC);
    ALL_TAC];;


let s2n_chrg_pgant_steps = [
  REPEAT GEN_TAC THEN STRIP_TAC;
  SUBGOAL_THEN `0 < val(word_sub (wc:int32) rc)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CHRG_POS_SUB THEN
    s2n_chrg_asm_find `~((wc:int32) = rc)`; ALL_TAC];
  S2N_CHRG_W0_TAC;
  FIRST_ASSUM(fun e73 ->
    if (try lhs(concl e73) = `heap_repr2:H->armstate->bool`
        with Failure _ -> false) then
      FIRST_ASSUM(fun h2 ->
        if concl h2 = `(heap_repr2:H->armstate->bool) (h2:H) (s:armstate)` then
          STRIP_ASSUME_TAC(REWRITE_RULE[e73; alloc_ib_repr] h2)
        else NO_TAC)
    else NO_TAC);
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `h2:H`;
                 `s:armstate`; `p:int64`; `val(word_sub (wc:int32) rc)`]
                ALLOC_IB_LIVE_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];
  SUBGOAL_THEN `allocator_model regions2 align
                  (heap_repr2:H->armstate->bool) (live2:H->(int64#num)list)
                  alloc free` ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `p:int64`;
                  `val(word_sub (wc:int32) rc)`] ALLOC_IB_MODEL) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if (try lhs(concl th) = `regions2:(int64#num)list`
          with Failure _ -> false) then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if (try lhs(concl th) = `heap_repr2:H->armstate->bool`
          with Failure _ -> false) then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if (try lhs(concl th) = `live2:H->(int64#num)list`
          with Failure _ -> false) then REWRITE_TAC[th] else NO_TAC) THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC];
  SUBGOAL_THEN `!b:int64#num. MEM b (blocks:(int64#num)list)
                              ==> MEM b ((live2:H->(int64#num)list) h2)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`blocks:(int64#num)list`;
       `live:H->(int64#num)list`; `h:H`; `h2:H`;
       `live2:H->(int64#num)list`; `p:int64`;
       `val(word_sub (wc:int32) rc)`; `cdata:int64`] S2N_CHRG_BLOCKS_LIVE2)
         THEN
    REPEAT CONJ_TAC THENL
     [s2n_chrg_asm_find s2n_chrg_ant71;
      s2n_chrg_asm_find s2n_chrg_live_eq_t;
      FIRST_ASSUM(fun th -> if concl th = s2n_chrg_model_t then
        MP_TAC(CONJUNCT1(REWRITE_RULE[allocator_model] th)) else NO_TAC) THEN
      DISCH_THEN(MP_TAC o SPECL [`h2:H`; `s:armstate`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT2(CONJUNCT2 th)));
      s2n_chrg_asm_lhs `live2:H->(int64#num)list`];
    ALL_TAC];
  SUBGOAL_THEN `~((sec:int64) = word 0)
                ==> MEM (sec,952) ((live2:H->(int64#num)list) (h2:H))`
    ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if (try concl th = `!b:int64#num. MEM b (blocks:(int64#num)list) ==>
                          MEM b ((live2:H->(int64#num)list) (h2:H))`
          with Failure _ -> false)
      then MATCH_MP_TAC(SPEC `(sec:int64,952)` th) else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if (try concl th = `~(sec:int64 = word 0) ==>
                          MEM (sec,952) (blocks:(int64#num)list)`
          with Failure _ -> false) then
        FIRST_ASSUM(fun nz ->
          if concl nz = `~(sec:int64 = word 0)` then ACCEPT_TAC(MP th nz)
          else NO_TAC)
      else NO_TAC);
    ALL_TAC];
  S2N_CHRG_CARVE_TAC (el 18 s2n_chrg_pg_ant_i_conjs);
  S2N_CHRG_CARVE_TAC (el 27 s2n_chrg_pg_ant_i_conjs);
  SUBGOAL_THEN `val (stackpointer:int64) + 64 <= 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      try concl th = `val (stackpointer:int64) + 96 <= 2 EXP 64`
      with Failure _ -> false)) THEN ARITH_TAC;
    ALL_TAC]];;

let S2N_CHRG_PGANT_PRE = end_itlist (fun a b -> a THEN b)
  s2n_chrg_pgant_steps;;

(* ------------------------------------------------------------------------- *)
(* The wire facts, and the sequencing of the tail in three pieces.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The wire of the cipher suites lies inside the message block (F35)         *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_WIRE_FACTS = prove
 (`!c0e c0 (p:int64) n (wc:int32) (fl8:byte) (hv:int16) (hr:byte list)
    (hsid:byte list) (hcs:int16 list) (hcm:byte list) (hes:tls_exts option)
    (wire:int64) (csz:int32).
     S2N_CHV2_PARSED c0e c0 p n wc fl8 (ClientHello hv hr hsid hcs hcm hes) /\
     word(s2n_elp_bytes_gcc13_O2 c0 3512 8) = wire /\
     word(s2n_elp_bytes_gcc13_O2 c0 3520 4) = csz
     ==> wire = word_add p (word(37 + LENGTH hsid)) /\
         csz = word(2 * LENGTH hcs)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_CHV2_PARSED; S2N_CHV2_FIELDS; S2N_CHV2_BLOB] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  ASM_MESON_TAC[]);;

let S2N_CHRG_SUBWORD16 = prove
 (`!m. 2 * m <= 65534
       ==> val(word_subword (word(2 * m):int32) (1,16):int16) = m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_32; DIMINDEX_16] THEN
  SUBGOAL_THEN `(2 * m) MOD 2 EXP 32 = 2 * m` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ARITH_RULE `2 EXP 16 <= 2 EXP 32`) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(2 * m) DIV 2 EXP 1 = m` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_1] THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let S2N_CHRG_ALL_UNION = prove
 (`!(a:int64) m n (L:(int64#num)list).
     ALL (nonoverlapping (a,m)) L /\
     ALL (nonoverlapping (word_add a (word m),n)) L
     ==> ALL (nonoverlapping (a,m + n)) L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `x:int64` THEN X_GEN_TAC `y:num` THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(SPECL [`a:int64`; `m:num`; `n:num`; `(x:int64,y:num)`]
      S2N_CHRG_NONOV_UNION) THEN
    CONJ_TAC THENL
     [MP_TAC(CONJUNCT1 th); MP_TAC(CONJUNCT2 th)] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:int64`; `y:num`]) THEN
    ASM_REWRITE_TAC[]));;

let S2N_CHRG_F35 = prove
 (`!(pc:num) (stackpointer:int64) (tlsb:int64) (ea:int64) (el:num)
    (xa:int64) (xl:num) (ka:int64) (kl:num) (conn:int64)
    (regions:(int64#num)list) (p:int64) (n:num) (hsid:byte list)
    (hcs:int16 list) (hcm:byte list) (ext:num) (wire:int64) (csz:int32).
     EX (contained (p,n)) regions /\
     ALL (nonoverlapping (word 0,1)) regions /\
     0 < n /\ val p + n <= 2 EXP 64 /\
     wire = word_add p (word(37 + LENGTH hsid)) /\
     csz = word(2 * LENGTH hcs) /\
     2 * LENGTH hcs <= 65534 /\
     40 + LENGTH hsid + 2 * LENGTH hcs + LENGTH hcm + ext <= n /\
     ALLPAIRS nonoverlapping
       [word 0,4096; word pc,libs2n_size;
        word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
        tlsb,libs2n_tls_size; ka,kl; word_sub stackpointer (word 65760),65760;
        conn,s2n_connection_size] regions /\
     ALLPAIRS nonoverlapping [stackpointer,64] regions
     ==> S2N_CHV2_MSGAPART pc stackpointer tlsb ea el xa xl ka kl conn
           (alloc_ib_carve p n regions)
           (wire,(val(word_subword csz (1,16):int16) + 1) * 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_subword (csz:int32) (1,16):int16) =
                LENGTH(hcs:int16 list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_CHRG_SUBWORD16 THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `contained (wire:int64,(LENGTH(hcs:int16 list) + 1) * 2)
                          (p,n)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_CHRG_CONT_OFF THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ARITH_RULE `2 EXP 16 <= 2 EXP 64`) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if s2n_chrg_has_str (string_of_term (concl th))
                  "ALLPAIRS nonoverlapping [stackpointer,64]"
                then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ALLPAIRS]
                  th))
                else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if s2n_chrg_has_str (string_of_term (concl th))
                  "word_sub stackpointer (word 65760),65760"
                then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ALLPAIRS]
                  th))
                else NO_TAC) THEN
  SUBGOAL_THEN `ALL (nonoverlapping (word_sub (stackpointer:int64)
                  (word 65760),65824)) (regions:(int64#num)list)`
    ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `65824 = 65760 + 64`] THEN
    MATCH_MP_TAC S2N_CHRG_ALL_UNION THEN
    REWRITE_TAC[WORD_RULE `word_add (word_sub (sp:int64) (word 65760))
                                    (word 65760) = sp`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[S2N_CHV2_MSGAPART] THEN
  FIRST_X_ASSUM(fun th -> if s2n_chrg_has_str (string_of_term (concl th))
                  "val (word_subword csz" then REWRITE_TAC[th] else NO_TAC)
                    THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_INSIDE_APART THEN
    MAP_EVERY EXISTS_TAC [`p:int64`; `n:num`; `regions:(int64#num)list`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ALLPAIRS] THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC ALLOC_IB_CARVE_INSIDE THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* the conjunct of the antecedent of the process about the wire, in the      *)
(* context of the derivation of the antecedent                               *)
let S2N_CHRG_F35_TAC : tactic = fun (asl,w) ->
  if not (s2n_chrg_has_str (string_of_term w) "S2N_CHV2_MSGAPART")
  then failwith "F35_TAC" else
  (DISCH_TAC THEN
   FIRST_ASSUM(fun th ->
     if (try lhs(concl th) = `regions2:(int64#num)list` with Failure _ ->
       false)
     then REWRITE_TAC[th] else NO_TAC) THEN
   MP_TAC(ISPEC `hes:tls_exts option` (cases "option")) THEN
   DISCH_THEN(DISJ_CASES_THEN2
     (fun th -> FIRST_ASSUM(fun nn ->
        if concl nn = `~(hes:tls_exts option = NONE)`
        then CONTR_TAC(MP (NOT_ELIM nn) th) else NO_TAC))
     (X_CHOOSE_THEN `es:tls_exts` ASSUME_TAC)) THEN
   MP_TAC(SPECL [`l:byte list`; `p:int64`; `hv:int16`; `hr:byte list`;
                 `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                 `hes:tls_exts option`; `hrest:byte list`; `s:armstate`;
                 `val(word_sub (wc:int32) rc)`] S2N_CHRG_MSG_PARTS) THEN
   ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   DISCH_THEN(fun th ->
     let ths = CONJUNCTS th in
     MAP_EVERY ASSUME_TAC (filter (fun t -> not(is_forall(concl t))) ths) THEN
     (FIRST_ASSUM(fun hs ->
        MP_TAC(SPEC `es:tls_exts` (find (fun t -> is_forall(concl t)) ths))
          THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]))) THEN
   MP_TAC(SPECL [`c0e:num`; `c0:num`; `p:int64`; `val(word_sub (wc:int32) rc)`;
                 `wc:int32`; `fl8:byte`; `hv:int16`; `hr:byte list`;
                 `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                 `hes:tls_exts option`; `wire:int64`; `csz:int32`]
                S2N_CHRG_WIRE_FACTS) THEN
   ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
   MP_TAC(SPECL [`pc:num`; `stackpointer:int64`; `tlsb:int64`; `ea:int64`;
                 `el:num`; `xa:int64`; `xl:num`; `ka:int64`; `kl:num`;
                 `conn:int64`; `regions:(int64#num)list`; `p:int64`;
                 `val(word_sub (wc:int32) rc)`; `hsid:byte list`;
                 `hcs:int16 list`; `hcm:byte list`;
                 `LENGTH(tls_list tls_extension (es:tls_exts))`;
                 `wire:int64`; `csz:int32`] S2N_CHRG_F35) THEN
   ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   DISCH_THEN ACCEPT_TAC) (asl,w);;

(* the antecedent of the process at the call, complete (the wire conjunct *)
(* by the lemma about the wire)                                          *)
(* the conjunct about the entries of the parsed table has the guard      *)
(* ~(p = word 0) behind the first one in the antecedent of the function: *)
(* a ==> ~(p = word 0) ==> b gives a ==> b (p is allocated here)         *)
let S2N_CHRG_GUARD_TAC : tactic = fun (asl,w) ->
  let a,b = dest_imp w in
  let g = `~(p:int64 = word 0)` in
  let th = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("==>",_),a'),Comb(Comb(Const("==>",_),g'),b')) ->
        a' = a && b' = b && g' = g
    | _ -> false) asl) in
  let pz = snd(find (fun (_,th) -> concl th = g) asl) in
  ACCEPT_TAC (DISCH a (MP (MP th (ASSUME a)) pz)) (asl,w);;

let S2N_CHRG_PGANT_FIN2 =
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_CHRG_GUARD_TAC; S2N_CHRG_F35_TAC;
         (ASM_REWRITE_TAC[] THEN NO_TAC)];;

let S2N_CHRG_PGANT2 = prove(s2n_chrg_pgant_stmt,
  S2N_CHRG_PGANT_PRE THEN S2N_CHRG_PGANT_FIN2);;

(* ------------------------------------------------------------------------- *)
(* Three consecutive pieces of code, the last with a ghost state             *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_EV_BIND = prove
 (`!(P:armstate->bool) (Q:armstate->bool) x.
     eventually arm P x /\ (!y. P y ==> eventually arm Q y)
     ==> eventually arm Q x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`arm`; `P:armstate->bool`; `Q:armstate->bool`]
               EVENTUALLY_IMP_EVENTUALLY) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `x:armstate`
      (MP (snd(EQ_IMP_RULE th)) (ASSUME `!y. (P:armstate->bool) y ==>
                                     eventually arm (Q:armstate->bool) y`))))
                                       THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHRG_SEQ3_STMT =
 `!(P:armstate->bool) (Q:armstate->bool) (PX:armstate->bool)
    (QX:armstate->bool) (PY:armstate->bool) (QY:armstate->bool)
    (PZ:armstate->armstate->bool) (QZ:armstate->armstate->bool)
    (FX:armstate->armstate->bool) (FY:armstate->armstate->bool)
    (FZ:armstate->armstate->bool) (FR:armstate->armstate->bool).
    ensures arm PX QX FX /\ ensures arm PY QY FY /\
    (!g. ensures arm (PZ g) (QZ g) FZ) /\
    (!s. P s ==> PX s) /\
    (!s s1. P s /\ QX s1 /\ FX s s1 ==> PY s1) /\
    (!s s1 s2. P s /\ QX s1 /\ FX s s1 /\ QY s2 /\ FY s1 s2 ==> PZ s2 s2) /\
    (!s s1 s2 s3. P s /\ QX s1 /\ FX s s1 /\ QY s2 /\ FY s1 s2 /\
                  QZ s2 s3 /\ FZ s2 s3 ==> Q s3) /\
    (!s s1 s2 s3. P s /\ FX s s1 /\ FY s1 s2 /\ FZ s2 s3 ==> FR s s3)
    ==> ensures arm P Q FR`;;

let S2N_CHRG_SEQ3 = prove(S2N_CHRG_SEQ3_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ensures]) THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:armstate` THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_CHRG_EV_BIND THEN
  EXISTS_TAC `\s1. (QX:armstate->bool) s1 /\
                   (FX:armstate->armstate->bool) s s1` THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[];
    X_GEN_TAC `s1:armstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC S2N_CHRG_EV_BIND THEN
    EXISTS_TAC `\s2. (QY:armstate->bool) s2 /\
                     (FY:armstate->armstate->bool) s1 s2` THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[];
      X_GEN_TAC `s2:armstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `eventually arm (\s3. (QZ:armstate->armstate->bool) s2 s3 /\
                      (FZ:armstate->armstate->bool) s2 s3) s2` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`arm`;
        `\s3. (QZ:armstate->armstate->bool) s2 s3 /\
              (FZ:armstate->armstate->bool) s2 s3`;
        `\s3. (Q:armstate->bool) s3 /\ (FR:armstate->armstate->bool) s s3`]
        EVENTUALLY_MONO) THEN
      ANTS_TAC THENL [REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `s2:armstate`) THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* The tail T_proc by three pieces: the statements of the glue lemmas        *)
(* ========================================================================= *)

let s2n_chrg_ss = `s:armstate` and s2n_chrg_s1 = `s1:armstate`
and s2n_chrg_s2 = `s2:armstate` and s2n_chrg_s3 = `s3:armstate`;;

let s2n_chrg_tp_ant = list_mk_conj s2n_chrg_tproc_ant;;

(* the three pieces *)
let s2n_chrg_seg1_th =
  SPECL [`pc:num`; `stackpointer:int64`; `conn:int64`; `x20_init:int64`]
        S2N_CHRG_SEG1_BASE;;
let (s2n_chrg_px,s2n_chrg_qx,s2n_chrg_fx) =
  match snd(strip_comb(concl s2n_chrg_seg1_th)) with
    [_;p;q;f] -> (p,q,f) | _ -> failwith "seg1";;

(* the process: the precondition of the instance with the bytes of the       *)
(* message *)
let s2n_chrg_pbytes_s = subst [s2n_chrg_ss,`s:armstate`] s2n_chrg_pbytes_fact;;
let s2n_chrg_py =
  mk_abs(s2n_chrg_ss,
    list_mk_conj (s2n_chrg_pg_pre_i_conjs @ [s2n_chrg_pbytes_s]));;
let s2n_chrg_qy = s2n_chrg_pg_post_i;;
let s2n_chrg_fy = s2n_chrg_pg_frame_i;;

(* the epilogue, with the ghost state g for the value of X0 *)
let s2n_chrg_epc_th0 =
  SPECL [`pc:num`; `stackpointer:int64`; `conn:int64`; `x20_init:int64`;
         `read X0 (g:armstate)`; `returnaddress:int64`; `x29_init:int64`;
         `x19_init:int64`] S2N_CHRG_EPC;;
let s2n_chrg_epc_hyps = fst(dest_imp(concl s2n_chrg_epc_th0));;
let s2n_chrg_epc_ens = snd(dest_imp(concl s2n_chrg_epc_th0));;
let (s2n_chrg_pz_g,s2n_chrg_qz_g,s2n_chrg_fz) =
  match snd(strip_comb s2n_chrg_epc_ens) with
    [_;p;q;f] -> (p,q,f) | _ -> failwith "epc";;
let s2n_chrg_pz = mk_abs(`g:armstate`, s2n_chrg_pz_g);;
let s2n_chrg_qz = mk_abs(`g:armstate`, s2n_chrg_qz_g);;

let s2n_chrg_tp_pre = s2n_chrg_tproc_pre;;
let s2n_chrg_tp_post = s2n_chrg_c_post;;
let s2n_chrg_tp_frame = s2n_chrg_c_frame;;

let s2n_chrg_seq3_inst =
  BETA_RULE(ISPECL [s2n_chrg_tp_pre; s2n_chrg_tp_post; s2n_chrg_px;
    s2n_chrg_qx;
                    s2n_chrg_py; s2n_chrg_qy; s2n_chrg_pz; s2n_chrg_qz;
                    s2n_chrg_fx; s2n_chrg_fy; s2n_chrg_fz; s2n_chrg_tp_frame]
         S2N_CHRG_SEQ3);;
let (s2n_chrg_seq3_prem,s2n_chrg_seq3_concl) =
  dest_imp(concl s2n_chrg_seq3_inst);;
let s2n_chrg_seq3_prems = conjuncts s2n_chrg_seq3_prem;;

(* the statement of a glue lemma: !tvars. ANT ==> premise *)
let s2n_chrg_glue_stmt prem =
  list_mk_forall(s2n_chrg_tvars, mk_imp(s2n_chrg_tp_ant, prem));;

(* ------------------------------------------------------------------------- *)
(* The glue lemmas of the tail.                                              *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* Glue lemmas of the tail: the mechanical ones                              *)
(* ========================================================================= *)

let s2n_chrg_prem k = el k s2n_chrg_seq3_prems;;

(* the conjuncts of a theorem, splitting only on the right as conjuncts does *)
let rec s2n_chrg_rconjs th =
  try let (a,b) = (CONJUNCT1 th, CONJUNCT2 th) in a :: s2n_chrg_rconjs b
  with Failure _ -> [th];;

(* premise 0: the segment of the code (mov x0,x19; bl) *)
let S2N_CHRG_GLUE0 = prove(s2n_chrg_glue_stmt (s2n_chrg_prem 0),
  REPEAT GEN_TAC THEN DISCH_TAC THEN ACCEPT_TAC s2n_chrg_seg1_th);;

(* premise 3: the precondition of the tail has that of the segment *)
let S2N_CHRG_GLUE3 = prove(s2n_chrg_glue_stmt (s2n_chrg_prem 3),
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* premise 2: the epilogue *)
let S2N_CHRG_GLUE2 = prove(s2n_chrg_glue_stmt (s2n_chrg_prem 2),
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun ant_th ->
    let ants = CONJUNCTS ant_th in
    let hyps = map (fun h -> find (fun th -> aconv (concl th) h) ants)
                   (conjuncts s2n_chrg_epc_hyps) in
    ACCEPT_TAC (GEN `g:armstate`
      (MP s2n_chrg_epc_th0 (end_itlist CONJ hyps)))));;

(* a theorem of the shape tm (conjunctions as in tm) from a table of facts   *)
let rec s2n_chrg_build tm tbl =
  if is_conj tm then
    let (l,r) = dest_conj tm in
    CONJ (s2n_chrg_build l tbl) (s2n_chrg_build r tbl)
  else
    try find (fun th -> aconv (concl th) tm) tbl
    with Failure _ -> failwith ("build: no fact for " ^ s2n_chrg_short 200
      tm);;

(* premise 1: the process, from its theorem and the derivation of its        *)
(* antecedent (the state s has the heap and the bytes of the message)        *)
let s2n_chrg_pgpre_s = subst [s2n_chrg_ss,`s:armstate`] s2n_chrg_heap2_fact;;
let S2N_CHRG_GLUE1 = prove(s2n_chrg_glue_stmt (s2n_chrg_prem 1),
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun ant_th ->
    let ants = CONJUNCTS ant_th in
    GEN_REWRITE_TAC I [ensures] THEN X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
    DISCH_THEN(fun py_th ->
      let pys = CONJUNCTS py_th in
      let find_in l tm = find (fun th -> aconv (concl th) tm) l in
      let heap2_th = find_in pys s2n_chrg_pgpre_s in
      let pbytes_th = find_in pys s2n_chrg_pbytes_s in
      let pgant2 = SPECL (s2n_chrg_tvars @ [`s:armstate`]) S2N_CHRG_PGANT2 in
      let ant_i_th =
        MP pgant2 (s2n_chrg_build (fst(dest_imp(concl pgant2)))
                     (ants @ [heap2_th; pbytes_th])) in
      let pg_th = GEN_REWRITE_RULE I [ensures] (MP s2n_chrg_pg_inst_th
        ant_i_th) in
      let pg_s = BETA_RULE(SPEC `s:armstate` pg_th) in
      let pre_i_th = s2n_chrg_build (fst(dest_imp(concl pg_s))) pys in
      ACCEPT_TAC (MP pg_s pre_i_th))));;

(* ------------------------------------------------------------------------- *)
(* Bytes of numbers and of the splice of one write                           *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_MOD_DIV = prove
 (`!y n k m. k + m <= n
     ==> ((y MOD 2 EXP (8 * n)) DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m) =
         (y DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN (8 * n) (8 * k + 8 * m) = 8 * k + 8 * m` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[]);;

let S2N_CHRG_ELP_ELP = prove
 (`!x a n k m. k + m <= n
     ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 x a n) k m =
         s2n_elp_bytes_gcc13_O2 x (a + k) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_CHRG_MOD_DIV] THEN
  REWRITE_TAC[DIV_DIV; LEFT_ADD_DISTRIB; EXP_ADD]);;

let S2N_CHRG_HIGH1 = prove
 (`!a w s k m. a < 2 EXP (8 * s) /\ s <= k
     ==> s2n_elp_bytes_gcc13_O2 (a + 2 EXP (8 * s) * w) k m =
         s2n_elp_bytes_gcc13_O2 w (k - s) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `a DIV 2 EXP (8 * s) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC DIV_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(a + 2 EXP (8 * s) * w) DIV 2 EXP (8 * s) = w`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH; ADD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `?j. k = s + j` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `k - s` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(s + j) - s = j`; LEFT_ADD_DISTRIB; EXP_ADD;
              GSYM DIV_DIV] THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHRG_HIGH2 = prove
 (`!a b r s l k m. a < 2 EXP (8 * s) /\ b < 2 EXP (8 * l) /\ s + l <= k
     ==> s2n_elp_bytes_gcc13_O2 (a + 2 EXP (8 * s) * (b + 2 EXP (8 * l) * r))
           k m =
         s2n_elp_bytes_gcc13_O2 r (k - s - l) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `b + 2 EXP (8 * l) * r`; `s:num`; `k:num`; `m:num`]
         S2N_CHRG_HIGH1) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`b:num`; `r:num`; `l:num`; `k - s:num`; `m:num`]
         S2N_CHRG_HIGH1) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* one write below the bytes read: they are those of the original *)
let S2N_CHRG_SPLICE_OUT1 = prove
 (`!c n kw l v k m. kw + l <= k /\ k + m <= n
     ==> s2n_elp_bytes_gcc13_O2 (s2n_prch_splice_gcc13_O2 c 0 n [(kw,l,v)])
           k m = s2n_elp_bytes_gcc13_O2 c k m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND; SUB_0; MULT_CLAUSES; EXP;
              DIV_1] THEN
  MP_TAC(SPECL [`(c MOD 2 EXP (8 * kw))`;
                `v MOD 2 EXP (8 * l)`;
                `(c DIV 2 EXP (8 * (kw + l))) MOD 2 EXP (8 * (n - (kw + l)))`;
                `kw:num`; `l:num`; `k:num`; `m:num`] S2N_CHRG_HIGH2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC]
     THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  MP_TAC(SPECL [`c DIV 2 EXP (8 * (kw + l))`; `n - (kw + l)`;
                `k - kw - l`; `m:num`] S2N_CHRG_MOD_DIV) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
  SUBGOAL_THEN `8 * (kw + l) + 8 * (k - kw - l) = 8 * k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Facts of the process at the call, from the facts of the tail              *)
(* ------------------------------------------------------------------------- *)

(* two states of the same memory read the same through any component *)
let S2N_CHRG_MEMCONG = prove
 (`!(s2:armstate) (s3:armstate). read memory s3 = read memory s2
     ==> !(c:(int64->byte,A)component).
           read (memory :> c) s3 = read (memory :> c) s2`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

(* the heap of the allocator is a property of the memory *)
let S2N_CHRG_HEAP_SAME = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H)
    (s:armstate) (s':armstate).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ read memory s' = read memory s
     ==> heap_repr h s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[allocator_model]) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`; `s':armstate`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]; SIMP_TAC[]]);;

(* the data of an extension of the hello is where the table says *)
let S2N_CHRG_ED_PRESENT = prove
 (`!list base es s tab t d j ed.
     s2n_parsed_extensions_list_gcc13_O2 list base es s /\
     read (memory :> bytes(list,704)) s = tab /\
     read (memory :> bytelist(base,LENGTH(tls_list tls_extension es))) s =
     tls_list tls_extension es /\
     LENGTH(tls_list tls_extension es) < 2 EXP 32 /\
     j < LENGTH es /\ EL j es = (t:int16,d:byte list) /\
     MEM t s2n_supported_extensions_gcc13_O2 /\
     read (memory :> bytelist(
        s2n_elp_pdata_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t),
        val(s2n_elp_psize_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t)))) s = ed
     ==> ed = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`list:int64`; `base:int64`; `es:tls_exts`; `s:armstate`;
                `tab:num`; `t:int16`; `d:byte list`; `j:num`]
         S2N_CHB_TABLE_PRESENT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`base:int64`; `es:tls_exts`; `j:num`; `t:int16`;
                `d:byte list`; `s:armstate`] S2N_CHB_EXT_DATA_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`es:tls_exts`; `j:num`; `t:int16`; `d:byte list`]
    S2N_CHB_EXT_LENGTHS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist(
        s2n_elp_pdata_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t),
        val(s2n_elp_psize_gcc13_O2 tab
              (s2n_extension_id_gcc13_O2 t)))) s = ed` THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `LENGTH(d:byte list) MOD 2 EXP 32 = LENGTH d`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[]]);;

let S2N_CHRG_ED_FACT = prove
 (`!list base es s tab t.
     s2n_parsed_extensions_list_gcc13_O2 list base es s /\
     read (memory :> bytes(list,704)) s = tab /\
     read (memory :> bytelist(base,LENGTH(tls_list tls_extension es))) s =
     tls_list tls_extension es /\
     LENGTH(tls_list tls_extension es) < 2 EXP 32 /\
     MEM t s2n_supported_extensions_gcc13_O2
     ==> read (memory :> bytelist(
            s2n_elp_pdata_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t),
            val(s2n_elp_psize_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t)))) s =
         S2N_CHV2_EXTD (SOME es) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `tls_find_ext (t:int16) (es:tls_exts) = NONE` THENL
   [REWRITE_TAC[S2N_CHV2_EXTD] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`list:int64`; `base:int64`; `es:tls_exts`; `s:armstate`;
                  `tab:num`; `t:int16`;
                  `read (memory :> bytelist(
                      s2n_elp_pdata_gcc13_O2 tab
                        (s2n_extension_id_gcc13_O2 t),
                      val(s2n_elp_psize_gcc13_O2 tab
                        (s2n_extension_id_gcc13_O2 t)))) (s:armstate)`]
           S2N_CHB_ED_ABSENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MP_TAC(ISPEC `tls_find_ext (t:int16) (es:tls_exts)` (cases "option")) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:byte list` ASSUME_TAC) THEN
    MP_TAC(SPECL [`t:int16`; `es:tls_exts`; `d:byte list`]
           S2N_CHB_FIND_EXT_SOME) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `S2N_CHV2_EXTD (SOME (es:tls_exts)) (t:int16) = d`
      SUBST1_TAC THENL
     [REWRITE_TAC[S2N_CHV2_EXTD] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SELECT_UNIQUE THEN
      REWRITE_TAC[option_INJ] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`list:int64`; `base:int64`; `es:tls_exts`; `s:armstate`;
                  `tab:num`; `t:int16`; `d:byte list`; `j:num`;
                  `read (memory :> bytelist(
                      s2n_elp_pdata_gcc13_O2 tab
                        (s2n_extension_id_gcc13_O2 t),
                      val(s2n_elp_psize_gcc13_O2 tab
                        (s2n_extension_id_gcc13_O2 t)))) (s:armstate)`]
           S2N_CHRG_ED_PRESENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* the cipher suites on the wire, as the selection of the suite reads them *)
let S2N_CHRG_WIRE_SCA = prove
 (`!(wire:int64) (hcs:int16 list) (csz:int32) (e:num->int16) (v:int16)
    (s:armstate).
     read (memory :> bytelist(wire,2 * LENGTH hcs)) s = tls_list tls_u16 hcs /\
     (!k. k < LENGTH hcs ==> e k = EL k hcs) /\ v = EL 0 hcs /\
     1 <= LENGTH hcs /\ 2 * LENGTH hcs <= 65534 /\
     csz = word(2 * LENGTH hcs)
     ==> s2n_sca_wire_gcc13_O2 wire
           (word_zx (word_subword csz (1,16):int16):int32) (word 2) e s /\
         (~(wire = word 0)
          ==> read (memory :> bytelist(wire,2)) s = tls_u16 v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_zx (word_subword (csz:int32) (1,16):int16):int32) =
                LENGTH(hcs:int16 list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `LENGTH(hcs:int16 list)` S2N_CHRG_SUBWORD16) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32; th]) THEN
    MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ARITH_RULE `65535 < 2 EXP 16 /\ 2 EXP 16 <= 2 EXP 32`) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_sca_wire_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `val(word 2:int32) - 2 + k * val(word 2:int32) = 2 * k`
      SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(e:num->int16) k = EL k (hcs:int16 list)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        s2n_chrg_has_str (string_of_term (concl th)) "e k")) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`wire:int64`; `hcs:int16 list`; `k:num`; `s:armstate`]
           S2N_CHB_LIST_ELEMENT_BYTES) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(SPECL [`wire:int64`; `hcs:int16 list`; `0`; `s:armstate`]
           S2N_CHB_LIST_ELEMENT_BYTES) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0]]);;

(* ------------------------------------------------------------------------- *)
(* Transport of the pieces of the memory across a register-only step         *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_ABL_SAME = prove
 (`!(s:armstate) (s':armstate) pc l.
     read memory s' = read memory s /\ aligned_bytes_loaded s pc l
     ==> aligned_bytes_loaded s' pc l`,
  REWRITE_TAC[aligned_bytes_loaded; bytes_loaded; READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_CHRG_ALLBLK_SAME = prove
 (`!(s:armstate) (s':armstate) blocks (cont:int64#num->num).
     read memory s' = read memory s /\
     ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks
     ==> ALL (\blk. read (memory :> bytes blk) s' = cont blk) blocks`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* the 8-bit read at 162 of the entry contents is kept by the parse *)
let S2N_CHRG_KEEP162 = prove
 (`!c0e c0. s2n_elp_bytes_gcc13_O2 c0 162 1734 =
            s2n_elp_bytes_gcc13_O2 c0e 162 1734
     ==> s2n_elp_bytes_gcc13_O2 c0 162 1 = s2n_elp_bytes_gcc13_O2 c0e 162 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c0:num`; `162`; `1734`; `0`; `1`] S2N_CHRG_ELP_ELP) THEN
  MP_TAC(SPECL [`c0e:num`; `162`; `1734`; `0`; `1`] S2N_CHRG_ELP_ELP) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_CHRG_ADD_NZ = prove
 (`!conn:int64. ~(conn = word 0) /\ val conn + 4280 <= 2 EXP 64
     ==> ~(word_add conn (word 2808) = word 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add conn (word 2808):int64) = val conn + 2808`
    ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `2808 MOD 2 EXP 64 = 2808` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num` o
    check (fun th -> try rand(concl th) = `word 0:int64` with Failure _ ->
      false)) THEN
  ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC);;

(* ========================================================================= *)
(* Premise 4: the precondition of the process at the call                    *)
(* ========================================================================= *)

let s2n_chrg_prem4 = s2n_chrg_prem 4;;
let (s2n_chrg_p4_vars,s2n_chrg_p4_body) = strip_forall s2n_chrg_prem4;;
let (s2n_chrg_p4_hyp,s2n_chrg_p4_concl) = dest_imp s2n_chrg_p4_body;;

let s2n_chrg_trace = ref false;;
let s2n_chrg_tr msg = if !s2n_chrg_trace then Printf.printf "G4: %s\n%!" msg;;

(* a conversion of a numeral inequality *)
let s2n_chrg_arith t = EQT_ELIM(NUM_REDUCE_CONV t);;

let s2n_chrg_glue4 (ant_th:thm) (hyp_th:thm) : thm =
  let ss = `s:armstate` and s1 = `s1:armstate` in
  let ants = CONJUNCTS ant_th and hs = CONJUNCTS hyp_th in
  let allf = hs @ ants in
  let ft tm =
    try find (fun th -> aconv (concl th) tm) allf
    with Failure _ -> failwith ("glue4: missing " ^ s2n_chrg_short 200 tm) in
  let at_s1 t = subst [s1,ss] t in
  s2n_chrg_tr "start";
  (* the frame of the first segment keeps the memory *)
  let fx_th = ft (mk_comb(mk_comb(s2n_chrg_fx,ss),s1)) in
  let memeq = MP (SPECL [ss;s1] (CONJUNCT1 S2N_CHRG_REGS_MEM)) fx_th in
  let memcong = MP (SPECL [ss;s1] S2N_CHRG_MEMCONG) memeq in
  let tr (th:thm) =
    (* read (memory :> c) s = v  ==>  read (memory :> c) s1 = v *)
    let c = rand(rand(rator(lhand(concl th)))) in
    TRANS (ISPEC c memcong) th in
  (* the call registers at s1 *)
  let call = map (fun t -> ft (at_s1 t)) s2n_chrg_call_regs in
  s2n_chrg_tr "call regs";
  (* the pieces at s *)
  let pieces_s = map ft s2n_chrg_pieces in
  let abl_th = el 0 pieces_s and blocks_th = el 6 pieces_s in
  let abl_s1 = MP (SPECL [ss;s1;`word pc:int64`;`s2n_tls_libs2n_gcc13_O2_mc`]
                          S2N_CHRG_ABL_SAME) (CONJ memeq abl_th) in
  let blocks_s1 =
    MP (SPECL [ss;s1;`blocks:(int64#num)list`;`cont:int64#num->num`]
               S2N_CHRG_ALLBLK_SAME) (CONJ memeq blocks_th) in
  let pieces_s1 =
    [abl_s1] @ map tr (butlast(tl pieces_s)) @ [blocks_s1] in
  s2n_chrg_tr "pieces";
  (* the guard of the atoms *)
  let g_th = ft s2n_chrg_g_atoms in
  let atoms_th = MP (SPEC s1 g_th) (end_itlist CONJ pieces_s1) in
  let atoms_s1 = CONJUNCTS atoms_th in
  s2n_chrg_tr "atoms";
  (* the connection and the message at s1 *)
  let conn_s1 = tr (ft s2n_chrg_conn_c0) in
  let pbytes_s1 = tr (ft s2n_chrg_pbytes_fact) in
  s2n_chrg_tr "conn and message";
  (* the heap of the carved model *)
  let heap_eq = ft `heap_repr2 = alloc_ib_repr (heap_repr:H->armstate->bool)
                      (live:H->(int64#num)list) p (val(word_sub (wc:int32)
                        rc))` in
  let model = ft `allocator_model regions align (heap_repr:H->armstate->bool)
                    (live:H->(int64#num)list) alloc free` in
  let h2_s = ft s2n_chrg_heap2_fact in
  let h2_unf = REWRITE_RULE[heap_eq; alloc_ib_repr] h2_s in
  let (hr_s,mem_s) = CONJ_PAIR h2_unf in
  let hr_s1 = MP (SPECL [`regions:(int64#num)list`;`align:num`;
                  `heap_repr:H->armstate->bool`;`live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`;`free:H->int64->H`;`h2:H`;ss;s1]
                  S2N_CHRG_HEAP_SAME) (CONJ model (CONJ hr_s memeq)) in
  let h2_s1_goal = subst [s1,ss] s2n_chrg_heap2_fact in
  let h2_s1 =
    EQ_MP (SYM(REWRITE_CONV[heap_eq; alloc_ib_repr] h2_s1_goal))
          (CONJ hr_s1 mem_s) in
  s2n_chrg_tr "heap";
  (* the fields of the connection read through the bytes of its contents *)
  let crds = CONJUNCTS S2N_CHRG_CRD in
  let crd idx size k =
    MP (SPECL [`conn:int64`;`c0:num`;s1;mk_small_numeral k] (el idx crds))
       (CONJ conn_s1 (s2n_chrg_arith (mk_comb(mk_comb(`(<=):num->num->bool`,
          mk_comb(mk_comb(`(+):num->num->num`,mk_small_numeral k),
                  mk_small_numeral size)),`4280`)))) in
  let kf64 off nm = ft (mk_eq(mk_comb(`word:num->int64`,
      list_mk_comb(`s2n_elp_bytes_gcc13_O2`,[`c0:num`;mk_small_numeral
        off;`8`])),
      nm)) in
  let config_s1 = TRANS (crd 0 8 8) (kf64 8 `config:int64`) in
  let override_s1 = TRANS (crd 0 8 16) (kf64 16 `override:int64`) in
  let sec_s1 = TRANS (crd 0 8 176) (kf64 176 `sec:int64`) in
  s2n_chrg_tr "fields";
  (* the session version byte kept from the entry *)
  let parsed_th = ft s2n_chrg_parsed_tm in
  let unf = REWRITE_RULE[S2N_CHV2_PARSED; S2N_CHV2_PARSE_KEEP; ALL] parsed_th
    in
  let unfs = CONJUNCTS unf in
  let keep162 = find (fun th -> aconv (concl th)
      `s2n_elp_bytes_gcc13_O2 (c0:num) 162 1734 =
       s2n_elp_bytes_gcc13_O2 (c0e:num) 162 1734`) unfs in
  let keep1 = MP (SPECL [`c0e:num`;`c0:num`] S2N_CHRG_KEEP162) keep162 in
  let path162 = ft `word(s2n_elp_bytes_gcc13_O2 (c0e:num) 162 1):byte =
    (sv0:byte)` in
  let sv0_c0 = TRANS (AP_TERM `word:num->byte` keep1) path162 in
  let sv0_s1 = TRANS (crd 3 1 162) sv0_c0 in
  s2n_chrg_tr "sv0";
  (* the message: the bytes of the parts and the bounds *)
  let dec = ft `s2n_get_client_hello_gcc13_O2 (l:byte list) =
      SOME(ClientHello (hv:int16) (hr:byte list) (hsid:byte list)
             (hcs:int16 list) (hcm:byte list) (hes:tls_exts option),
           (hrest:byte list))` in
  let msg = MP (SPECL [`l:byte list`;`p:int64`;`hv:int16`;`hr:byte list`;
                  `hsid:byte list`;`hcs:int16 list`;`hcm:byte list`;
                  `hes:tls_exts option`;`hrest:byte list`;s1;
                  `val(word_sub (wc:int32) rc)`] S2N_CHRG_MSG_PARTS)
               (CONJ dec pbytes_s1) in
  let msgs = CONJUNCTS msg in
  s2n_chrg_tr "msg";
  let sid_bytes = el 0 msgs and suites_bytes = el 1 msgs
  and meth_bytes = el 2 msgs and ext_all = el 3 msgs
  and sid_le = el 4 msgs and cm_le = el 5 msgs and cs_le = el 6 msgs
  and cs_ge = el 7 msgs in
  (* the wire of the suites *)
  let kwire = ft `word(s2n_elp_bytes_gcc13_O2 (c0:num) 3512 8):int64 =
    (wire:int64)` in
  let kcsz = ft `word(s2n_elp_bytes_gcc13_O2 (c0:num) 3520 4):int32 =
    (csz:int32)` in
  let wf = MP (SPECL [`c0e:num`;`c0:num`;`p:int64`;`val(word_sub (wc:int32)
    rc)`;
                 `wc:int32`;`fl8:byte`;`hv:int16`;`hr:byte list`;
                 `hsid:byte list`;`hcs:int16 list`;`hcm:byte list`;
                 `hes:tls_exts option`;`wire:int64`;`csz:int32`]
                S2N_CHRG_WIRE_FACTS)
              (CONJ parsed_th (CONJ kwire kcsz)) in
  let (wire_eq,csz_eq) = CONJ_PAIR wf in
  let suites_wire = REWRITE_RULE[GSYM wire_eq] suites_bytes in
  let e_el = ft `!k. k < LENGTH (hcs:int16 list) ==> (e:num->int16) k = EL k
    hcs` in
  let v_el = ft `(v:int16) = EL 0 (hcs:int16 list)` in
  let wsca = MP (SPECL [`wire:int64`;`hcs:int16 list`;`csz:int32`;
                   `e:num->int16`;`v:int16`;s1] S2N_CHRG_WIRE_SCA)
                (end_itlist CONJ [suites_wire; e_el; v_el; cs_ge; cs_le;
                  csz_eq]) in
  let (wsca1,wsca2) = CONJ_PAIR wsca in
  s2n_chrg_tr "wire";
  (* the extensions: hes is SOME es *)
  let ne = ft `~((hes:tls_exts option) = NONE)` in
  let ex_es = DISJ_CASES (ISPEC `hes:tls_exts option` (cases "option"))
      (CONTR `?es:tls_exts. (hes:tls_exts option) = SOME es`
         (MP (NOT_ELIM ne) (ASSUME `(hes:tls_exts option) = NONE`)))
      (ASSUME `?es:tls_exts. (hes:tls_exts option) = SOME es`) in
  let es = `es:tls_exts` in
  let hes_eq = ASSUME `(hes:tls_exts option) = SOME es` in
  let fields_th = find (fun th -> try fst(dest_const(repeat rator (concl th)))
    =
      "S2N_CHV2_FIELDS" with Failure _ -> false) unfs in
  let fields_unf = CONJUNCTS(REWRITE_RULE[S2N_CHV2_FIELDS] fields_th) in
  let pel_all = last fields_unf in
  let pel_c0 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (MP (SPEC es pel_all) hes_eq)
    in
  let base = `word_add p (word (40 + LENGTH (hsid:byte list) +
                2 * LENGTH (hcs:int16 list) + LENGTH (hcm:byte list))):int64`
                  in
  let arith k m = s2n_chrg_arith (mk_comb(mk_comb(`(<=):num->num->bool`,
        mk_comb(mk_comb(`(+):num->num->num`,mk_small_numeral k),
                mk_small_numeral m)),`4280`)) in
  let pel_eqv = MP (SPECL [`conn:int64`;`c0:num`;s1;`2808`;base;es]
                          S2N_CHRG_PEL_EQV) (CONJ conn_s1 (arith 2808 704)) in
  let pel_s1 = EQ_MP (SYM pel_eqv) pel_c0 in
  let tab_bytes = MP (SPECL [`conn:int64`;`c0:num`;s1;`2808`;`704`]
                           S2N_CHRG_BYTES_EQV) (CONJ conn_s1 (arith 2808 704))
                             in
  s2n_chrg_tr "table";
  let e0 = ft (el 0 s2n_chrg_e_conjs) and e1 = ft (el 1 s2n_chrg_e_conjs)
  and e2 = ft (el 2 s2n_chrg_e_conjs) in
  let pt_eq = TAC_PROOF(([("a",e0);("b",e1);("c",e2)],
      `(pt:num) = s2n_elp_bytes_gcc13_O2 (c0:num) 2808 704`),
    REWRITE_TAC[e2; e1; e0] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[S2N_CHRG_SPLICE_OUT1; ARITH]) in
  s2n_chrg_tr "pt";
  let ext_part = MP (SPEC es ext_all) hes_eq in
  let (ext_bytes,ext_bound) = CONJ_PAIR ext_part in
  let ext_lt32 = TAC_PROOF(([("a",ext_bound)],
      `LENGTH(tls_list tls_extension (es:tls_exts)) < 2 EXP 32`),
    MP_TAC(ISPEC `word_sub (wc:int32) rc` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC) in
  s2n_chrg_tr "ext bounds";
  let nz_th = MP (SPEC `conn:int64` S2N_CHRG_ADD_NZ)
      (CONJ (ft `~(conn:int64 = word 0)`) (ft `val (conn:int64) + 4280 <= 2 EXP
        64`)) in
  let kimp = find (fun th -> let c = concl th in is_imp c &&
      aconv (lhand c) `~(word_add (conn:int64) (word 2808) = word 0)`) ants in
  s2n_chrg_tr "kimp";
  let pnz_th = ft `~(p:int64 = word 0)` in
  let kk = CONJUNCTS (MP (MP kimp nz_th) pnz_th) in
  s2n_chrg_tr "kk";
  let kj_all = find (fun th -> match concl th with
      Comb(Const("!",_),Abs(v,b)) -> v = `j:num` && is_imp b &&
         s2n_chrg_has_str (string_of_term (concl th)) "MEM (iana j)"
    | _ -> false) kk in
  let dj_all = ft `!j. j < n ==> (d:num->byte list) j = S2N_CHV2_EXTD hes
    ((iana:num->int16) j)` in
  s2n_chrg_tr "kj, dj";
  let a73_s1 = el 73 atoms_s1 in
  let t11 = el 11 (map at_s1 s2n_chrg_pg_pre_i_conjs) in
  s2n_chrg_tr "t11 term";
  let (jv,t11b) = dest_forall t11 in
  let (_,t11body) = dest_imp t11b in
  s2n_chrg_tr "t11 parts";
  let per_j j =
    let jn = ASSUME (mk_comb(mk_comb(`(<):num->num->bool`,j),`n:num`)) in
    let a6 = CONJUNCTS (MP (SPEC j a73_s1) jn) in
    s2n_chrg_tr "a6";
    let kj = CONJUNCTS (MP (SPEC j kj_all) jn) in
    s2n_chrg_tr "kj";
    let mem_j = find (fun th -> try fst(dest_const(rator(rator(concl th)))) =
      "MEM"
                                with Failure _ -> false) kj in
    let ed_j = MP (SPECL [`word_add conn (word 2808):int64`;base;es;s1;
                    `s2n_elp_bytes_gcc13_O2 (c0:num) 2808 704`;
                    mk_comb(`iana:num->int16`,j)] S2N_CHRG_ED_FACT)
      (end_itlist CONJ [pel_s1; tab_bytes; ext_bytes; ext_lt32; mem_j]) in
    s2n_chrg_tr "ed_j";
    let ed_j' = REWRITE_RULE[SYM pt_eq] ed_j in
    let d_j = REWRITE_RULE[hes_eq] (MP (SPEC j dj_all) jn) in
    s2n_chrg_tr "d_j";
    let a7 = TRANS ed_j' (SYM d_j) in
    s2n_chrg_tr "a7";
    let body = s2n_chrg_build t11body (a6 @ [a7]) in
    DISCH (concl jn) body in
  let t11_th = GEN jv (per_j jv) in
  s2n_chrg_tr "t11";
  let table = call @ pieces_s1 @ [conn_s1; h2_s1; pbytes_s1] @ atoms_s1 @
              [config_s1; override_s1; sec_s1; sv0_s1; wsca1; wsca2; t11_th] in
  let result = s2n_chrg_build s2n_chrg_p4_concl table in
  s2n_chrg_tr "built";
  CHOOSE (es,ex_es) result;;

let S2N_CHRG_GLUE4 = prove(s2n_chrg_glue_stmt s2n_chrg_prem4,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun ant_th ->
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun hyp_th -> ACCEPT_TAC (s2n_chrg_glue4 ant_th hyp_th))));;

(* ------------------------------------------------------------------------- *)
(* A region apart from the frame of the process keeps its bytes              *)
(* ------------------------------------------------------------------------- *)

(* a region kept by each of four consecutive frames is kept by their
   sequence *)
let S2N_CHRG_SEQ4_PRES = prove
 (`!(c:(armstate,A)component) R1 R2 R3 R4.
     (!s s'. R1 s s' ==> read c s' = read c s) /\
     (!s s'. R2 s s' ==> read c s' = read c s) /\
     (!s s'. R3 s s' ==> read c s' = read c s) /\
     (!s s'. R4 s s' ==> read c s' = read c s)
     ==> !s s'. (R1 ,, R2 ,, R3 ,, R4) s s' ==> read c s' = read c s`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let S2N_CHRG_FY_KEEPS = prove
 (`!(a:int64) (k:num) (stackpointer:int64) (conn:int64) (sec:int64)
    (tlsb:int64) (ka:int64) (kl:num) (regions2:(int64#num)list)
    (s1:armstate) (s2:armstate).
     ALL (nonoverlapping (a,k))
       [word_sub stackpointer (word 65760),65760; stackpointer,64; conn,4280;
        sec,8; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (a,k)) regions2 /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
      MAYCHANGE
       [memory :> bytes (word_sub stackpointer (word 65760),65760);
        memory :> bytes (stackpointer,64); memory :> bytes (conn,4280);
        memory :> bytes (sec,8); memory :> bytes (tlsb,36);
        memory :> bytes (ka,kl)] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) regions2)) s1 s2
     ==> read (memory :> bytes(a,k)) s2 = read (memory :> bytes(a,k)) s1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s s':armstate. MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI s s'
      ==> read (memory :> bytes((a:int64),(k:num))) s' =
          read (memory :> bytes(a,k)) s` ASSUME_TAC THENL
   [S2N_CHRG_KEEP_FRAME_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s s':armstate. MAYCHANGE [X18; X19; X20; X29; X30; SP] s s'
      ==> read (memory :> bytes((a:int64),(k:num))) s' =
          read (memory :> bytes(a,k)) s` ASSUME_TAC THENL
   [S2N_CHRG_KEEP_FRAME_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s s':armstate.
      MAYCHANGE
       [memory :> bytes (word_sub stackpointer (word 65760),65760);
        memory :> bytes (stackpointer,64); memory :> bytes (conn,4280);
        memory :> bytes (sec,8); memory :> bytes (tlsb,36);
        memory :> bytes (ka,kl)] s s'
      ==> read (memory :> bytes((a:int64),(k:num))) s' =
          read (memory :> bytes(a,k)) s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:int64`; `k:num`;
      `[word_sub (stackpointer:int64) (word 65760),65760;
        (stackpointer:int64),64; (conn:int64),4280; (sec:int64),8;
        (tlsb:int64),36; (ka:int64),(kl:num)]`]
      (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
    REWRITE_TAC[MAP] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s s':armstate. MAYCHANGE (MAP (\r. memory :> bytes r) regions2) s s'
      ==> read (memory :> bytes((a:int64),(k:num))) s' =
          read (memory :> bytes(a,k)) s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:int64`; `k:num`; `regions2:(int64#num)list`]
      (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th4 -> FIRST_X_ASSUM(fun th3 -> FIRST_X_ASSUM(fun th2 ->
    FIRST_X_ASSUM(fun th1 ->
      FIRST_ASSUM(fun fr ->
        if (try fst(dest_const(rator(rator(rator(rator(concl fr)))))) = ",,"
            with Failure _ -> false)
        then ACCEPT_TAC(MP (SPECL [`s1:armstate`;`s2:armstate`]
               (CONV_RULE(DEPTH_CONV ETA_CONV)
                 (MATCH_MP S2N_CHRG_SEQ4_PRES
                    (CONJ th1 (CONJ th2 (CONJ th3 th4)))))) fr)
        else NO_TAC))))));;

(* ========================================================================= *)
(* The regions kept by the frame of the process                              *)
(* ========================================================================= *)

let S2N_CHRG_MEM_LIVE2 = prove
 (`!(live:H->(int64#num)list) (h:H) (h2:H) (p:int64) (n:num) (cdata:int64)
    (q:int64) (m:num).
     live h2 = CONS (p,n) (FILTER (\(q:int64,m:num). ~(q = cdata)) (live h)) /\
     MEM (q,m) (live h) /\ ~(q = cdata)
     ==> MEM (q,m) (live h2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MEM] THEN DISJ2_TAC THEN
  REWRITE_TAC[MEM_FILTER] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHRG_MEM_REST = prove
 (`!(live:H->(int64#num)list) (h:H) (cdata:int64) (q:int64) (m:num).
     MEM (q,m) (live h) /\ ~(q = cdata)
     ==> MEM (q,m) (FILTER (\(q:int64,m:num). ~(q = cdata)) (live h))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MEM_FILTER] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let s2n_chrg_fyl =
  `[word_sub (stackpointer:int64) (word 65760),65760; (stackpointer:int64),64;
    (conn:int64),4280; (sec:int64),8; (tlsb:int64),36; (ka:int64),(kl:num)]`;;

let s2n_chrg_ff (ant_th:thm) (heap_th:thm) (s:term) : thm list =
  let ants = CONJUNCTS ant_th in
  let ft tm =
    try find (fun th -> aconv (concl th) tm) ants
    with Failure _ -> failwith ("ff: missing " ^ s2n_chrg_short 200 tm) in
  let model = ft `allocator_model regions align (heap_repr:H->armstate->bool)
                    (live:H->(int64#num)list) alloc free` in
  let heap_eq = ft `heap_repr2 = alloc_ib_repr (heap_repr:H->armstate->bool)
                      (live:H->(int64#num)list) p (val(word_sub (wc:int32)
                        rc))` in
  let h2_unf = REWRITE_RULE[heap_eq; alloc_ib_repr] heap_th in
  let (hr_s,mem_p) = CONJ_PAIR h2_unf in
  let live_eq = ft `(live:H->(int64#num)list) (h2:H) =
      CONS (p:int64,val(word_sub (wc:int32) rc))
           (FILTER (\(q:int64,n:num). ~(q = (cdata:int64))) (live (h:H)))` in
  let reg2_eq = ft `regions2 = alloc_ib_carve (p:int64) (val(word_sub
    (wc:int32) rc)) regions` in
  let blocks_th = ft `!b:int64#num. MEM b (blocks:(int64#num)list)
                       ==> MEM b ((live:H->(int64#num)list) h) /\ ~(FST b =
                         cdata:int64)` in
  let sec_nz = ft `~(sec:int64 = word 0)` in
  let sec_blk = MP (ft `~(sec:int64 = word 0) ==> MEM (sec,952)
    (blocks:(int64#num)list)`) sec_nz in
  let (sec_live,sec_cd0) = CONJ_PAIR (MP (SPEC `(sec:int64,952)` blocks_th)
    sec_blk) in
  let sec_cd = REWRITE_RULE[FST] sec_cd0 in
  let mem_sec = MP (SPECL [`live:H->(int64#num)list`;`h:H`;`h2:H`;`p:int64`;
                           `val(word_sub (wc:int32) rc)`;`cdata:int64`;
                           `sec:int64`;`952`] S2N_CHRG_MEM_LIVE2)
                   (end_itlist CONJ [live_eq;sec_live;sec_cd]) in
  let mem_rest = MP (SPECL [`live:H->(int64#num)list`;`h:H`;`cdata:int64`;
                            `sec:int64`;`952`] S2N_CHRG_MEM_REST)
                    (CONJ sec_live sec_cd) in
  s2n_chrg_tr "ff: live";
  let pn = `val(word_sub (wc:int32) rc)` in
  let la b bn c k l allp cont mem =
    MP (SPECL
      [`regions:(int64#num)list`;`align:num`;`heap_repr:H->armstate->bool`;
               `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
               `free:H->int64->H`;
               `h2:H`;s;b;bn;c;k;l] S2N_CHRG_LIVE_APART)
       (end_itlist CONJ [model;hr_s;mem;cont;allp]) in
  let n12 = el 12 ants and n20 = el 20 ants and n57 = el 57 ants in
  let l12 = rand(rator(concl n12)) and l20 = rand(rator(concl n20))
  and l57 = rand(rator(concl n57)) in
  let cont_sec = MP (SPECL [`sec:int64`;`8`;`952`] S2N_ERGA_CONTAINED_SAME)
                    (s2n_chrg_arith `8 <= 952`) in
  let cont_p = ISPECL [`p:int64`;`val(word_sub (wc:int32) rc)`] CONTAINED_REFL
    in
  let sec_a = map (fun (l,a) -> la `sec:int64` `952` `sec:int64` `8` l a
    cont_sec mem_sec)
                [l12,n12; l20,n20; l57,n57] in
  let p_a = map (fun (l,a) -> la `p:int64` pn `p:int64` pn l a cont_p mem_p)
                [l12,n12; l20,n20; l57,n57] in
  s2n_chrg_tr "ff: apart";
  (* p and sec *)
  let live_facts = CONJUNCT1 (REWRITE_RULE[allocator_model] model) in
  let pw = CONJUNCT1(CONJUNCT2(MP (SPECL [`h2:H`;s] live_facts) hr_s)) in
  let pw' = REWRITE_RULE[live_eq; PAIRWISE] pw in
  s2n_chrg_tr ("ff: pw' = " ^ s2n_chrg_short 300 (concl pw'));
  let all_p = CONJUNCT1 pw' in
  s2n_chrg_tr ("ff: all_p = " ^ s2n_chrg_short 300 (concl all_p));
  let p_sec952 = MP (SPEC `(sec:int64,952)` (GEN_REWRITE_RULE I [GSYM ALL_MEM]
    all_p)) mem_rest in
  let sec_p = MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cont_sec p_sec952) in
  s2n_chrg_tr "ff: p sec";
  (* the context for the arithmetic tactic *)
  let nono_facts = filter (fun th -> s2n_chrg_has_str (string_of_term (concl
    th)) "nonoverlapping"
      && not (is_forall (concl th)) && not (is_imp (concl th))) ants in
  let expand th = CONJUNCTS(REWRITE_RULE[ALL; ALLPAIRS] th) in
  let facts = flat (map expand nono_facts) @ flat (map expand (sec_a @ p_a)) @
    [sec_p] in
  let asl = map (fun th -> ("a",th)) facts in
  let pair r f =
    TAC_PROOF((asl,
      mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,r),f)),
              NONOVERLAPPING_TAC) in
  let fyl_items = dest_list s2n_chrg_fyl in
  let all_fyl r =
    let ths = map (fun f -> pair r f) fyl_items in
    EQ_MP (SYM (REWRITE_CONV[ALL]
      (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        mk_comb(`nonoverlapping:int64#num->int64#num->bool`,r)),
        s2n_chrg_fyl))))
          (end_itlist CONJ ths) in
  let img = `(word pc:int64,846976)` in
  let sav = `(word_add (stackpointer:int64) (word 64),32)` in
  let pb = `(p:int64,val(word_sub (wc:int32) rc))` in
  let i_fyl = all_fyl img in
  s2n_chrg_tr "ff: image";
  let s_fyl = all_fyl sav in
  s2n_chrg_tr "ff: saved";
  let p_fyl = all_fyl pb in
  s2n_chrg_tr "ff: message";
  (* the carved regions *)
  let w0 = CONJUNCT1(REWRITE_RULE[ALLPAIRS] (el 66 ants)) in
  let pos_th = MP (SPECL [`wc:int32`;`rc:int32`] S2N_CHRG_POS_SUB)
                  (ft `~((wc:int32) = rc)`) in
  let live_facts_th = MP (SPECL [`regions:(int64#num)list`;`align:num`;
          `heap_repr:H->armstate->bool`;`live:H->(int64#num)list`;
          `alloc:H->num->int64#H`;`free:H->int64->H`;`h2:H`;s;`p:int64`;pn]
          ALLOC_IB_LIVE_FACTS)
        (end_itlist CONJ [model; w0; pos_th; hr_s; mem_p]) in
  let bound_th = el 2 (CONJUNCTS live_facts_th) in
  let carve_pre = end_itlist CONJ [w0; pos_th; bound_th] in
  let carve_all single_allp lst =
    (* single_allp: ALLPAIRS nonoverlapping [R] regions *)
    let th = MP (SPECL [`p:int64`;pn;`regions:(int64#num)list`;lst]
      ALLOC_IB_CARVE_ALLPAIRS)
                (CONJ w0 (CONJ pos_th (CONJ bound_th single_allp))) in
    REWRITE_RULE[ALLPAIRS; GSYM reg2_eq] th in
  let allp_of r all_th =
    EQ_MP (SYM (REWRITE_CONV[ALLPAIRS] (list_mk_comb(
      `ALLPAIRS:(int64#num->int64#num->bool) -> (int64#num)list ->
       (int64#num)list -> bool`,
        [`nonoverlapping:int64#num->int64#num->bool`;
          mk_list([r],`:int64#num`);
         `regions:(int64#num)list`])))) all_th in
  let i_all = CONJUNCT1(CONJUNCT2(REWRITE_RULE[ALLPAIRS] n12)) in
  s2n_chrg_tr "ff: carve";
  let i_reg2 = carve_all (allp_of img i_all) (mk_list([img],`:int64#num`)) in
  let s_reg2 = carve_all n57 l57 in
  let p_reg2 = MP (SPECL [`p:int64`;pn;`regions:(int64#num)list`;`p:int64`;pn]
                         ALLOC_IB_CARVE_INSIDE)
                  (CONJ w0 (CONJ pos_th (CONJ bound_th cont_p))) in
  let p_reg2' = REWRITE_RULE[GSYM reg2_eq] p_reg2 in
  [i_fyl; i_reg2; s_fyl; s_reg2; p_fyl; p_reg2'];;

(* the facts, once as a theorem *)
let S2N_CHRG_FF =
  let ss = `s:armstate` in
  let heap_t = subst [ss,`s:armstate`] s2n_chrg_heap2_fact in
  let hyp = mk_conj(s2n_chrg_tp_ant,heap_t) in
  let c = ASSUME hyp in
  let ths = s2n_chrg_ff (CONJUNCT1 c) (CONJUNCT2 c) ss in
  GENL (s2n_chrg_tvars @ [ss]) (DISCH hyp (end_itlist CONJ ths));;

let s2n_chrg_ff_use (ant_th:thm) (heap_th:thm) (s:term) : thm list =
  CONJUNCTS (MP (SPECL (s2n_chrg_tvars @ [s]) S2N_CHRG_FF)
                (CONJ ant_th heap_th));;

(* ========================================================================= *)
(* Facts that hold in every leaf of a tree of conjunctions and cases         *)
(* ========================================================================= *)

let S2N_CHRG_EXISTS_IMP = prove
 (`!(P:A->bool) q. (!x. P x ==> q) ==> ((?x. P x) ==> q)`,
  MESON_TAC[]);;

let S2N_CHRG_DISJ_IMP = prove
 (`!p q r. (p ==> r) /\ (q ==> r) ==> ((p \/ q) ==> r)`,
  MESON_TAC[]);;

let S2N_CHRG_COND_IMP = prove
 (`!c a1 a2 r. (a1 ==> r) /\ (a2 ==> r) ==> ((if c then a1 else a2) ==> r)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* |- a ==> g, where g holds in each leaf of the tree a *)
let rec s2n_chrg_extract1 (a:term) (g:term) : thm =
  if aconv a g then DISCH a (ASSUME a)
  else if is_conj a then
    let (a1,a2) = dest_conj a in
    (try let th = s2n_chrg_extract1 a1 g in
         IMP_TRANS (DISCH a (CONJUNCT1 (ASSUME a))) th
     with Failure _ ->
         let th = s2n_chrg_extract1 a2 g in
         IMP_TRANS (DISCH a (CONJUNCT2 (ASSUME a))) th)
  else if is_exists a then
    let (x,b) = dest_exists a in
    if free_in x g then failwith "extract1: bound variable in the goal" else
    let th = s2n_chrg_extract1 b g in
    MATCH_MP S2N_CHRG_EXISTS_IMP (GEN x th)
  else if is_disj a then
    let (a1,a2) = dest_disj a in
    MATCH_MP S2N_CHRG_DISJ_IMP (CONJ (s2n_chrg_extract1 a1 g)
      (s2n_chrg_extract1 a2 g))
  else if is_cond a then
    let (c,(a1,a2)) = dest_cond a in
    MATCH_MP (ISPEC c S2N_CHRG_COND_IMP)
      (CONJ (s2n_chrg_extract1 a1 g) (s2n_chrg_extract1 a2 g))
  else failwith "extract1: no leaf";;

(* ========================================================================= *)
(* A structural prover of implications a ==> b between formulas of the same  *)
(* shape (conjunctions, disjunctions, quantifiers, conditionals), where the *)
(* atoms of b are proved from those of a and the assumptions by a tactic.    *)
(* ========================================================================= *)

let S2N_CHRG_MONO_COND = prove
 (`!c a1 a2 b1 b2.
     (a1 ==> b1) /\ (a2 ==> b2)
     ==> ((if c then a1 else a2) ==> (if c then b1 else b2))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let s2n_chrg_kind t =
  if is_conj t then "conj" else if is_disj t then "disj"
  else if is_exists t then "exists" else if is_forall t then "forall"
  else if is_cond t then "cond" else if is_imp t then "imp"
  else if is_neg t then "neg" else "atom";;

(* the global assumptions of the goal are used by the atom prover; the *)
(* hypotheses of the result are those of the atom proofs and a               *)
let rec s2n_chrg_mono (atom_tac: tactic) (gasl: (string*thm) list)
                      (a:term) (b:term) : thm =
  if aconv a b then DISCH a (ASSUME a)
  else if b = `T` then DISCH a TRUTH
  else
    match s2n_chrg_kind b with
      "conj" ->
        let as_ = conjuncts a in
        let a_th = ASSUME a in
        let a_ths = CONJUNCTS a_th in
        let pairs = zip as_ a_ths in
        let prove_one bj =
          match (try Some(snd(find (fun (ai,_) -> aconv ai bj) pairs))
                 with Failure _ -> None) with
            Some th -> th
          | None ->
              if s2n_chrg_kind bj <> "atom" then
                (try
                  tryfind (fun (ai,thi) ->
                    if s2n_chrg_kind ai <> s2n_chrg_kind bj then failwith
                      "kind"
                    else MP (s2n_chrg_mono atom_tac gasl ai bj) thi) pairs
                 with Failure _ ->
                   (* a compound conjunct of b proved from the atoms of a *)
                   let ctx = map (fun (ai,thi) -> ("f",ASSUME ai)) pairs in
                   let th = TAC_PROOF((ctx @ gasl, bj), atom_tac) in
                   itlist (fun (ai,thi) acc -> PROVE_HYP thi acc) pairs th)
              else
                let ctx = map (fun (ai,thi) -> ("f",ASSUME ai)) pairs in
                let th = TAC_PROOF((ctx @ gasl, bj), atom_tac) in
                itlist (fun (ai,thi) acc -> PROVE_HYP thi acc) pairs th in
        let rec build bt =
          if is_conj bt then
            let (l,r) = dest_conj bt in CONJ (build l) (build r)
          else prove_one bt in
        DISCH a (build b)
    | "exists" ->
        let (y,b1) = dest_exists b in
        let (x,a1) = dest_exists a in
        let a1' = vsubst [y,x] a1 in
        let th = s2n_chrg_mono atom_tac gasl a1' b1 in
        MATCH_MP MONO_EXISTS (GEN y th)
    | "disj" ->
        let (b1,b2) = dest_disj b and (a1,a2) = dest_disj a in
        MATCH_MP MONO_OR (CONJ (s2n_chrg_mono atom_tac gasl a1 b1)
                               (s2n_chrg_mono atom_tac gasl a2 b2))
    | "cond" ->
        let (c,(b1,b2)) = dest_cond b in
        let (c',(a1,a2)) = dest_cond a in
        if not(aconv c c') then failwith "mono: conditions differ" else
        MATCH_MP (ISPEC c S2N_CHRG_MONO_COND)
          (CONJ (s2n_chrg_mono atom_tac gasl a1 b1)
                (s2n_chrg_mono atom_tac gasl a2 b2))
    | _ ->
        (* an atom: prove b from a *)
        DISCH a (TAC_PROOF(((("f",ASSUME a)::gasl), b), atom_tac));;

(* ========================================================================= *)
(* Premise 5: the precondition of the epilogue                               *)
(* ========================================================================= *)

let S2N_CHRG_ABL_KEEP = prove
 (`!(s:armstate) (s':armstate) pc l.
     aligned_bytes_loaded s pc l /\
     read (memory :> bytes(pc,LENGTH l)) s' =
     read (memory :> bytes(pc,LENGTH l)) s
     ==> aligned_bytes_loaded s' pc l`,
  REWRITE_TAC[aligned_bytes_loaded; bytes_loaded; READ_BYTELIST_EQ_BYTES] THEN
  MESON_TAC[]);;

let S2N_CHRG_BYTES64_KEEP = prove
 (`!(a:int64) (b:int64) (c:num) (stackpointer:int64) (conn:int64) (sec:int64)
    (tlsb:int64) (ka:int64) (kl:num) (regions2:(int64#num)list)
    (s1:armstate) (s2:armstate).
     contained (a,8) (b,c) /\
     ALL (nonoverlapping (b,c))
       [word_sub stackpointer (word 65760),65760; stackpointer,64; conn,4280;
        sec,8; tlsb,36; ka,kl] /\
     ALL (nonoverlapping (b,c)) regions2 /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
      MAYCHANGE
       [memory :> bytes (word_sub stackpointer (word 65760),65760);
        memory :> bytes (stackpointer,64); memory :> bytes (conn,4280);
        memory :> bytes (sec,8); memory :> bytes (tlsb,36);
        memory :> bytes (ka,kl)] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) regions2)) s1 s2
     ==> read (memory :> bytes64 a) s2 = read (memory :> bytes64 a) s1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `8`; `stackpointer:int64`; `conn:int64`;
                `sec:int64`; `tlsb:int64`; `ka:int64`; `kl:num`;
                `regions2:(int64#num)list`; `s1:armstate`; `s2:armstate`]
         S2N_CHRG_FY_KEEPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_ERGA_ALL_CONTAINED THEN
      MAP_EVERY EXISTS_TAC [`b:int64`; `c:num`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_ERGA_ALL_CONTAINED THEN
      MAP_EVERY EXISTS_TAC [`b:int64`; `c:num`] THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN SIMP_TAC[]]);;

let S2N_CHRG_SAVED_CONT = prove
 (`!(sp:int64) i. i + 8 <= 32
     ==> contained (word_add sp (word (64 + i)),8) (word_add sp (word 64),32)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`word_add (sp:int64) (word 64)`; `i:num`; `8`; `32`]
         S2N_CHRG_CONT_OFF) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ARITH_RULE `32 < 2 EXP 64`) THEN ASM_ARITH_TAC;
    REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]]);;

let s2n_chrg_prem5 = s2n_chrg_prem 5;;
let (s2n_chrg_p5_vars,s2n_chrg_p5_body) = strip_forall s2n_chrg_prem5;;
let (s2n_chrg_p5_hyp,s2n_chrg_p5_concl) = dest_imp s2n_chrg_p5_body;;

let s2n_chrg_glue5 (ant_th:thm) (hyp_th:thm) : thm =
  let ss = `s:armstate` and s1 = `s1:armstate` and s2 = `s2:armstate` in
  let (p_th,r1) = CONJ_PAIR hyp_th in
  let (qx_th,r2) = CONJ_PAIR r1 in
  let (fx_th,r3) = CONJ_PAIR r2 in
  let (qy_th,fy_th) = CONJ_PAIR r3 in
  let ps = CONJUNCTS p_th in
  let fp tm = try find (fun th -> aconv (concl th) tm) ps
              with Failure _ -> failwith ("glue5: missing " ^ s2n_chrg_short
                200 tm) in
  let memeq = MP (SPECL [ss;s1] (CONJUNCT1 S2N_CHRG_REGS_MEM)) fx_th in
  let memcong = MP (SPECL [ss;s1] S2N_CHRG_MEMCONG) memeq in
  let tr (th:thm) =
    let c = rand(rand(rator(lhand(concl th)))) in
    TRANS (ISPEC c memcong) th in
  s2n_chrg_tr "g5 start";
  let heap_th = fp s2n_chrg_heap2_fact in
  let ff = s2n_chrg_ff_use ant_th heap_th ss in
  let (i_fyl,i_reg2,s_fyl,s_reg2) = (el 0 ff, el 1 ff, el 2 ff, el 3 ff) in
  s2n_chrg_tr "g5 ff";
  let mc = `s2n_tls_libs2n_gcc13_O2_mc` in
  let abl_s = fp `aligned_bytes_loaded (s:armstate) (word pc:int64)
    s2n_tls_libs2n_gcc13_O2_mc` in
  let abl_s1 = MP (SPECL [ss;s1;`word pc:int64`;mc] S2N_CHRG_ABL_SAME)
                  (CONJ memeq abl_s) in
  let keep_code = MP (SPECL [`word pc:int64`;`846976`;`stackpointer:int64`;
        `conn:int64`;`sec:int64`;`tlsb:int64`;`ka:int64`;`kl:num`;
        `regions2:(int64#num)list`;s1;s2] S2N_CHRG_FY_KEEPS)
      (end_itlist CONJ [i_fyl;i_reg2;fy_th]) in
  let keep_code' = REWRITE_RULE[GSYM LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC]
    keep_code in
  let abl_s2 = MP (SPECL [s1;s2;`word pc:int64`;mc] S2N_CHRG_ABL_KEEP)
                  (CONJ abl_s1 keep_code') in
  s2n_chrg_tr "g5 code";
  (* the saved registers: kept by the frame, with their addresses *)
  let saved_ths = map (fun (off,j) ->
      let fact = fp (el j (map (subst [ss,`s:armstate`]) s2n_chrg_saved3)) in
      let addr = rand(rand(rand(rator(lhand(concl fact))))) in
      let cont = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
        (MP (SPECL [`stackpointer:int64`; mk_small_numeral off]
          S2N_CHRG_SAVED_CONT)
            (s2n_chrg_arith (mk_comb(mk_comb(`(<=):num->num->bool`,
               mk_comb(mk_comb(`(+):num->num->num`,mk_small_numeral
                 off),`8`)),`32`)))) in
      let kp = MP (SPECL [addr; `word_add (stackpointer:int64) (word 64)`;
        `32`;
                          `stackpointer:int64`; `conn:int64`; `sec:int64`;
                          `tlsb:int64`; `ka:int64`; `kl:num`;
                          `regions2:(int64#num)list`; s1; s2]
                            S2N_CHRG_BYTES64_KEEP)
                  (end_itlist CONJ [cont; s_fyl; s_reg2; fy_th]) in
      TRANS kp (tr fact)) [(0,0);(8,1);(16,2)] in
  s2n_chrg_tr "g5 saved";
  (* the registers at the return of the process *)
  let qy_c = concl qy_th in
  let regs_tm = map (fun t -> vsubst [s2,`s:armstate`] t)
   [`read PC s = word (pc + 338312)`;
    `read SP s = word_add (stackpointer:int64) (word 64)`;
    `read X30 s = word (pc + 338312):int64`; `read X19 s = (conn:int64)`;
    `read X20 s = (x20_init:int64)`;
    `read X29 s = word_add (stackpointer:int64) (word 64)`] in
  let regs_ths = map (fun g -> MP (s2n_chrg_extract1 qy_c g) qy_th) regs_tm in
  s2n_chrg_tr "g5 regs";
  let table = [abl_s2] @ regs_ths @ [REFL `read X0 (s2:armstate)`] @ saved_ths
    in
  let result = s2n_chrg_build s2n_chrg_p5_concl table in
  s2n_chrg_tr "g5 built";
  result;;

let S2N_CHRG_GLUE5 = prove(s2n_chrg_glue_stmt s2n_chrg_prem5,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun ant_th ->
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun hyp_th -> ACCEPT_TAC (s2n_chrg_glue5 ant_th hyp_th))));;

(* ========================================================================= *)
(* Premise 6: the postcondition of the tail                                  *)
(* ========================================================================= *)

let s2n_chrg_prem6 = s2n_chrg_prem 6;;
let (s2n_chrg_p6_vars,s2n_chrg_p6_body) = strip_forall s2n_chrg_prem6;;
let (s2n_chrg_p6_hyp,s2n_chrg_p6_concl) = dest_imp s2n_chrg_p6_body;;

let s2n_chrg_norm_conv = REWRITE_CONV[S2N_CHV2_PIECES;
  s2n_prch_sc_post_gcc13_O2];;

let s2n_chrg_chr_body = snd(dest_abs s2n_chrg_c_post);;
let (s2n_chrg_chr_c0,s2n_chrg_chr_c1) = dest_conj s2n_chrg_chr_body;;
let (s2n_chrg_chr_err,s2n_chrg_chr_succ) = dest_disj s2n_chrg_chr_c1;;
let (s2n_chrg_succ_vars,s2n_chrg_succ_body) = strip_exists s2n_chrg_chr_succ;;
let s2n_chrg_succ_conjs = conjuncts s2n_chrg_succ_body;;

let s2n_chrg_exists_intro vs body th =
  let rec go = function
      [] -> th
    | v::rest ->
        let inner = go rest in
        let ex_tm = mk_exists(v, list_mk_exists(rest, body)) in
        EXISTS (ex_tm,v) inner in
  go vs;;

let s2n_chrg_glue6 (ant_th:thm) (hyp_th:thm) : thm =
  let ss = `s:armstate` and s1 = `s1:armstate` and s2 = `s2:armstate`
  and s3 = `s3:armstate` in
  let ants = CONJUNCTS ant_th in
  let ft tm = try find (fun th -> aconv (concl th) tm) ants
              with Failure _ -> failwith ("glue6: missing " ^ s2n_chrg_short
                200 tm) in
  let (p_th,r1) = CONJ_PAIR hyp_th in
  let (qx_th,r2) = CONJ_PAIR r1 in
  let (fx_th,r3) = CONJ_PAIR r2 in
  let (qy_th,r4) = CONJ_PAIR r3 in
  let (fy_th,r5) = CONJ_PAIR r4 in
  let (qz_th,fz_th) = CONJ_PAIR r5 in
  let ps = CONJUNCTS p_th in
  let fp tm = try find (fun th -> aconv (concl th) tm) ps
              with Failure _ -> failwith ("glue6: missing in P: " ^
                s2n_chrg_short 200 tm) in
  s2n_chrg_tr "g6 start";
  let memeq1 = MP (SPECL [ss;s1] (CONJUNCT1 S2N_CHRG_REGS_MEM)) fx_th in
  let memcong1 = MP (SPECL [ss;s1] S2N_CHRG_MEMCONG) memeq1 in
  let memeq3 = MP (SPECL [s2;s3] (CONJUNCT2 S2N_CHRG_REGS_MEM)) fz_th in
  let memcong3 = MP (SPECL [s2;s3] S2N_CHRG_MEMCONG) memeq3 in
  let comp_of th = rand(rand(rator(lhand(concl th)))) in
  let tr1 th = TRANS (ISPEC (comp_of th) memcong1) th in
  (* the parts of the postcondition of the process *)
  let (pg0,pg1') = CONJ_PAIR qy_th in
  let (pg1,pg2') = CONJ_PAIR pg1' in
  let (pg2,pg3) = CONJ_PAIR pg2' in
  s2n_chrg_tr "g6 parts";
  (* the message is kept *)
  let heap_th = fp s2n_chrg_heap2_fact in
  let ff = s2n_chrg_ff_use ant_th heap_th ss in
  let (p_fyl,p_reg2) = (el 4 ff, el 5 ff) in
  let pn = `val(word_sub (wc:int32) rc)` in
  let keep_p = MP (SPECL
    [`p:int64`;pn;`stackpointer:int64`;`conn:int64`;`sec:int64`;
        `tlsb:int64`;`ka:int64`;`kl:num`;`regions2:(int64#num)list`;s1;s2]
        S2N_CHRG_FY_KEEPS) (end_itlist CONJ [p_fyl;p_reg2;fy_th]) in
  let pbytes_s = fp s2n_chrg_pbytes_fact in
  let pb_unf = REWRITE_RULE[READ_BYTELIST_EQ_BYTES] (tr1 pbytes_s) in
  let (pb_len,pb_bytes1) = CONJ_PAIR pb_unf in
  let pb_bytes2 = TRANS keep_p pb_bytes1 in
  let pb_bytes3 = TRANS (ISPEC `bytes(p:int64,val(word_sub (wc:int32) rc))`
    memcong3)
                        pb_bytes2 in
  let pbytes_s3 =
    EQ_MP (SYM (SPECL [`p:int64`;`S2N_CHV2_ERASED (l:byte list)`;pn;s3]
                      READ_BYTELIST_EQ_BYTES)) (CONJ pb_len pb_bytes3) in
  s2n_chrg_tr "g6 message";
  (* the key store region of the library *)
  let m1 = `m1:num` in
  let kt3 = `exists m1. read (memory :> bytes (ka:int64,kl:num)) (s3:armstate)
    = m1 /\
                       (ko:num->K) m1 = ko m` in
  let kbody2 = ASSUME `read (memory :> bytes (ka:int64,kl:num)) (s2:armstate) =
    m1 /\
                       (ko:num->K) m1 = ko m` in
  let (k1,k2) = CONJ_PAIR kbody2 in
  let k1' = TRANS (ISPEC `bytes(ka:int64,kl:num)` memcong3) k1 in
  let key_s3 = CHOOSE (m1,pg2) (EXISTS (kt3,m1) (CONJ k1' k2)) in
  s2n_chrg_tr "g6 keys";
  (* the heap *)
  let heap_eq = ft `heap_repr2 = alloc_ib_repr (heap_repr:H->armstate->bool)
                      (live:H->(int64#num)list) p (val(word_sub (wc:int32)
                        rc))` in
  let model = ft `allocator_model regions align (heap_repr:H->armstate->bool)
                    (live:H->(int64#num)list) alloc free` in
  let h1 = `hh:H` in
  let hbody2 = ASSUME `(heap_repr2:H->armstate->bool) hh (s2:armstate) /\
      (forall b. MEM b (blocks:(int64#num)list) ==> MEM b
        ((live2:H->(int64#num)list) hh))` in
  let (hr2,bl2) = CONJ_PAIR hbody2 in
  let (hr,mem1) = CONJ_PAIR (REWRITE_RULE[heap_eq; alloc_ib_repr] hr2) in
  let hr3 = MP (SPECL [`regions:(int64#num)list`;`align:num`;
                  `heap_repr:H->armstate->bool`;`live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`;`free:H->int64->H`;h1;s2;s3]
                  S2N_CHRG_HEAP_SAME) (CONJ model (CONJ hr memeq3)) in
  let hr2' = EQ_MP (SYM (REWRITE_CONV[heap_eq; alloc_ib_repr]
                          `(heap_repr2:H->armstate->bool) hh (s3:armstate)`))
                   (CONJ hr3 mem1) in
  let ht3 = `exists h1. (heap_repr2:H->armstate->bool) h1 (s3:armstate) /\
      (forall b. MEM b (blocks:(int64#num)list) ==> MEM b
        ((live2:H->(int64#num)list) h1))` in
  let heap_s3 = CHOOSE (h1,pg0) (EXISTS (ht3,h1) (CONJ hr2' bl2)) in
  s2n_chrg_tr "g6 heap";
  (* the blocks that are kept *)
  let kept_t3 = `S2N_CHV2_KEPT (blocks:(int64#num)list) (cont:int64#num->num)
    (sec:int64) (s3:armstate)` in
  let kept_eq = REWRITE_CONV[S2N_CHV2_KEPT; memcong3] kept_t3 in
  let kept_s3 = EQ_MP (SYM kept_eq) (REWRITE_RULE[S2N_CHV2_KEPT] pg1) in
  s2n_chrg_tr "g6 kept";
  (* the tree of the postcondition: mono with the registers of the epilogue *)
  let a_tm = concl pg3 in
  let b_tm = vsubst [s3,`s:armstate`] (last s2n_chrg_succ_conjs) in
  let a_eq = s2n_chrg_norm_conv a_tm in
  let b_eq0 = s2n_chrg_norm_conv b_tm in
  let b_eq1 = REWRITE_CONV[memcong3] (rand(concl b_eq0)) in
  let a_n = rand(concl a_eq) and b_n = rand(concl b_eq1) in
  s2n_chrg_tr "g6 normalised";
  let qzs = CONJUNCTS qz_th in
  let gasl = map (fun th -> ("r",th)) qzs in
  let atom_tac = FIRST [FIRST_ASSUM ACCEPT_TAC;
                        ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV] in
  let mono_th = s2n_chrg_mono atom_tac gasl a_n b_n in
  s2n_chrg_tr "g6 mono";
  let tree_s3 = EQ_MP (SYM (TRANS b_eq0 b_eq1)) (MP mono_th (EQ_MP a_eq pg3))
    in
  s2n_chrg_tr "g6 tree";
  (* the post *)
  let succ_s3 = map (vsubst [s3,`s:armstate`]) s2n_chrg_succ_conjs in
  let table = ants @
     [pbytes_s3; heap_s3; kept_s3; tree_s3] in
  let body3 = vsubst [s3,`s:armstate`] s2n_chrg_succ_body in
  let succ_th = s2n_chrg_build body3 table in
  let succ_ex = s2n_chrg_exists_intro s2n_chrg_succ_vars body3 succ_th in
  s2n_chrg_tr "g6 success";
  let err3 = vsubst [s3,`s:armstate`] s2n_chrg_chr_err in
  let post_th = CONJ key_s3 (DISJ2 err3 succ_ex) in
  s2n_chrg_tr "g6 built";
  post_th;;

let S2N_CHRG_GLUE6 = prove(s2n_chrg_glue_stmt s2n_chrg_prem6,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun ant_th ->
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun hyp_th -> ACCEPT_TAC (s2n_chrg_glue6 ant_th hyp_th))));;

(* ------------------------------------------------------------------------- *)
(* The frame of the process inside the frame of the tail                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_MAP_SUBSUMED = prove
 (`!(L1:(int64#num)list) (L2:(int64#num)list).
     (!x. EX (contained (x,1)) L1 ==> EX (contained (x,1)) L2)
     ==> MAYCHANGE (MAP (\r. memory :> bytes r) L1) subsumed
         MAYCHANGE (MAP (\r. memory :> bytes r) L2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[subsumed] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ALLOC_IB_MAYCHANGE_NARROW THEN
  EXISTS_TAC `L1:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_CHRG_SUB1 = prove
 (`!(sp:int64). contained (word_sub sp (word 65760),65760)
                         (word_sub sp (word 65760),65856)`,
  GEN_TAC THEN MATCH_MP_TAC S2N_ERGA_CONTAINED_SAME THEN ARITH_TAC);;

let S2N_CHRG_SUB2 = prove
 (`!(sp:int64). contained (sp,64) (word_sub sp (word 65760),65856)`,
  GEN_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (sp:int64) (word_sub sp (word 65760)) =
                         word 65760`; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHRG_FRAME_LIST_SUB = prove
 (`!(sp:int64) (conn:int64) (sec:int64) (tlsb:int64) (ka:int64) (kl:num).
     MAYCHANGE [memory :> bytes (word_sub sp (word 65760),65760);
                memory :> bytes (sp,64); memory :> bytes (conn,4280);
                memory :> bytes (sec,8); memory :> bytes (tlsb,36);
                memory :> bytes (ka,kl)] subsumed
     MAYCHANGE [memory :> bytes (word_sub sp (word 65760),65856);
                memory :> bytes (conn,4280); memory :> bytes (sec,8);
                memory :> bytes (tlsb,36); memory :> bytes (ka,kl)]`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL
   [`[word_sub (sp:int64) (word 65760),65760; (sp:int64),64; (conn:int64),4280;
      (sec:int64),8; (tlsb:int64),36; (ka:int64),(kl:num)]`;
    `[word_sub (sp:int64) (word 65760),65856; (conn:int64),4280; (sec:int64),8;
      (tlsb:int64),36; (ka:int64),(kl:num)]`] S2N_CHRG_MAP_SUBSUMED) THEN
  REWRITE_TAC[MAP] THEN DISCH_THEN MATCH_MP_TAC THEN
  GEN_TAC THEN REWRITE_TAC[EX] THEN
  MESON_TAC[CONTAINED_TRANS; S2N_CHRG_SUB1; S2N_CHRG_SUB2]);;

(* ========================================================================= *)
(* Premise 7: the frames of the three pieces are inside the frame of the     *)
(* tail                                                                      *)
(* ========================================================================= *)

let s2n_chrg_prem k = el k s2n_chrg_seq3_prems;;
let s2n_chrg_prem7 = s2n_chrg_prem 7;;
let (s2n_chrg_p7_vars,s2n_chrg_p7_body) = strip_forall s2n_chrg_prem7;;
let (s2n_chrg_p7_hyp,s2n_chrg_p7_concl) = dest_imp s2n_chrg_p7_body;;

let s2n_chrg_glue7 (ant_th:thm) (hyp_th:thm) : thm =
  let ss = `s:armstate` and s1 = `s1:armstate` and s2 = `s2:armstate`
  and s3 = `s3:armstate` in
  let ants = CONJUNCTS ant_th in
  let ft tm = try find (fun th -> aconv (concl th) tm) ants
              with Failure _ -> failwith ("glue7: missing " ^ s2n_chrg_short
                200 tm) in
  let (p_th,r1) = CONJ_PAIR hyp_th in
  let (fx_th,r2) = CONJ_PAIR r1 in
  let (fy_th,fz_th) = CONJ_PAIR r2 in
  let ps = CONJUNCTS p_th in
  let fp tm = try find (fun th -> aconv (concl th) tm) ps
              with Failure _ -> failwith ("glue7: missing in P: " ^
                s2n_chrg_short 200 tm) in
  s2n_chrg_tr "g7 start";
  let heap_th = fp s2n_chrg_heap2_fact in
  let model = ft `allocator_model regions align (heap_repr:H->armstate->bool)
                    (live:H->(int64#num)list) alloc free` in
  let heap_eq = ft `heap_repr2 = alloc_ib_repr (heap_repr:H->armstate->bool)
                      (live:H->(int64#num)list) p (val(word_sub (wc:int32)
                        rc))` in
  let reg2_eq = ft `regions2 = alloc_ib_carve (p:int64) (val(word_sub
    (wc:int32) rc)) regions` in
  let (hr_s,mem_p) = CONJ_PAIR (REWRITE_RULE[heap_eq; alloc_ib_repr] heap_th)
    in
  let pn = `val(word_sub (wc:int32) rc)` in
  let w0 = CONJUNCT1(REWRITE_RULE[ALLPAIRS] (el 66 ants)) in
  let pos_th = MP (SPECL [`wc:int32`;`rc:int32`] S2N_CHRG_POS_SUB)
                  (ft `~((wc:int32) = rc)`) in
  let live_facts_th = MP (SPECL [`regions:(int64#num)list`;`align:num`;
          `heap_repr:H->armstate->bool`;`live:H->(int64#num)list`;
          `alloc:H->num->int64#H`;`free:H->int64->H`;`h2:H`;ss;`p:int64`;pn]
          ALLOC_IB_LIVE_FACTS)
        (end_itlist CONJ [model; w0; pos_th; hr_s; mem_p]) in
  let bound_th = el 2 (CONJUNCTS live_facts_th) in
  let x = `x:int64` in
  let ex2 = `EX (contained (x:int64,1)) (regions2:(int64#num)list)` in
  let reg_sub = GEN x (DISCH ex2
     (MP (SPECL [`p:int64`;pn;`regions:(int64#num)list`;x;`1`]
                ALLOC_IB_EX_CARVE_REGIONS)
         (end_itlist CONJ [w0;pos_th;bound_th;
                           REWRITE_RULE[reg2_eq] (ASSUME ex2)]))) in
  s2n_chrg_tr "g7 regions";
  let f = s2n_chrg_tp_frame in
  let idem_th = S2N_ERGA_FRAME_IDEMPOT_RULE f in
  let asl = map (fun th -> ("a",th)) ants @ [("rs",reg_sub)] in
  let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm;f]),
                         S2N_ERGA_ALLOC_SUBSUMED_TAC idem_th) in
  let subx = sub s2n_chrg_fx in
  s2n_chrg_tr "g7 sub x";
  let suby =
    let dest_seq tm = match tm with
        Comb(Comb(Const(",,",_),a),b) -> (a,b) | _ -> failwith "dest_seq" in
    let (a1,r1) = dest_seq s2n_chrg_fy in
    let (a2,r2) = dest_seq r1 in
    let (m1,m2) = dest_seq r2 in
    let (a1',r1') = dest_seq f in
    let (a2',r2') = dest_seq r1' in
    let (m1',m2') = dest_seq r2' in
    ignore (a1',a2',m1',m2');
    let m1sub = SPECL
      [`stackpointer:int64`;`conn:int64`;`sec:int64`;`tlsb:int64`;
                       `ka:int64`;`kl:num`] S2N_CHRG_FRAME_LIST_SUB in
    let m2sub = MP (SPECL
      [`regions2:(int64#num)list`;`regions:(int64#num)list`]
                          S2N_CHRG_MAP_SUBSUMED) reg_sub in
    MATCH_MP SUBSUMED_SEQ (CONJ (ISPEC a1 SUBSUMED_REFL)
      (MATCH_MP SUBSUMED_SEQ (CONJ (ISPEC a2 SUBSUMED_REFL)
        (MATCH_MP SUBSUMED_SEQ (CONJ m1sub m2sub))))) in
  s2n_chrg_tr "g7 sub y";
  let subz = sub s2n_chrg_fz in
  s2n_chrg_tr "g7 subs";
  let trans = MATCH_MP S2N_CHRG_FRAME_TRANS idem_th in
  let ap sub_th a b th = MP (SPECL [a;b] (REWRITE_RULE[subsumed] sub_th)) th in
  let f1 = ap subx ss s1 fx_th and f2 = ap suby s1 s2 fy_th
  and f3 = ap subz s2 s3 fz_th in
  let f13 = MP (SPECL [ss;s2;s3] trans)
               (CONJ (MP (SPECL [ss;s1;s2] trans) (CONJ f1 f2)) f3) in
  f13;;

let S2N_CHRG_GLUE7 = prove(s2n_chrg_glue_stmt s2n_chrg_prem7,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun ant_th ->
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun hyp_th -> ACCEPT_TAC (s2n_chrg_glue7 ant_th hyp_th))));;

(* ------------------------------------------------------------------------- *)
(* The tail T_proc.                                                          *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The tail T_proc, from the glue lemmas                                     *)
(* ========================================================================= *)

let S2N_CHRG_TPROC = prove(s2n_chrg_tproc_stmt,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC s2n_chrg_seq3_inst THEN
  FIRST_ASSUM(fun ant_th ->
    let g k = MP (SPECL s2n_chrg_tvars k) ant_th in
    REPEAT CONJ_TAC THENL
     (map (fun th -> ACCEPT_TAC (g th))
        [S2N_CHRG_GLUE0; S2N_CHRG_GLUE1; S2N_CHRG_GLUE2; S2N_CHRG_GLUE3;
         S2N_CHRG_GLUE4; S2N_CHRG_GLUE5; S2N_CHRG_GLUE6; S2N_CHRG_GLUE7])));;

(* the instance of the tail at the junction *)
let s2n_chrg_tproc_th = S2N_CHRG_TPROC;;

let s2n_chrg_tproc_inst_th = SPECL s2n_chrg_tproc_vals s2n_chrg_tproc_th;;
let s2n_chrg_tproc_ant_i = conjuncts(lhand(concl s2n_chrg_tproc_inst_th));;

(* ------------------------------------------------------------------------- *)
(* The application of the tail, and the cases of the success path.           *)
(* ------------------------------------------------------------------------- *)


(* the application of the tail                                               *)
let S2N_CHRG_COMPOSE sv =
  S2N_ERGA_IDEMPOT_TAC THEN
  W(fun (asl,w) ->
    let lam = rand(rator w) in
    let (s',body) = dest_abs lam in
    let fsv = snd(dest_conj body) in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_CHRG_ALLOC_SUBSUMED_TAC idem_th) in
    let fth = MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th in
    let (_,[_;_;post_t;_]) = strip_comb (rand(concl s2n_chrg_tproc_inst_th)) in
    MATCH_MP_TAC S2N_CHRG_TAIL_LEMMA THEN
    EXISTS_TAC post_t THEN
    CONJ_TAC THENL [ACCEPT_TAC(MATCH_MP S2N_CHRG_FRAME_TRANS idem_th);
                    ALL_TAC] THEN
    CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC[S2N_CHRG_IMP_REFL; WORD_OR_0]
       THEN
       TRY(CONV_TAC(DEPTH_CONV WORD_RED_CONV));
      BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* the facts of the tail's antecedent that the start of the proof has        *)
(* simplified (the guarded implications whose antecedent is a case fact)     *)
(* and the heap of the carved block                                          *)
let S2N_CHRG_H2_EQ_TAC =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhs(concl th) = `h2:H` then SUBST1_TAC th
    else NO_TAC) THEN
  FIRST_ASSUM ACCEPT_TAC;;

let S2N_CHRG_ANT_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC;
         (DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
         S2N_CHRG_H2_EQ_TAC;
         (ASM_REWRITE_TAC[] THEN NO_TAC)];;

let S2N_CHRG_APPLY_TAIL sv =
  MP_TAC s2n_chrg_tproc_inst_th THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_CHRG_ANT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN
  DISCH_THEN(MP_TAC o SPEC sv) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; NO_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
        ASSUME_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] th)
    | _ -> NO_TAC) THEN
  S2N_CHRG_COMPOSE sv;;

let S2N_CHRG_JUNCTION_PRE sv eq_tac =
  S2N_CHRG_JBYTE sv eq_tac THEN
  S2N_CHRG_JSPLICE sv THEN
  S2N_CHRG_JPARSED THEN
  S2N_CHRG_JKFACTS THEN
  S2N_CHRG_JHEAP sv THEN
  S2N_CHRG_JHEAP2 sv THEN
  S2N_CHRG_JPBYTES sv;;

let S2N_CHRG_JUNCTION sv eq_tac =
  S2N_CHRG_JUNCTION_PRE sv eq_tac THEN S2N_CHRG_APPLY_TAIL sv;;

(* the equation of the byte in the case of a HelloRetryRequest *)
let S2N_CHRG_EQ_H =
  FIRST_ASSUM(fun th -> if (try lhs(concl th) = `fl8:byte` with Failure _ ->
    false)
    then REWRITE_TAC[th; ASSUME s2n_chrg_hrr_t; COND_CLAUSES; OR_CLAUSES]
    else NO_TAC) THEN CONV_TAC WORD_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The cases of the success path without a HelloRetryRequest                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_BIT1_255 = prove
 (`bit 1 (word 255:int32)`,
  REWRITE_TAC[BIT_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHRG_BIT1_16 = prove
 (`~bit 1 (word 16:int32)`,
  REWRITE_TAC[BIT_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let s2n_chrg_bit1_t = `bit 1 (fle:byte)`;;
let s2n_chrg_nbit1_t = `~bit 1 (fle:byte)`;;

let s2n_chrg_bit1_simps case_tm =
  S2N_CHRG_BITS @ [ASSUME case_tm; BIT_WORD_AND; BIT_WORD_OR;
                   S2N_CHRG_BIT1_255; S2N_CHRG_BIT1_16];;

(* N1: no HelloRetryRequest, bit 1 of the flags is set: the process is next  *)
let S2N_CHRG_CASE_N1 =
  S2N_CHRG_FLAGS_FACT_TAC s2n_chrg_nhrr_t THEN
  ARM_STEPS_TAC S2N_CHRG_EX (10--15) THEN
  S2N_CHRG_PC_SIMP3 (s2n_chrg_bit1_simps s2n_chrg_bit1_t);;

(* the byte of the flags is word_or fle 16 *)
let S2N_CHRG_EQ_N1 =
  FIRST_ASSUM(fun th -> if (try lhs(concl th) = `fl8:byte` with Failure _ ->
    false)
    then REWRITE_TAC[th; ASSUME s2n_chrg_nhrr_t; ASSUME s2n_chrg_bit1_t;
                     COND_CLAUSES; OR_CLAUSES]
    else NO_TAC) THEN
  CONV_TAC WORD_BLAST;;

(* the byte of the flags is (fle | 16) | 2 *)
let S2N_CHRG_EQ_N0 =
  FIRST_ASSUM(fun th -> if (try lhs(concl th) = `fl8:byte` with Failure _ ->
    false)
    then REWRITE_TAC[th; ASSUME s2n_chrg_nhrr_t; ASSUME s2n_chrg_nbit1_t;
                     COND_CLAUSES; OR_CLAUSES]
    else NO_TAC) THEN
  CONV_TAC WORD_BLAST;;

(* the callback of the configuration is NULL at any state with the same      *)
(* bytes of the configuration extent (the engine drops the fact at the call  *)
(* of the check)                                                             *)
let s2n_chrg_cb_guard =
  `!s:armstate.
     read (memory :> bytes(xa:int64,xl:num)) s = xv
     ==> read (memory :> bytes64(word_add (config:int64) (word 120))) s =
         word 0`;;

let S2N_CHRG_CB_AT sv =
  FIRST_ASSUM(fun g ->
    if concl g = s2n_chrg_cb_guard then
      MP_TAC(SPEC sv g) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]
    else NO_TAC);;

(* N0: no HelloRetryRequest, bit 1 of the flags is clear: the retry test     *)
(* (a call of s2n_handshake_type_check_tls13_flag) says no, the flag is set  *)
(* and the callback of the configuration is NULL                             *)
let S2N_CHRG_CASE_N0 =
  S2N_CHRG_FLAGS_FACT_TAC s2n_chrg_nhrr_t THEN
  ARM_STEPS_TAC S2N_CHRG_EX (10--15) THEN
  S2N_CHRG_PC_SIMP3 (s2n_chrg_bit1_simps s2n_chrg_nbit1_t) THEN
  ARM_STEPS_TAC S2N_CHRG_EX (16--19) THEN
  S2N_CHRG_CHECK_CALL 19 THEN
  S2N_CHRG_CHECK_X0 `s20:armstate` THEN
  ARM_STEPS_TAC S2N_CHRG_EX (21--26) THEN
  S2N_CHRG_CB_AT `s26:armstate` THEN
  ARM_STEPS_TAC S2N_CHRG_EX (27--28);;

(* ------------------------------------------------------------------------- *)
(* The guard of the atoms.                                                   *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The guard of the atoms: general lemmas on the covers of regions           *)
(* ========================================================================= *)

let S2N_CHRG_EX_APPEND = prove
 (`!(P:A->bool) l1 l2. EX P (APPEND l1 l2) <=> EX P l1 \/ EX P l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN
  ASM_REWRITE_TAC[APPEND; EX] THEN CONV_TAC TAUT);;

let S2N_CHRG_ALL_LOS = prove
 (`!(P:A->bool) (f:num->A) n.
     ALL P (list_of_seq f n) <=> (!i. i < n ==> P (f i))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_of_seq; ALL; ALL_APPEND; LT] THEN MESON_TAC[]);;

(* the contents agree on a region of a list of regions that agree *)
let S2N_CHRG_COV_AGREE = prove
 (`!(L:(int64#num)list) (a:int64) (k:num) (s:armstate) (s0:armstate).
     ALL (\p. read (memory :> bytes p) s = read (memory :> bytes p) s0) L /\
     EX (contained (a,k)) L
     ==> read (memory :> bytes(a,k)) s = read (memory :> bytes(a,k)) s0`,
  REPEAT GEN_TAC THEN SPEC_TAC(`L:(int64#num)list`,`L:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; EX] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`a:int64`; `k:num`; `FST(h:int64#num)`;
                   `SND(h:int64#num)`; `s:armstate`; `s0:armstate`]
                  S2N_CHRG_AGREE_SUB) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_CHRG_COV_SUB = prove
 (`!(L:(int64#num)list) (a:int64) (k:num) (b:int64) (n:num).
     contained (a,k) (b,n) /\ EX (contained (b,n)) L
     ==> EX (contained (a,k)) L`,
  REPEAT GEN_TAC THEN SPEC_TAC(`L:(int64#num)list`,`L:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL [`a:int64`; `k:num`; `b:int64`; `n:num`;
                   `FST(h:int64#num)`; `SND(h:int64#num)`] CONTAINED_TRANS)
                     THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the four forms of the reads of an atom *)
let S2N_CHRG_AG64 = prove
 (`!(L:(int64#num)list) (a:int64) (s:armstate) (s0:armstate).
     ALL (\p. read (memory :> bytes p) s = read (memory :> bytes p) s0) L /\
     EX (contained (a,8)) L
     ==> read (memory :> bytes64 a) s = read (memory :> bytes64 a) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_CHRG_COV_AGREE) THEN
  REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

let S2N_CHRG_AG32 = prove
 (`!(L:(int64#num)list) (a:int64) (s:armstate) (s0:armstate).
     ALL (\p. read (memory :> bytes p) s = read (memory :> bytes p) s0) L /\
     EX (contained (a,4)) L
     ==> read (memory :> bytes32 a) s = read (memory :> bytes32 a) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_CHRG_COV_AGREE) THEN
  REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

let S2N_CHRG_AG16 = prove
 (`!(L:(int64#num)list) (a:int64) (s:armstate) (s0:armstate).
     ALL (\p. read (memory :> bytes p) s = read (memory :> bytes p) s0) L /\
     EX (contained (a,2)) L
     ==> read (memory :> bytes16 a) s = read (memory :> bytes16 a) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_CHRG_COV_AGREE) THEN
  REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

let S2N_CHRG_AG8 = prove
 (`!(L:(int64#num)list) (a:int64) (s:armstate) (s0:armstate).
     ALL (\p. read (memory :> bytes p) s = read (memory :> bytes p) s0) L /\
     EX (contained (a,1)) L
     ==> read (memory :> bytes8 a) s = read (memory :> bytes8 a) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_CHRG_COV_AGREE) THEN
  REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

let S2N_CHRG_AGB = prove
 (`!(L:(int64#num)list) (a:int64) (n:num) (s:armstate) (s0:armstate).
     ALL (\p. read (memory :> bytes p) s = read (memory :> bytes p) s0) L /\
     EX (contained (a,n)) L
     ==> read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s0`,
  ACCEPT_TAC S2N_CHRG_COV_AGREE);;

(* the code of the image is the same at two states that have it loaded *)
let S2N_CHRG_ABL_AGREE = prove
 (`!(s:armstate) (s0:armstate) (pc:int64) l.
     aligned_bytes_loaded s pc l /\ aligned_bytes_loaded s0 pc l
     ==> read (memory :> bytes(pc,LENGTH l)) s =
         read (memory :> bytes(pc,LENGTH l)) s0`,
  REWRITE_TAC[aligned_bytes_loaded; bytes_loaded; READ_BYTELIST_EQ_BYTES] THEN
  MESON_TAC[]);;

(* the regions that the pieces cover *)
let s2n_chrg_covl =
  `APPEND [(word 0:int64),4096; (word pc:int64),libs2n_size;
           (word(pc + libs2n_data):int64),libs2n_data_size;
             (xa:int64),(xl:num)]
          (blocks:(int64#num)list)`;;

let S2N_CHRG_PIECES_AGREE = prove
 (`!(s:armstate) (s0:armstate) (pc:num) (xa:int64) (xl:num)
    (blocks:(int64#num)list) (cont:int64#num->num) (v0:num) (dv:num) (xv:num).
     aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
     aligned_bytes_loaded s0 (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
     read (memory :> bytes(word 0,4096)) s = v0 /\
     read (memory :> bytes(word 0,4096)) s0 = v0 /\
     read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s = dv /\
     read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s0 = dv /\
     read (memory :> bytes(xa,xl)) s = xv /\
     read (memory :> bytes(xa,xl)) s0 = xv /\
     ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
     ALL (\blk. read (memory :> bytes blk) s0 = cont blk) blocks
     ==> ALL (\p. read (memory :> bytes p) s = read (memory :> bytes p) s0)
         (APPEND [(word 0:int64),4096; (word pc:int64),libs2n_size;
                  (word(pc + libs2n_data):int64),libs2n_data_size;
                  (xa:int64),(xl:num)] blocks)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ALL_APPEND; ALL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`s:armstate`; `s0:armstate`; `word pc:int64`;
                  `s2n_tls_libs2n_gcc13_O2_mc`] S2N_CHRG_ABL_AGREE) THEN
    ASM_REWRITE_TAC[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN ASM_MESON_TAC[]]);;

(* the bytelist form *)
let S2N_CHRG_READ_BYTELIST = prove
 (`!(a:int64) n s. read (memory :> bytelist(a,n)) s =
                   bytelist_of_num n (read (memory :> bytes(a,n)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read]);;

let S2N_CHRG_AGBL = prove
 (`!(L:(int64#num)list) (a:int64) (n:num) (s:armstate) (s0:armstate).
     ALL (\p. read (memory :> bytes p) s = read (memory :> bytes p) s0) L /\
     EX (contained (a,n)) L
     ==> read (memory :> bytelist(a,n)) s = read (memory :> bytelist(a,n)) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_CHRG_COV_AGREE) THEN
  REWRITE_TAC[S2N_CHRG_READ_BYTELIST] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

(* a region of the writable data given by numbers *)
let S2N_CHRG_NUM_CONT = prove
 (`!pc c m. libs2n_data <= c /\ c + m <= libs2n_data + libs2n_data_size
     ==> contained (word(pc + c):int64,m)
                   (word(pc + libs2n_data),libs2n_data_size)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXISTS_TAC `(c - libs2n_data) + j` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_CHRG_TBL_BOUNDS = prove
 (`!i. i < 36
       ==> libs2n_data <= SND(EL i s2n_all_cipher_suites_gcc13_O2) /\
           SND(EL i s2n_all_cipher_suites_gcc13_O2) + 104 <=
           libs2n_data + libs2n_data_size`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[SND] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHRG_CONT_SELF = prove
 (`!(b:int64) k n. k <= n ==> contained (b,k) (b,n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `0`; `k:num`; `n:num`] S2N_CHRG_CONT_OFF) THEN
  REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN ACCEPT_TAC]);;


let S2N_CHRG_COV_DATA = prove
 (`!(pc:num) (c:num) (k:num) (xa:int64) (xl:num) (blocks:(int64#num)list).
     libs2n_data <= c /\ c + k <= libs2n_data + libs2n_data_size
     ==> EX (contained (word(pc + c):int64,k))
          (APPEND [(word 0:int64),4096; (word pc:int64),libs2n_size;
                   (word(pc + libs2n_data):int64),libs2n_data_size;
                   (xa:int64),(xl:num)] blocks)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `c:num`; `k:num`] S2N_CHRG_NUM_CONT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_CHRG_EX_APPEND; EX] THEN CONV_TAC TAUT);;

let S2N_CHRG_COV_STATICD = prove
 (`!(pc:num) (xa:int64) (xl:num) (blocks:(int64#num)list) (r:int64#num).
     S2N_CHV2_STATICD pc r
     ==> EX (contained r)
          (APPEND [(word 0:int64),4096; (word pc:int64),libs2n_size;
                   (word(pc + libs2n_data):int64),libs2n_data_size;
                   (xa:int64),(xl:num)] blocks)`,
  REWRITE_TAC[S2N_CHV2_STATICD; S2N_CHRG_EX_APPEND; EX] THEN
  CONV_TAC TAUT);;

let S2N_CHRG_COV_STATIC = prove
 (`!(pc:num) (xa:int64) (xl:num) (blocks:(int64#num)list) (r:int64#num).
     S2N_CHV2_STATIC pc r
     ==> EX (contained r)
          (APPEND [(word 0:int64),4096; (word pc:int64),libs2n_size;
                   (word(pc + libs2n_data):int64),libs2n_data_size;
                   (xa:int64),(xl:num)] blocks)`,
  REWRITE_TAC[S2N_CHV2_STATIC; S2N_CHRG_EX_APPEND; EX] THEN
  CONV_TAC TAUT);;

let S2N_CHRG_COV_FOREIGN = prove
 (`!(pc:num) (blocks:(int64#num)list) (sec:int64) (xa:int64) (xl:num)
    (r:int64#num).
     S2N_CHV2_FOREIGN pc blocks sec r
     ==> EX (contained r)
          (APPEND [(word 0:int64),4096; (word pc:int64),libs2n_size;
                   (word(pc + libs2n_data):int64),libs2n_data_size;
                   (xa:int64),(xl:num)] blocks)`,
  REWRITE_TAC[S2N_CHV2_FOREIGN; S2N_CHRG_EX_APPEND; EX] THEN
  CONV_TAC TAUT);;

let S2N_CHRG_COV_XA = prove
 (`!(pc:num) (xa:int64) (xl:num) (blocks:(int64#num)list) (r:int64#num).
     contained r (xa,xl)
     ==> EX (contained r)
          (APPEND [(word 0:int64),4096; (word pc:int64),libs2n_size;
                   (word(pc + libs2n_data):int64),libs2n_data_size;
                   (xa:int64),(xl:num)] blocks)`,
  REWRITE_TAC[S2N_CHRG_EX_APPEND; EX] THEN CONV_TAC TAUT);;

let S2N_CHRG_COV_BLK = prove
 (`!(pc:num) (xa:int64) (xl:num) (blocks:(int64#num)list) (b:int64#num).
     MEM b blocks
     ==> EX (contained b)
          (APPEND [(word 0:int64),4096; (word pc:int64),libs2n_size;
                   (word(pc + libs2n_data):int64),libs2n_data_size;
                   (xa:int64),(xl:num)] blocks)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHRG_EX_APPEND] THEN DISCH_TAC THEN
  DISJ2_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `b:int64#num` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`FST(b:int64#num)`; `SND(b:int64#num)`] CONTAINED_REFL) THEN
  REWRITE_TAC[PAIR]);;

(* ========================================================================= *)
(* The guard of the atoms: the evidence database and the transport           *)
(* ========================================================================= *)

let s2n_chrg_le_c = mk_const("<=",[]);;
let s2n_chrg_lt_c = mk_const("<",[]);;
let s2n_chrg_add_c = mk_const("+",[]);;
let s2n_chrg_mk_le a b = mk_comb(mk_comb(s2n_chrg_le_c,a),b);;
let s2n_chrg_mk_lt a b = mk_comb(mk_comb(s2n_chrg_lt_c,a),b);;
let s2n_chrg_mk_add a b = mk_comb(mk_comb(s2n_chrg_add_c,a),b);;

let s2n_chrg_ga_verbose = ref false;;
let s2n_chrg_ga_say s = if !s2n_chrg_ga_verbose then Printf.printf "GA: %s\n%!"
  s;;

let s2n_chrg_pcv = `pc:num`;;
let s2n_chrg_xav = `xa:int64`;;
let s2n_chrg_xlv = `xl:num`;;
let s2n_chrg_blv = `blocks:(int64#num)list`;;
let s2n_chrg_secv = `sec:int64`;;
let s2n_chrg_s_t = `s:armstate`;;
let s2n_chrg_s0_t = `s0:armstate`;;

let s2n_chrg_is_num_fact tm =
  match tm with
    Comb(Comb(Const(op,_),l),_) ->
      (op = "<" || op = "<=" || op = "=") &&
      (try type_of l = `:num` with Failure _ -> false)
  | _ -> false;;

let s2n_chrg_ga_arith facts goal =
  let nf = filter (fun th -> s2n_chrg_is_num_fact (concl th)) facts in
  if nf = [] then ARITH_RULE goal else
  let th = ARITH_RULE (mk_imp(list_mk_conj (map concl nf), goal)) in
  MP th (end_itlist CONJ nf);;

let rec s2n_chrg_prove_prem facts p =
  if is_conj p then
    CONJ (s2n_chrg_prove_prem facts (lhand p))
         (s2n_chrg_prove_prem facts (rand p))
  else
    try find (fun th -> aconv (concl th) p) facts
    with Failure _ ->
      if s2n_chrg_is_num_fact p then s2n_chrg_ga_arith facts p
      else failwith ("ga: premise not found: " ^ string_of_term p);;

(* the leaves of a theorem under quantifiers, premises and conjunctions *)
let rec s2n_chrg_leaves f th =
  let c = concl th in
  if is_forall c then
    let (v,_) = dest_forall c in
    map (GEN v) (s2n_chrg_leaves f (SPEC v th))
  else if is_imp c then
    let p = lhand c in
    map (DISCH p) (s2n_chrg_leaves f (MP th (ASSUME p)))
  else if is_conj c then
    s2n_chrg_leaves f (CONJUNCT1 th) @ s2n_chrg_leaves f (CONJUNCT2 th)
  else [f th];;

(* the cover facts: EX (contained r) L *)
let s2n_chrg_cov_region cc =
  match cc with
    Comb(Comb(Const("EX",_),Comb(Const("contained",_),r)),_) -> r
  | _ -> failwith "cov_region";;

let s2n_chrg_is_cov_entry th =
  let (_,b) = strip_forall (concl th) in
  let (_,cc) = splitlist dest_imp b in
  try ignore(s2n_chrg_cov_region cc); true with Failure _ -> false;;

(* the conditionals of a region: assume that the tested pointers are not
   NULL *)
let s2n_chrg_nz_cases th =
  let conds = find_terms is_cond (concl th) in
  if conds = [] then th else
  let eqs = setify(flat(map (fun c ->
    find_terms (fun t -> is_eq t && rand t = `word 0:int64`)
               (lhand(rator c))) conds)) in
  let eqs = filter (fun t -> is_eq t && rand t = `word 0:int64`) eqs in
  let ths = map (fun e -> ASSUME (mk_neg e)) eqs in
  let th' = REWRITE_RULE (ths @ [COND_CLAUSES; OR_CLAUSES; AND_CLAUSES]) th in
  itlist (fun e t -> DISCH (mk_neg e) t) eqs th';;

(* a leaf of the evidence as a cover fact *)
let s2n_chrg_conv_leaf th =
  let c = concl th in
  match c with
    Comb(Comb(Const("S2N_CHV2_STATICD",_),pcv),r) ->
      MP (SPECL [pcv; s2n_chrg_xav; s2n_chrg_xlv; s2n_chrg_blv; r]
                S2N_CHRG_COV_STATICD) th
  | Comb(Comb(Const("S2N_CHV2_STATIC",_),pcv),r) ->
      MP (SPECL [pcv; s2n_chrg_xav; s2n_chrg_xlv; s2n_chrg_blv; r]
                S2N_CHRG_COV_STATIC) th
  | Comb(Comb(Comb(Comb(Const("S2N_CHV2_FOREIGN",_),pcv),bl),sc),r) ->
      let th1 = s2n_chrg_nz_cases th in
      let rec conv th1 =
        match concl th1 with
          Comb(Comb(Const("==>",_),_),_) ->
            let p = lhand (concl th1) in
            DISCH p (conv (UNDISCH th1))
        | Comb(Comb(Comb(Comb(Const("S2N_CHV2_FOREIGN",_),pcv),bl),sc),r) ->
            MP (SPECL [pcv; bl; sc; s2n_chrg_xav; s2n_chrg_xlv; r]
                      S2N_CHRG_COV_FOREIGN) th1
        | _ -> th1 in
      conv th1
  | Comb(Comb(Const("MEM",_),b),bl) when bl = s2n_chrg_blv ->
      MP (SPECL [s2n_chrg_pcv; s2n_chrg_xav; s2n_chrg_xlv; bl; b]
                S2N_CHRG_COV_BLK) th
  | _ -> th;;

(* quantifiers first: p ==> !i. q becomes !i. p ==> q *)
let rec s2n_chrg_prenex th =
  let c = concl th in
  if is_forall c then
    let (v,_) = dest_forall c in GEN v (s2n_chrg_prenex (SPEC v th))
  else if is_imp c then
    let p = lhand c in
    let rec wrap th1 =
      if is_forall (concl th1) then
        let (v,_) = dest_forall (concl th1) in
        if vfree_in v p then failwith "prenex: capture"
        else GEN v (wrap (SPEC v th1))
      else DISCH p th1 in
    wrap (s2n_chrg_prenex (UNDISCH th))
  else th;;

let s2n_chrg_db_of th =
  filter s2n_chrg_is_cov_entry
    (map s2n_chrg_prenex (s2n_chrg_leaves s2n_chrg_conv_leaf th));;

(* ------------------------------------------------------------------------- *)
(* The cover of a region from the database                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_chrg_covl_tm =
  `APPEND [(word 0:int64),4096; (word pc:int64),libs2n_size;
           (word(pc + libs2n_data):int64),libs2n_data_size;
           (xa:int64),(xl:num)] (blocks:(int64#num)list)`;;

(* an entry of the database, its pattern variables renamed apart, matched   *)
(* at the pattern given by extract (of its base) against tgt, and its *)
(* premises discharged from the facts                                        *)
let s2n_chrg_inst_entry facts entry extract tgt =
  let (vs0,_) = strip_forall (concl entry) in
  let vs = map (fun v -> let (n,t) = dest_var v in mk_var(n ^ "_p",t)) vs0 in
  let lcs = frees (concl entry) in
  let th0 = SPECL vs entry in
  let (_,cc0) = splitlist dest_imp (concl th0) in
  let r0 = s2n_chrg_cov_region cc0 in
  let (b0,_) = dest_pair r0 in
  let inst = term_match lcs (extract b0) tgt in
  let th1 = INSTANTIATE_ALL inst th0 in
  (* the premises, matched against the facts when they have variables left *)
  let rec prems th =
    let c = concl th in
    if is_imp c then
      let p = lhand c in
      let fv = filter (fun v -> mem v vs) (frees p) in
      if fv = [] then prems (MP th (s2n_chrg_prove_prem facts p))
      else
        let (inst2,fact) =
          tryfind (fun f -> (term_match lcs p (concl f), f)) facts in
        prems (MP (INSTANTIATE_ALL inst2 th) fact)
    else th in
  let th2 = prems th1 in
  let (b1,n1) = dest_pair (s2n_chrg_cov_region (concl th2)) in
  (th2,b1,n1);;

let s2n_chrg_try_entry facts ta (cb,off) sz entry =
  let (th2,b1,n1) = s2n_chrg_inst_entry facts entry (fun b -> b) cb in
  if not (aconv b1 cb) then failwith "base" else
  let cont =
    if off = `0` then
      MP (SPECL [b1; sz; n1] S2N_CHRG_CONT_SELF)
         (s2n_chrg_ga_arith facts (s2n_chrg_mk_le sz n1))
    else
      let side = mk_conj(s2n_chrg_mk_le (s2n_chrg_mk_add off sz) n1,
                         s2n_chrg_mk_lt off `2 EXP 64`) in
      MP (SPECL [b1; off; sz; n1] S2N_CHRG_CONT_OFF)
         (s2n_chrg_ga_arith facts side) in
  MP (SPECL [s2n_chrg_covl_tm; ta; sz; b1; n1] S2N_CHRG_COV_SUB)
     (CONJ cont th2);;

(* the target is at a numeral offset o from a root r and the base of the     *)
(* entry at a smaller numeral offset from the same root                      *)
let s2n_chrg_try_entry3 facts ta sz entry =
  match ta with
    Comb(Comb(Const("word_add",_),r),Comb(Const("word",_),ofs))
      when is_numeral ofs ->
      let extract b0 =
        match b0 with
          Comb(Comb(Const("word_add",_),rp),Comb(Const("word",_),op))
            when is_numeral op && dest_numeral op <=/ dest_numeral ofs -> rp
        | _ -> failwith "extract" in
      let (th2,b1,n1) = s2n_chrg_inst_entry facts entry extract r in
      let op = (match b1 with
                  Comb(Comb(Const("word_add",_),_),Comb(Const("word",_),op)) ->
                    op
                | _ -> failwith "base3") in
      let rel = mk_numeral (dest_numeral ofs -/ dest_numeral op) in
      let side = mk_conj(s2n_chrg_mk_le (s2n_chrg_mk_add rel sz) n1,
                         s2n_chrg_mk_lt rel `2 EXP 64`) in
      let cont0 = MP (SPECL [b1; rel; sz; n1] S2N_CHRG_CONT_OFF)
                     (s2n_chrg_ga_arith facts side) in
      let eq = WORD_RULE
        (mk_eq(mk_comb(mk_comb(`word_add:int64->int64->int64`,b1),
                                        mk_comb(`word:num->int64`,rel)),ta)) in
      let cont = REWRITE_RULE [eq] cont0 in
      MP (SPECL [s2n_chrg_covl_tm; ta; sz; b1; n1] S2N_CHRG_COV_SUB)
         (CONJ cont th2)
  | _ -> failwith "entry3";;

(* the cover of the region (ta,sz) *)
let s2n_chrg_cover db facts ta sz =
  match ta with
    Comb(Const("word",_),Comb(Comb(Const("+",_),pcv),e))
      when pcv = s2n_chrg_pcv ->
      let th = SPECL [s2n_chrg_pcv; e; sz; s2n_chrg_xav; s2n_chrg_xlv;
                      s2n_chrg_blv] S2N_CHRG_COV_DATA in
      MP th (s2n_chrg_ga_arith facts (lhand(concl th)))
  | _ ->
      let cands = (ta,`0`) ::
        (match ta with
           Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),off)) ->
             [(b,off)]
         | _ -> []) in
      try (try tryfind (fun cand ->
            tryfind (fun entry ->
              if !s2n_chrg_ga_verbose then begin
                let (_,b) = strip_forall (concl entry) in
                let (_,cc) = splitlist dest_imp b in
                s2n_chrg_ga_say ("  try " ^ s2n_chrg_short 120
                  (s2n_chrg_cov_region cc))
              end;
              s2n_chrg_try_entry facts ta cand sz entry) db)
          cands
           with Failure _ ->
             tryfind (fun entry -> s2n_chrg_try_entry3 facts ta sz entry) db)
      with Failure _ ->
        failwith ("ga: no cover for the region " ^ string_of_term ta ^ " , "
                  ^ string_of_term sz);;

(* ------------------------------------------------------------------------- *)
(* The transport of an atom from s0 to s                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_chrg_unfold_conv =
  REWRITE_CONV[s2n_map_in_gcc13_O2; s2n_sca_data_gcc13_O2; GSYM ALL_MEM;
               FORALL_PAIR_THM];;

let s2n_chrg_ag_of l =
  let comp = rand(rator l) in
  match rand comp with
    Comb(Const("bytes64",_),a) -> (S2N_CHRG_AG64,a,`8`,false)
  | Comb(Const("bytes32",_),a) -> (S2N_CHRG_AG32,a,`4`,false)
  | Comb(Const("bytes16",_),a) -> (S2N_CHRG_AG16,a,`2`,false)
  | Comb(Const("bytes8",_),a) -> (S2N_CHRG_AG8,a,`1`,false)
  | Comb(Const("bytes",_),p) ->
      let (a,n) = dest_pair p in (S2N_CHRG_AGB,a,n,true)
  | Comb(Const("bytelist",_),p) ->
      let (a,n) = dest_pair p in (S2N_CHRG_AGBL,a,n,true)
  | _ -> failwith "ag_of";;

let s2n_chrg_is_read_s l =
  match l with
    Comb(Comb(Const("read",_),_),sv) -> sv = s2n_chrg_s_t
  | _ -> false;;

let s2n_chrg_has_head names tm =
  let (h,_) = strip_comb tm in
  is_const h && mem (fst(dest_const h)) names;;

let rec s2n_chrg_ga_tr db agr facts tm a0 =
  if is_forall tm then
    let (v,body) = dest_forall tm in
    GEN v (s2n_chrg_ga_tr db agr facts body (SPEC v a0))
  else if is_imp tm then
    let p = lhand tm in
    let pth = ASSUME p in
    let pf = CONJUNCTS pth in
    let extra = flat(map (fun th ->
      match concl th with
        Comb(Comb(Const("<",_),x),y) when y = `36` ->
          CONJUNCTS (MP (SPEC x S2N_CHRG_TBL_BOUNDS) th)
      | _ -> []) pf) in
    DISCH p (s2n_chrg_ga_tr db agr (pf @ extra @ facts) (rand tm) (MP a0 pth))
  else if is_conj tm then
    CONJ (s2n_chrg_ga_tr db agr facts (lhand tm) (CONJUNCT1 a0))
         (s2n_chrg_ga_tr db agr facts (rand tm) (CONJUNCT2 a0))
  else if is_eq tm && s2n_chrg_is_read_s (lhs tm) then
    let l = lhs tm in
    let (ag,a,sz,withn) = s2n_chrg_ag_of l in
    s2n_chrg_ga_say ("leaf " ^ string_of_term a ^ " , " ^ string_of_term sz);
    let cov = s2n_chrg_cover db facts a sz in
    s2n_chrg_ga_say "  covered";
    let args = if withn then [s2n_chrg_covl_tm; a; sz; s2n_chrg_s_t;
      s2n_chrg_s0_t]
               else [s2n_chrg_covl_tm; a; s2n_chrg_s_t; s2n_chrg_s0_t] in
    let eq = MP (SPECL args ag) (CONJ agr cov) in
    TRANS eq a0
  else if s2n_chrg_has_head ["s2n_map_in_gcc13_O2"; "s2n_sca_data_gcc13_O2"] tm
  then
    let c1 = s2n_chrg_unfold_conv tm in
    let c0 = s2n_chrg_unfold_conv (concl a0) in
    let b1 = s2n_chrg_ga_tr db agr facts (rhs(concl c1)) (EQ_MP c0 a0) in
    EQ_MP (SYM c1) b1
  else failwith ("ga: tr: " ^ string_of_term tm);;

(* ------------------------------------------------------------------------- *)
(* The guard                                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_chrg_has_sub name tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name)) tm;;

let s2n_chrg_ga_prove (ctx:thm list) : thm =
  let ev tm =
    try find (fun th -> aconv (concl th) tm) ctx
    with Failure _ -> failwith ("ga: missing " ^ string_of_term tm) in
  let evp name p =
    try find (fun th -> p (concl th)) ctx
    with Failure _ -> failwith ("ga: missing " ^ name) in
  let nz x = ev (mk_neg(mk_eq(x,`word 0:int64`))) in
  let conn_nz = nz `conn:int64` and sec_nz = nz `sec:int64`
  and pol_nz = nz `pol:int64` in
  (* the atoms may have lost their leading premises that are facts (the     *)
  (* start of the proof applies the guarded implications)                  *)
  let rec ev_atom tm =
    try ev tm with Failure _ ->
      if is_imp tm then DISCH (lhand tm) (ev_atom (rand tm))
      else failwith ("ga: missing atom " ^ string_of_term tm) in
  (* the evidence (in the guarded form or split) *)
  let ev_ths = filter (fun th ->
    let c = concl th in
    (s2n_chrg_has_sub "S2N_CHV2_STATICD" c ||
     s2n_chrg_has_sub "S2N_CHV2_STATIC" c) &&
    not (s2n_chrg_has_sub "S2N_CHV2_READSET" c)) ctx in
  let db_ev = flat (map s2n_chrg_db_of ev_ths) in
  let db_cfg =
    [MP (SPECL [s2n_chrg_pcv; s2n_chrg_xav; s2n_chrg_xlv; s2n_chrg_blv;
                `(config:int64,552)`] S2N_CHRG_COV_XA)
        (ev `contained (config:int64,552) (xa:int64,xl:num)`)] in
  let db_sec =
    let mth =
      try [ev `MEM (sec:int64,952) (blocks:(int64#num)list)`]
      with Failure _ ->
        [ev `~(sec:int64 = word 0) ==> MEM (sec:int64,952)
          (blocks:(int64#num)list)`] in
    flat (map s2n_chrg_db_of mth) in
  let fe = evp "foreign" (fun c ->
    match c with
      Comb(Comb(Const("ALL",_),_),l) -> s2n_chrg_has_sub "S2N_CHV2_READSET" l
    | _ -> false) in
  let th1 = REWRITE_RULE [S2N_CHV2_READSET; ALL_APPEND; ALL; S2N_CHRG_ALL_LOS]
    fe in
  let parts = CONJUNCTS th1 in
  let is_cond_part th =
    match concl th with
      Comb(Comb(Const("ALL",_),_),l) -> is_cond l
    | _ -> false in
  let is_mp_part th =
    match concl th with
      Comb(Comb(Const("ALL",_),_),l) ->
        s2n_chrg_has_sub "s2n_map_pieces_gcc13_O2" l
    | _ -> false in
  let cond_part = find is_cond_part parts in
  let mp_part = find is_mp_part parts in
  let other = filter (fun th -> not (is_cond_part th) && not (is_mp_part th))
    parts in
  let c1 = ev `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)` in
  let apn = ASSUME `~(a_prefs:int64 = word 0)` in
  let th2 = REWRITE_RULE [c1; apn; COND_CLAUSES; OR_CLAUSES; ALL_APPEND; ALL;
                          S2N_CHRG_ALL_LOS; S2N_CHV2_BLK] cond_part in
  let db_cond = s2n_chrg_db_of (DISCH `~(a_prefs:int64 = word 0)` th2) in
  let db_mp = s2n_chrg_db_of (REWRITE_RULE [GSYM ALL_MEM; FORALL_PAIR_THM]
    mp_part) in
  let db_other = flat (map (fun th ->
    s2n_chrg_db_of (REWRITE_RULE [S2N_CHV2_BLK] th)) other) in
  let db = db_ev @ db_cfg @ db_sec @ db_cond @ db_mp @ db_other in
  s2n_chrg_ga_say (Printf.sprintf "db: %d entries" (length db));
  (* the numerical facts *)
  let b16 = REWRITE_RULE [DIMINDEX_16] (ISPEC `ncs:int16` VAL_BOUND) in
  let b8c = REWRITE_RULE [DIMINDEX_8] (ISPEC `cnt:byte` VAL_BOUND) in
  let b8e = REWRITE_RULE [DIMINDEX_8] (ISPEC `ecnt:byte` VAL_BOUND) in
  let facts = [conn_nz; sec_nz; pol_nz; ev `a_count < 256`; ev `n < 256`;
               ev `ntab <= 216`; b16; b8c; b8e] in
  (* the pieces at s and at s0 *)
  let pieces_conj = list_mk_conj s2n_chrg_pieces in
  let pth = ASSUME pieces_conj in
  let pths = CONJUNCTS pth in
  let sub0 = subst [s2n_chrg_s0_t,s2n_chrg_s_t] in
  let pths0 = map (fun th ->
    let c = sub0 (concl th) in
    try ev c with Failure _ ->
      (* the contents of the blocks at s0 are given for the live blocks of   *)
      (* the heap (the snapshot of the allocator)                            *)
      let allh = ev `ALL (\blk. read (memory :> bytes blk) (s0:armstate) =
                                (cont:int64#num->num) blk)
                         ((live:H->(int64#num)list) (h:H))` in
      let b = `b:int64#num` in
      let mb = `MEM (b:int64#num) (blocks:(int64#num)list)` in
      let mem_h = GEN b (DISCH mb (CONJUNCT1 (MP (SPEC b (ev s2n_chrg_ant71))
                                                 (ASSUME mb)))) in
      let p = `\b:int64#num. read (memory :> bytes b) (s0:armstate) =
                             (cont:int64#num->num) b` in
      MP (ISPECL [p; `(live:H->(int64#num)list) (h:H)`;
                  `blocks:(int64#num)list`] S2N_CHRG_ALL_SUB)
         (CONJ allh mem_h)) pths in
  let agr =
    let p i = el i pths and p0 i = el i pths0 in
    MP (SPECL [s2n_chrg_s_t; s2n_chrg_s0_t; s2n_chrg_pcv; s2n_chrg_xav;
               s2n_chrg_xlv; s2n_chrg_blv; `cont:int64#num->num`;
               `v0:num`; `dv:num`; `xv:num`] S2N_CHRG_PIECES_AGREE)
       (end_itlist CONJ [p 0; p0 0; p 1; p0 1; p 2; p0 2; p 4; p0 4; p 6; p0
         6]) in
  (* the atoms *)
  let idx = ref 0 in
  let ths = map (fun atom ->
    incr idx;
    s2n_chrg_ga_say (Printf.sprintf "atom %d: %s" !idx (s2n_chrg_short 100
      atom));
    let a0 = ev_atom (sub0 atom) in
    try s2n_chrg_ga_tr db agr facts atom a0
    with Failure m -> failwith (m ^ "  [atom: " ^ string_of_term atom ^ "]"))
    s2n_chrg_atoms_g in
  let th = end_itlist CONJ ths in
  GEN s2n_chrg_s_t (DISCH pieces_conj th);;

(* ------------------------------------------------------------------------- *)
(* The main proof.                                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The hidden facts of the start of the proof (guards, as the engine drops   *)
(* the facts about the states of the pre)                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRG_CBG = prove
 (`!(config:int64) (xa:int64) (xl:num) (xv:num) (s0:armstate).
     read (memory :> bytes(xa,xl)) s0 = xv /\
     contained (config,552) (xa,xl) /\
     read (memory :> bytes64(word_add config (word 120))) s0 = word 0
     ==> !s. read (memory :> bytes(xa,xl)) s = xv
             ==> read (memory :> bytes64(word_add config (word 120))) s =
                 word 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`word_add (config:int64) (word 120)`; `8`; `xa:int64`;
                `xl:num`; `s:armstate`; `s0:armstate`] S2N_CHRG_AGREE_SUB) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC [`config:int64`; `552`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_CHRG_CONT_OFF THEN
      MP_TAC(ARITH_RULE `120 < 2 EXP 64`) THEN ARITH_TAC;
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN ASM_REWRITE_TAC[S2N_ERGA_BYTES_WORD]
      THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `read (memory :> bytes64(word_add (config:int64) (word 120)))
      (s0:armstate) = word 0`
      MP_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN ASM_REWRITE_TAC[]]);;

let S2N_CHRG_HIDDEN =
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 (c0e:num) 162 1) = (sv0:byte)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `c0e:num`; `sv0:byte`; `s0:armstate`]
                 S2N_CHRG_BYTE162) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN s2n_chrg_cb_guard ASSUME_TAC THENL
   [MP_TAC(SPECL [`config:int64`; `xa:int64`; `xl:num`; `xv:num`;
                  `s0:armstate`] S2N_CHRG_CBG) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the guard of the atoms (after G6, which names the contents of the page)  *)
let S2N_CHRG_HIDDEN_GA =
  W(fun (asl,_) -> ASSUME_TAC (s2n_chrg_ga_prove (map snd asl)));;

(* ========================================================================= *)
(* The main proof assembled from the tactics of main1.ml and main2.ml        *)
(* ========================================================================= *)

let s2n_chrg_a5 =
  S2N_PARSE_CLIENT_HELLO_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_chrg_a5il =
  s2n_chrg_ilist s2n_chrg_a5
   ["actual",`actual0:byte`; "cv",`cv0:byte`; "sv",`sv0:byte`;
    "htype",`htype0:int32`; "chflags",`fle:byte`; "u",`uint:byte`;
    "v",`vint:byte`; "mcf",`mcpf:int64`;
    "returnaddress",`read X30 s:int64`; "stackpointer",`read SP s:int64`];;

let s2n_chrg_case_c1 = `wc:int32 = rc \/ p:int64 = word 0`;;
let s2n_chrg_case_a = `~(wc:int32 = rc \/ p:int64 = word 0)`;;
let s2n_chrg_case_none = `s2n_get_client_hello_gcc13_O2 l = NONE`;;
let s2n_chrg_case_ne = `~(s2n_get_client_hello_gcc13_O2 l = NONE)`;;
let s2n_chrg_retry_neg = mk_neg s2n_chrg_retry_c;;

(* the postcondition of the call of the parse, case by case: the conditional *)
(* assumption is rewritten with the case fact                                *)
let S2N_CHRG_POST_CASE rws =
  FIRST_X_ASSUM(fun th ->
    if is_cond(concl th) then STRIP_ASSUME_TAC(REWRITE_RULE rws th)
    else NO_TAC);;

let S2N_CHRG_SUCC_PREFIX =
  S2N_CHRG_SUCC_X0 THEN S2N_CHRG_G7 THEN S2N_CHRG_SUCC_HELLO THEN
  S2N_CHRG_SUCC_PARSED THEN S2N_CHRG_SUCC_NEQ THEN
  S2N_CHRG_SUCC_PARSED2 THEN S2N_CHRG_SUCC_RETRY THEN
  S2N_CHRG_SUCC_PBYTES THEN
  S2N_CHRG_SUCC_PARTS THEN S2N_CHRG_SPLIT_PCHCONN THEN
  S2N_CHRG_SUCC_PNONOV THEN S2N_CHRG_SUCC_WNONOV;;

let S2N_CHRG_SUCC_ALL =
  ASM_CASES_TAC s2n_chrg_hrr_t THENL
   [S2N_CHRG_CASE_H THEN S2N_CHRG_JUNCTION `s21:armstate` S2N_CHRG_EQ_H;
    ASM_CASES_TAC s2n_chrg_bit1_t THENL
     [S2N_CHRG_CASE_N1 THEN
      S2N_CHRG_JUNCTION `s15:armstate` S2N_CHRG_EQ_N1;
      S2N_CHRG_CASE_N0 THEN
      S2N_CHRG_JUNCTION `s28:armstate` S2N_CHRG_EQ_N0]];;

let S2N_CHRG_MAIN_TAC =
  S2N_CHRG_START THEN S2N_CHRG_HIDDEN THEN S2N_CHRG_G1 THEN S2N_CHRG_G3 THEN
    S2N_CHRG_G2 THEN
  S2N_CHRG_G4 THEN S2N_CHRG_G5 THEN S2N_CHRG_G6 THEN S2N_CHRG_HIDDEN_GA THEN
  S2N_CHRG_PREFIX THEN S2N_CHRG_G2_AT `s8:armstate` THEN
  S2N_CHRG_SUB_TAC (S2N_CHRG_EX,s2n_chrg_a5) s2n_chrg_a5il 9 THEN
  S2N_CHRG_AFTER_A5 THEN
  ASM_CASES_TAC s2n_chrg_case_c1 THENL
   [S2N_CHRG_POST_CASE [ASSUME s2n_chrg_case_c1] THEN
    S2N_CHRG_ERR_STEPS THEN S2N_CHRG_ERR_CLOSE;
    S2N_CHRG_POST_CASE [ASSUME s2n_chrg_case_a; NOT_CLAUSES; DE_MORGAN_THM;
                        COND_CLAUSES] THEN
    ASM_CASES_TAC s2n_chrg_case_none THENL
     [S2N_CHRG_POST_CASE [ASSUME s2n_chrg_case_none; COND_CLAUSES] THEN
      S2N_CHRG_ERR_STEPS THEN S2N_CHRG_ERR_CLOSE;
      S2N_CHRG_POST_CASE [ASSUME s2n_chrg_case_ne; COND_CLAUSES] THEN
      ASM_CASES_TAC s2n_chrg_retry_c THENL
       [S2N_CHRG_SUCC_PREFIX THEN S2N_CHRG_SUCC_ALL;
        S2N_CHRG_POST_CASE [ASSUME s2n_chrg_retry_neg; COND_CLAUSES] THEN
        S2N_CHRG_ERR_STEPS THEN S2N_CHRG_ERR_CLOSE]]];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove(S2N_CLIENT_HELLO_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
        S2N_CHRG_MAIN_TAC);;
