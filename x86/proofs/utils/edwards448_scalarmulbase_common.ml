(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared part of the proofs of the x86 fixed-base scalar multiplications    *)
(* on edwards448 by a signed comb: edwards448_scalarmulbase[_alt] and        *)
(* curve448_x448base[_alt]. The mathematics of the comb is in                *)
(* common/edwards448_signed_comb.ml; this file has what the four proofs     *)
(* share:                                                                    *)
(*                                                                           *)
(*  - the point representations (extended and projective coordinates, and   *)
(*    the table form (x,y,d*x*y));                                           *)
(*  - the table lemma tactic and the reads of the table windows;             *)
(*  - the digits computed by the main code;                                  *)
(*  - the constant-time table scans (AVX2 in the non-alt, SSE2 in the _alt)  *)
(*    and the stored selection;                                              *)
(*  - the routine statements and the tactics that follow the routines as     *)
(*    lists of actions (steps, calls of the local field multiplication and   *)
(*    squaring, inlined bodies of the library p_448 addition, subtraction    *)
(*    and optional negation, scan groups);                                   *)
(*  - the point algebra at the end of the routines;                          *)
(*  - the main-code driver and the safety machinery.                         *)
(*                                                                           *)
(* All names are edwards448_cb_* / EDWARDS448_CB_*.                          *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/exprojective.ml";;
needs "common/edwards448_signed_comb.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "x86/proofs/bignum_add_p448.ml";;
needs "x86/proofs/bignum_sub_p448.ml";;
needs "x86/proofs/bignum_optneg_p448.ml";;
needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

(* ------------------------------------------------------------------------- *)
(* Point representations. Coordinates are 7-word numbers reduced mod p_448. *)
(* ------------------------------------------------------------------------- *)

let edwards448_exprojective = define
 `edwards448_exprojective P (X,Y,Z,W) <=>
        exprojective (integer_mod_ring p_448) P (&X,&Y,&Z,&W)`;;

let edwards448_projective = define
 `edwards448_projective P (X,Y,Z) <=>
        projective (integer_mod_ring p_448) P (&X,&Y,&Z)`;;

let edwards448_niels = define
 `edwards448_niels P (X,Y,K) <=>
        X < p_448 /\ Y < p_448 /\ P = (&X:int,&Y:int) /\
        K = (d_448 * X * Y) MOD p_448`;;

let EDWARDS448_CB_P448_NZ = prove
 (`~(&p_448:int = &0) /\ ~(p_448 = 0) /\ 1 < p_448`,
  REWRITE_TAC[INT_OF_NUM_EQ; p_448] THEN CONV_TAC NUM_REDUCE_CONV);;

let EDWARDS448_CB_EXPROJECTIVE_BOUND = prove
 (`!P X Y Z W. edwards448_exprojective P (X,Y,Z,W)
               ==> X < p_448 /\ Y < p_448 /\ Z < p_448 /\ W < p_448`,
  REWRITE_TAC[FORALL_PAIR_THM; edwards448_exprojective; exprojective] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; EDWARDS448_CB_P448_NZ;
              INT_OF_NUM_LT] THEN
  SIMP_TAC[]);;

let EDWARDS448_CB_PROJECTIVE_BOUND = prove
 (`!P X Y Z. edwards448_projective P (X,Y,Z)
             ==> X < p_448 /\ Y < p_448 /\ Z < p_448`,
  REWRITE_TAC[FORALL_PAIR_THM; edwards448_projective; projective] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; EDWARDS448_CB_P448_NZ;
              INT_OF_NUM_LT] THEN
  SIMP_TAC[]);;

let EDWARDS448_CB_EXPROJECTIVE_PROJECTIVE = prove
 (`!P X Y Z W. edwards448_exprojective P (X,Y,Z,W)
               ==> edwards448_projective P (X,Y,Z)`,
  REWRITE_TAC[FORALL_PAIR_THM; edwards448_exprojective;
              edwards448_projective; exprojective; projective] THEN
  SIMP_TAC[]);;

(* The first accumulator: an entry (x,y,k) as the extended (x,y,1,x*y). *)

let EDWARDS448_CB_NIELS_EXPROJECTIVE = prove
 (`!P x y k. edwards448_niels P (x,y,k)
             ==> edwards448_exprojective P (x,y,1,(x * y) MOD p_448)`,
  REWRITE_TAC[FORALL_PAIR_THM; edwards448_niels; edwards448_exprojective] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  SIMP_TAC[EXPROJECTIVE_ALT; FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES;
              EDWARDS448_CB_P448_NZ] THEN
  REWRITE_TAC[INT_MUL_RID; INT_POS; INT_OF_NUM_LT; INT_OF_NUM_EQ; ARITH_EQ] THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; EDWARDS448_CB_P448_NZ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES; INT_REM_REM] THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_REM_LT THEN
  ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]);;

(* ------------------------------------------------------------------------- *)
(* The precomputed table: 26880 bytes, a window of 32 entries of 168 bytes   *)
(* (5376 bytes) for each block m = 4, 3, 2, 1, 0. In the window of block m   *)
(* (at 5376 * (4 - m)), entry idx is the point                               *)
(* group_zpow edwards448_group F_448 (edwards448_comb_entry m idx) as        *)
(* (x,y,k): x, y and words 0-5 of k are the 160 bytes at 160 * idx, word 6   *)
(* of k is the 8 bytes at 5120 + 8 * idx.                                    *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_CB_BYTES_LOADED_TAC datadef =
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` datadef)];;

(* The entries of the table, as |- edwards448_niels (zpow entry) (x,y,k)     *)
(* with numerals x, y, k.                                                    *)

let edwards448_cb_niels_rule th =
  let l,r = dest_eq(concl th) in
  let x = rand(lhand r) and y = rand(rand r) in
  let xn = dest_numeral x and yn = dest_numeral y in
  let kn = mod_num (dest_numeral(rand(concl d_448)) */ xn */ yn)
                   (dest_numeral(rand(concl p_448))) in
  let tm = list_mk_comb(`edwards448_niels`,
             [l; mk_pair(x,mk_pair(y,mk_numeral kn))]) in
  prove(tm,
   REWRITE_TAC[edwards448_niels; th] THEN
   REWRITE_TAC[p_448; d_448] THEN CONV_TAC NUM_REDUCE_CONV);;

let edwards448_cb_table_entries () =
  flat(map (fun m -> map (fun idx ->
                            edwards448_cb_niels_rule
                             (EDWARDS448_COMB_ENTRY_THM m idx))
                         (0--31))
           (0--4));;

(* The proof of the table lemma for the table data definition datadef and  *)
(* its bytes-loaded lemma bldth. The 3360 word reads are resolved through a *)
(* hash table keyed on the read term.                                       *)

let EDWARDS448_CB_TABLE_TAC bldth datadef =
  let tbl = Hashtbl.create 5000 in
  let is_read64 tm =
    match tm with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                     Comb(Const("bytes64",_),_))),_) -> true
    | _ -> false in
  let READ_CONV tm =
    if is_read64 tm then
      try Hashtbl.find tbl (string_of_term tm)
      with Not_found -> failwith "EDWARDS448_CB_TABLE_TAC: read not found"
    else failwith "EDWARDS448_CB_TABLE_TAC" in
  let FILL_TAC (asl,w) =
    Hashtbl.clear tbl;
    List.iter
     (fun c -> Hashtbl.replace tbl (string_of_term(lhs(concl c))) c)
     (CONJUNCTS(snd(hd asl)));
    ALL_TAC (asl,w) in
  REWRITE_TAC[GSYM bldth; datadef] THEN
  SUBST1_TAC(WORD_RULE `wpc:int64 = word(val wpc + 0)`) THEN
  SPEC_TAC(`val(wpc:int64)`,`pc:num`) THEN GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN DISCH_TAC THEN
  FILL_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC(edwards448_cb_table_entries ());;

(* The statement of the table lemma, for the table data definition. *)

let edwards448_cb_table_goal datadef =
  subst [lhs(concl datadef),`data:byte list`]
  `read (memory :> bytes(wpc,26880)) s = num_of_bytelist data
   ==> !m. m < 5
           ==> !idx. idx < 32
               ==> edwards448_niels
                    (group_zpow edwards448_group F_448
                       (edwards448_comb_entry m idx))
                    (bignum_from_memory
                      (word_add wpc (word(5376 * (4 - m) + 160 * idx)),7) s,
                     bignum_from_memory
                      (word_add wpc (word(5376 * (4 - m) + 160 * idx + 56)),7)
                      s,
                     bignum_from_memory
                      (word_add wpc
                        (word(5376 * (4 - m) + 160 * idx + 112)),6) s +
                     2 EXP 384 *
                     bignum_from_memory
                      (word_add wpc
                        (word(5376 * (4 - m) + 5120 + 8 * idx)),1) s)`;;

(* ------------------------------------------------------------------------- *)
(* The selection computed by the routines: for a window w (a number of      *)
(* 43008 bits), the entry b - 1 (none if b = 0) as a number E of 1344 bits  *)
(* (x, y, k), optionally negated (x,k := -x,-k mod p_448) if neg <> 0.      *)
(* ------------------------------------------------------------------------- *)

let edwards448_cb_selx = new_definition
 `edwards448_cb_selx (w:num) b = (w DIV 2 EXP (1280 * (b - 1))) MOD 2 EXP 448`;;

let edwards448_cb_sely = new_definition
 `edwards448_cb_sely (w:num) b =
    (w DIV 2 EXP (1280 * (b - 1) + 448)) MOD 2 EXP 448`;;

let edwards448_cb_selk = new_definition
 `edwards448_cb_selk (w:num) b =
    (w DIV 2 EXP (1280 * (b - 1) + 896)) MOD 2 EXP 384 +
    2 EXP 384 * (w DIV 2 EXP (40960 + 64 * (b - 1))) MOD 2 EXP 64`;;

let edwards448_cb_optneg = new_definition
 `edwards448_cb_optneg neg x = if neg = 0 then x else (p_448 - x) MOD p_448`;;

let edwards448_cb_sel = new_definition
 `edwards448_cb_sel (w:num) b neg =
    (edwards448_cb_optneg neg (edwards448_cb_selx w b),
     edwards448_cb_sely w b,
     edwards448_cb_optneg neg (edwards448_cb_selk w b))`;;

(* The condition of the optional negation: x and k reduced. *)

let edwards448_cb_selok = new_definition
 `edwards448_cb_selok (w:num) b <=>
    edwards448_cb_selx w b < p_448 /\ edwards448_cb_selk w b < p_448`;;

(* ------------------------------------------------------------------------- *)
(* The table scans. The scan state, for the first n entries of the window w  *)
(* and the index bf (entry bf - 1 is selected): edwards448_cb_pscan w bf n k *)
(* is the chunk at byte k of the 160-byte part of the selected entry if it   *)
(* is one of the first n (else 0); edwards448_cb_tail w bf n is its 8-byte  *)
(* tail (the top word of k) in a 128-bit word.                               *)
(* ------------------------------------------------------------------------- *)

let edwards448_cb_wchunk = new_definition
 `edwards448_cb_wchunk (w:num) k:N word = word(w DIV 2 EXP (8 * k))`;;

let edwards448_cb_pscan = new_definition
 `edwards448_cb_pscan (w:num) (bf:int64) n k:N word =
    if 0 < val bf /\ val bf <= n
    then edwards448_cb_wchunk w (160 * (val bf - 1) + k) else word 0`;;

let edwards448_cb_qchunk = new_definition
 `edwards448_cb_qchunk (w:num) k:int64 = word((w DIV 2 EXP (8 * k)) MOD 2 EXP 64)`;;

let edwards448_cb_tchunk = new_definition
 `edwards448_cb_tchunk (w:num) k:int128 = word((w DIV 2 EXP (8 * k)) MOD 2 EXP 64)`;;

let edwards448_cb_tail = new_definition
 `edwards448_cb_tail (w:num) (bf:int64) n:int128 =
    if 0 < val bf /\ val bf <= n
    then edwards448_cb_tchunk w (5120 + 8 * (val bf - 1))
    else word 0`;;

let EDWARDS448_CB_ZX_QCHUNK = prove
 (`!w k. word_zx (edwards448_cb_qchunk w k):int128 = edwards448_cb_tchunk w k`,
  REWRITE_TAC[edwards448_cb_qchunk; edwards448_cb_tchunk; word_zx; VAL_WORD;
              DIMINDEX_64; MOD_MOD_REFL]);;

let EDWARDS448_CB_READ_BYTES = prove
 (`(!win n w s k.
      read (memory :> bytes(win,n)) s = w /\ k + 32 <= n
      ==> read (memory :> bytes256 (word_add win (word k))) s =
          edwards448_cb_wchunk w k) /\
   (!win n w s k.
      read (memory :> bytes(win,n)) s = w /\ k + 16 <= n
      ==> read (memory :> bytes128 (word_add win (word k))) s =
          edwards448_cb_wchunk w k)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[edwards448_cb_wchunk] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_256; DIMINDEX_128] THEN
  REWRITE_TAC[bytes256; bytes128; READ_COMPONENT_COMPOSE; asword;
              through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `256 = 8 * 32`; ARITH_RULE `128 = 8 * 16`;
              READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let EDWARDS448_CB_READ_BYTES64 = prove
 (`!win n w s k.
      read (memory :> bytes(win,n)) s = w /\ k + 8 <= n
      ==> read (memory :> bytes64 (word_add win (word k))) s =
          edwards448_cb_qchunk w k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[edwards448_cb_qchunk] THEN
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `64 = 8 * 8`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

(* One entry of the scan, in either order of the XOR operands. *)

let EDWARDS448_CB_PSCAN_STEP = prove
 (`!w bf n k.
     word_xor (if val bf = n + 1 then edwards448_cb_wchunk w (160 * n + k)
               else word 0)
              (edwards448_cb_pscan w bf n k):N word =
     edwards448_cb_pscan w bf (n + 1) k /\
     word_xor (edwards448_cb_pscan w bf n k)
              (if val bf = n + 1 then edwards448_cb_wchunk w (160 * n + k)
               else word 0):N word =
     edwards448_cb_pscan w bf (n + 1) k`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[WORD_XOR_SYM] THEN
  REWRITE_TAC[edwards448_cb_pscan] THEN
  ASM_CASES_TAC `val(bf:int64) = n + 1` THEN
  ASM_REWRITE_TAC[WORD_XOR_0; ARITH_RULE `~(n + 1 <= n) /\ 0 < n + 1`;
                  LE_REFL; ADD_SUB] THEN
  REWRITE_TAC[ARITH_RULE `b <= n + 1 <=> b <= n \/ b = n + 1`] THEN
  ASM_REWRITE_TAC[]);;

let EDWARDS448_CB_TSCAN_STEP = prove
 (`!w bf n.
     word_xor (if val bf = n + 1 then edwards448_cb_tchunk w (5120 + 8 * n)
               else word 0)
              (edwards448_cb_tail w bf n) =
     edwards448_cb_tail w bf (n + 1) /\
     word_xor (edwards448_cb_tail w bf n)
              (if val bf = n + 1 then edwards448_cb_tchunk w (5120 + 8 * n)
               else word 0) =
     edwards448_cb_tail w bf (n + 1)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[WORD_XOR_SYM] THEN
  REWRITE_TAC[edwards448_cb_tail] THEN
  ASM_CASES_TAC `val(bf:int64) = n + 1` THEN
  ASM_REWRITE_TAC[WORD_XOR_0; ARITH_RULE `~(n + 1 <= n) /\ 0 < n + 1`;
                  LE_REFL; ADD_SUB] THEN
  REWRITE_TAC[ARITH_RULE `b <= n + 1 <=> b <= n \/ b = n + 1`] THEN
  ASM_REWRITE_TAC[]);;

let EDWARDS448_CB_PSCAN_0 = prove
 (`(!w bf k. edwards448_cb_pscan w bf 0 k:N word = word 0) /\
   (!w bf. edwards448_cb_tail w bf 0 = word 0)`,
  REWRITE_TAC[edwards448_cb_pscan; edwards448_cb_tail] THEN ARITH_TAC);;

let EDWARDS448_CB_ZX64 = prove
 (`!x. word_zx (word x:int64):int128 = word(x MOD 2 EXP 64)`,
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_64]);;

(* Masks: the 16 lanes of a compare result with a common condition, its low *)
(* half, a broadcast quadword mask, and the AND with a mask.                 *)

let EDWARDS448_CB_BCAST16 = prove
 (`!b. (word_join:int128->int128->int256)
        (word_join
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64)
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64))
        (word_join
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64)
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64)) =
       if b then word_not(word 0) else word 0`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let EDWARDS448_CB_BCAST8 = prove
 (`!b. (word_join:int64->int64->int128)
        (word_join
         (word_join (if b then word 65535 else word 0:int16)
                    (if b then word 65535 else word 0:int16):int32)
         (word_join (if b then word 65535 else word 0:int16)
                    (if b then word 65535 else word 0:int16):int32):int64)
        (word_join
         (word_join (if b then word 65535 else word 0:int16)
                    (if b then word 65535 else word 0:int16):int32)
         (word_join (if b then word 65535 else word 0:int16)
                    (if b then word 65535 else word 0:int16):int32):int64) =
       if b then word_not(word 0) else word 0`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let EDWARDS448_CB_ZX_MASK = prove
 (`!b. word_zx (if b then word_not(word 0) else word 0:int256):int128 =
       if b then word_not(word 0) else word 0`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let EDWARDS448_CB_AND_MASK = prove
 (`(!b x:N word.
      word_and (if b then word_not(word 0) else word 0) x =
      if b then x else word 0) /\
   (!b x:N word.
      word_and x (if b then word_not(word 0) else word 0) =
      if b then x else word 0)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[WORD_AND_0; WORD_AND_NOT0]);;

let EDWARDS448_CB_WORD16_EQ = prove
 (`!bf:int64 n.
        val bf < 65536 /\ n < 65536
        ==> ((word n:int16) = word_zx bf <=> val bf = n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[EQ_SYM_EQ]);;

let EDWARDS448_CB_ZX_ZX = prove
 (`!x:int128. word_zx (word_zx x:int256):int128 = x`,
  CONV_TAC WORD_BLAST);;

let EDWARDS448_CB_ZX_JOIN = prove
 (`!(h:N word) (l:int128). word_zx (word_join h l:int256):int128 = l`,
  CONV_TAC WORD_BLAST);;

(* Mapping XMM assumptions into YMM ones with a ghost top half (the SSE2    *)
(* instructions preserve the top halves, the VEX.128 ones zero them).       *)

let EDWARDS448_CB_XMM_EXISTSTOP = prove
 (`forall c s:S. read (c :> zerotop_128) s = l
           ==> exists h. read c s = (word_join:int128->int128->int256) h l`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `word_subword (read c (s:S):int256) (128,128):int128` THEN
  REWRITE_TAC[READ_ZEROTOP_128] THEN CONV_TAC WORD_BLAST);;

let edwards448_cb_xmm_defs =
  [XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7;
   XMM8; XMM9; XMM10; XMM11; XMM12; XMM13; XMM14; XMM15];;

let EDWARDS448_CB_XMM_EXISTSTOP_TAC n =
  let y = mk_const("YMM"^string_of_int n,[])
  and top = mk_var("top"^string_of_int n,`:int128`) in
  let th = REWRITE_RULE (map GSYM edwards448_cb_xmm_defs)
   (ISPEC y EDWARDS448_CB_XMM_EXISTSTOP) in
  FIRST_X_ASSUM(MP_TAC o MATCH_MP th) THEN
  DISCH_THEN(X_CHOOSE_TAC top);;

let EDWARDS448_CB_GHOST_YMM_TAC n =
  GHOST_INTRO_TAC (mk_var("ymm"^string_of_int n^"_init",`:int256`))
   (mk_comb(`read:(x86state,int256)component->x86state->int256`,
            mk_const("YMM"^string_of_int n,[])));;

let EDWARDS448_CB_XMM_READ_TAC =
  REWRITE_TAC(edwards448_cb_xmm_defs @ [READ_ZEROTOP_128]) THEN
  ASM_REWRITE_TAC[EDWARDS448_CB_ZX_JOIN];;

(* ------------------------------------------------------------------------- *)
(* One AVX2 scan group: entries 4g..4g+3 of the window, 61 instructions with *)
(* the load of the window pointer from [rsp + winoff], or 60 if winoff < 0   *)
(* and the pointer is already in rax (the selection routine). The scan       *)
(* state: the lane counter edwards448_cb256_cvec (n + 1) in YMM14 for the    *)
(* next entry n, the step cvec 1 in YMM13, the broadcast index bf in YMM15, *)
(* the accumulators YMM0..YMM4 and XMM5.                                     *)
(* ------------------------------------------------------------------------- *)

let edwards448_cb256_cvec = new_definition
 `edwards448_cb256_cvec n = (word_duplicate (word n:int16)):int256`;;

let edwards448_cb_winpre winoff =
  if winoff >= 0 then
    subst [mk_small_numeral winoff,`winoff:num`]
     `\(spv:int64) (win:int64) (s:x86state).
        read (memory :> bytes64 (word_add spv (word winoff))) s = win`
  else `\(spv:int64) (win:int64) (s:x86state). read RAX s = win`;;

let edwards448_cb256_group_goal mc (off,len) g winoff =
  let num n = mk_small_numeral n in
  let tm = subst [mc,`mc:byte list`; num off,`off:num`;
         num (off+len),`offe:num`;
         num (4*g),`n0:num`; num (4*g+1),`n1:num`;
         num (4*g+4),`n4:num`; num (4*g+5),`n5:num`;
         edwards448_cb_winpre winoff,`winpre:int64->int64->x86state->bool`]
  `!pc spv win w bf.
     val (bf:int64) <= 32
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = spv /\
           winpre spv win s /\
           read (memory :> bytes(win,5376)) s = w /\
           read YMM13 s = edwards448_cb256_cvec 1 /\
           read YMM14 s = edwards448_cb256_cvec n1 /\
           read YMM15 s = word_duplicate (word_zx bf:int16) /\
           read YMM0 s = edwards448_cb_pscan w bf n0 0 /\
           read YMM1 s = edwards448_cb_pscan w bf n0 32 /\
           read YMM2 s = edwards448_cb_pscan w bf n0 64 /\
           read YMM3 s = edwards448_cb_pscan w bf n0 96 /\
           read YMM4 s = edwards448_cb_pscan w bf n0 128 /\
           read XMM5 s = edwards448_cb_tail w bf n0)
      (\s. read RIP s = word(pc + offe) /\
           read RAX s = win /\
           read YMM14 s = edwards448_cb256_cvec n5 /\
           read YMM0 s = edwards448_cb_pscan w bf n4 0 /\
           read YMM1 s = edwards448_cb_pscan w bf n4 32 /\
           read YMM2 s = edwards448_cb_pscan w bf n4 64 /\
           read YMM3 s = edwards448_cb_pscan w bf n4 96 /\
           read YMM4 s = edwards448_cb_pscan w bf n4 128 /\
           read XMM5 s = edwards448_cb_tail w bf n4)
      (MAYCHANGE [RIP; RAX] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM11; ZMM12; ZMM14] ,,
       MAYCHANGE [events])` in
  rhs(concl(TOP_DEPTH_CONV BETA_CONV tm));;

(* The chunk reads of group g. *)

let EDWARDS448_CB_GROUP_READS_TAC g main =
  let rd256,rd128 = CONJ_PAIR EDWARDS448_CB_READ_BYTES
  and rd64 = EDWARDS448_CB_READ_BYTES64 in
  let mk (sz,k) =
    let rd = match sz with 32 -> rd256 | 16 -> rd128 | _ -> rd64 in
    let th0 = SPECL [`win:int64`; `5376`; `w:num`; `s0:x86state`;
                     mk_small_numeral k] rd in
    let th1 = CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th0 in
    k,CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) (REWRITE_RULE[] th1) in
  let csz = if main = 256 then 32 else 16 in
  let reads e =
    map (fun j -> csz,160 * e + csz * j) (0--(160 / csz - 1)) @
    [8,5120 + 8 * e] in
  let all = flat(map reads (map (fun k -> 4 * g + k) (0--3))) in
  MAP_EVERY (fun p ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(win,n)) s0 = w`) (concl wth)
      then let k,ith = mk p in
           let th = MP ith wth in
           ASSUME_TAC th THEN
           (if k = 0 then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th) else ALL_TAC)
      else NO_TAC)) all;;

let edwards448_cb_step_insts n0 ks =
  let num = mk_small_numeral in
  let ps = CONJUNCTS(SPEC_ALL EDWARDS448_CB_PSCAN_STEP)
  and ts = CONJUNCTS(SPEC_ALL EDWARDS448_CB_TSCAN_STEP) in
  let red th = CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) th in
  let pinst n k th = red(INST [num n,`n:num`; num k,`k:num`] th)
  and tinst n th = red(INST [num n,`n:num`] th) in
  flat(map (fun n -> flat(map (fun k -> map (pinst n k) ps) ks) @
                     map (tinst n) ts) (n0--(n0+3)));;

let EDWARDS448_CB256_GROUP_TAC execth g ni =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[edwards448_cb256_cvec] THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_XMM_EXISTSTOP_TAC 5 THEN
  EDWARDS448_CB_GROUP_READS_TAC g 256 THEN
  X86_STEPS_TAC execth (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[XMM5; READ_ZEROTOP_128] THEN
  ASM_REWRITE_TAC[EDWARDS448_CB_ZX_ZX] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[EDWARDS448_CB_BCAST16; EDWARDS448_CB_BCAST8;
              EDWARDS448_CB_ZX_MASK; EDWARDS448_CB_AND_MASK;
              EDWARDS448_CB_ZX_JOIN; EDWARDS448_CB_ZX_QCHUNK] THEN
  SUBGOAL_THEN `val(bf:int64) < 65536` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EDWARDS448_CB_WORD16_EQ; ARITH] THEN
  REWRITE_TAC(edwards448_cb_step_insts (4 * g) [0;32;64;96;128]);;

let EDWARDS448_CB256_GROUPS execth groups winoff =
  let mc = rand(lhs(concl(fst execth))) in
  let ni = if winoff >= 0 then 61 else 60 in
  let prove_group (g,offlen) =
    prove(edwards448_cb256_group_goal mc offlen g winoff,
          EDWARDS448_CB256_GROUP_TAC execth g ni) in
  Array.of_list(map prove_group (zip (0--(length groups - 1)) groups));;

(* ------------------------------------------------------------------------- *)
(* One SSE2 scan group: entries 4g..4g+3, 157 instructions with the load of  *)
(* the window pointer from [rsp + winoff], or 156 if the pointer is already  *)
(* in rax (the selection routine). The scan state: the index bf in the four  *)
(* dword lanes of XMM15, the counter edwards448_cb128_cvec e (e in all       *)
(* lanes) in XMM14 for the next entry e, the step cvec 1 in XMM13, the       *)
(* accumulators XMM0..XMM9 and XMM10. The mask of entry e is                 *)
(* (bf > e) XOR (bf > e + 1), all ones just when bf = e + 1.                 *)
(* ------------------------------------------------------------------------- *)

let edwards448_cb128_cvec = new_definition
 `edwards448_cb128_cvec n =
    word_join (word_join (word n:int32) (word n:int32):int64)
              (word_join (word n:int32) (word n:int32):int64):int128`;;

let edwards448_cb128_bfvec =
  `word_join (word_join (word_zx (bf:int64):int32)
                        (word_zx bf:int32):int64)
             (word_join (word_zx bf:int32)
                        (word_zx bf:int32):int64):int128`;;

let EDWARDS448_CB128_IGT_ZX = prove
 (`!bf:int64 x. val bf <= 64 /\ x < 2 EXP 31
                ==> (word_igt (word_zx bf:int32) (word x) <=> x < val bf)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_igt; irelational2; INT_GT] THEN
  SUBGOAL_THEN
   `val(word_zx (bf:int64):int32) = val bf /\ val(word x:int32) = x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32] THEN
    CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `word_zx (bf:int64):int32` IVAL_EQ_VAL) THEN
  MP_TAC(ISPEC `word x:int32` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LT]);;

let EDWARDS448_CB128_BCAST = prove
 (`!b. word_join (word_join (if b then word 4294967295 else word 0:int32)
                            (if b then word 4294967295 else word 0:int32)
                            :int64)
                 (word_join (if b then word 4294967295 else word 0:int32)
                            (if b then word 4294967295 else word 0:int32)
                            :int64)
       :int128 =
       if b then word_not(word 0) else word 0`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let EDWARDS448_CB128_XOR_COND = prove
 (`!c d. word_xor (if c then word_not(word 0) else word 0:int128)
                  (if d then word_not(word 0) else word 0) =
         if (c <=> ~d) then word_not(word 0) else word 0`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`c:bool`; `d:bool`] THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let EDWARDS448_CB128_SEL_CONVS =
  [GEN_REWRITE_CONV I [EDWARDS448_CB128_BCAST; EDWARDS448_CB128_XOR_COND;
                       CONJUNCT2 EDWARDS448_CB_AND_MASK];
   WORD_SIMPLE_SUBWORD_CONV];;

(* (n < b <=> ~(n + 1 < b)) as b = n + 1, for numerals n. *)

let EDWARDS448_CB128_EQ_CONV tm =
  match tm with
    Comb(Comb(Const("=",_),l),Comb(Const("~",_),r))
      when is_binary "<" l && is_binary "<" r &&
           is_numeral(lhand l) && is_numeral(lhand r) &&
           rand l = rand r ->
      let n = dest_small_numeral(lhand l) in
      if dest_small_numeral(lhand r) <> n + 1
      then failwith "EDWARDS448_CB128_EQ_CONV" else
      let tm' = mk_eq(tm, mk_eq(rand l, mk_small_numeral(n + 1))) in
      ARITH_RULE tm'
  | _ -> failwith "EDWARDS448_CB128_EQ_CONV";;

(* The simulation normalizes the all-ones mask to a numeral; the mask
   lemmas are stated with word_not(word 0). *)

let EDWARDS448_CB128_ONES = SYM(WORD_REDUCE_CONV `word_not(word 0):int128`);;

let edwards448_cb128_group_goal mc (off,len) g winoff =
  let num n = mk_small_numeral n in
  let tm = subst [mc,`mc:byte list`; num off,`off:num`;
         num (off+len),`offe:num`;
         num (4*g),`n0:num`; num (4*g+4),`n4:num`;
         edwards448_cb_winpre winoff,`winpre:int64->int64->x86state->bool`]
  `!pc spv win w bf.
     val (bf:int64) <= 32
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = spv /\
           winpre spv win s /\
           read (memory :> bytes(win,5376)) s = w /\
           read XMM15 s = word_join (word_join (word_zx bf:int32)
                                               (word_zx bf:int32):int64)
                                    (word_join (word_zx bf:int32)
                                               (word_zx bf:int32):int64) /\
           read XMM13 s = edwards448_cb128_cvec 1 /\
           read XMM14 s = edwards448_cb128_cvec n0 /\
           read XMM0 s = edwards448_cb_pscan w bf n0 0 /\
           read XMM1 s = edwards448_cb_pscan w bf n0 16 /\
           read XMM2 s = edwards448_cb_pscan w bf n0 32 /\
           read XMM3 s = edwards448_cb_pscan w bf n0 48 /\
           read XMM4 s = edwards448_cb_pscan w bf n0 64 /\
           read XMM5 s = edwards448_cb_pscan w bf n0 80 /\
           read XMM6 s = edwards448_cb_pscan w bf n0 96 /\
           read XMM7 s = edwards448_cb_pscan w bf n0 112 /\
           read XMM8 s = edwards448_cb_pscan w bf n0 128 /\
           read XMM9 s = edwards448_cb_pscan w bf n0 144 /\
           read XMM10 s = edwards448_cb_tail w bf n0)
      (\s. read RIP s = word(pc + offe) /\
           read RAX s = win /\
           read XMM14 s = edwards448_cb128_cvec n4 /\
           read XMM0 s = edwards448_cb_pscan w bf n4 0 /\
           read XMM1 s = edwards448_cb_pscan w bf n4 16 /\
           read XMM2 s = edwards448_cb_pscan w bf n4 32 /\
           read XMM3 s = edwards448_cb_pscan w bf n4 48 /\
           read XMM4 s = edwards448_cb_pscan w bf n4 64 /\
           read XMM5 s = edwards448_cb_pscan w bf n4 80 /\
           read XMM6 s = edwards448_cb_pscan w bf n4 96 /\
           read XMM7 s = edwards448_cb_pscan w bf n4 112 /\
           read XMM8 s = edwards448_cb_pscan w bf n4 128 /\
           read XMM9 s = edwards448_cb_pscan w bf n4 144 /\
           read XMM10 s = edwards448_cb_tail w bf n4)
      (MAYCHANGE [RIP; RAX] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8;
                  ZMM9; ZMM10; ZMM11; ZMM12; ZMM14] ,,
       MAYCHANGE [events])` in
  rhs(concl(TOP_DEPTH_CONV BETA_CONV tm));;

let EDWARDS448_CB128_GROUP_TAC execth g ni =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[edwards448_cb128_cvec] THEN
  MAP_EVERY EDWARDS448_CB_GHOST_YMM_TAC [11;12] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY EDWARDS448_CB_XMM_EXISTSTOP_TAC ((0--10) @ [13;14;15]) THEN
  EDWARDS448_CB_GROUP_READS_TAC g 128 THEN
  X86_STEPS_TAC execth (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EDWARDS448_CB_XMM_READ_TAC THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`bf:int64`; t] EDWARDS448_CB128_IGT_ZX) THEN
                      ANTS_TAC THENL [ASM_ARITH_TAC;
                                      DISCH_THEN(fun th -> REWRITE_TAC[th])])
   (map (fun k -> mk_small_numeral(4 * g + k)) (0--4)) THEN
  REWRITE_TAC[EDWARDS448_CB128_ONES] THEN
  REWRITE_TAC[EDWARDS448_CB128_XOR_COND] THEN
  CONV_TAC(DEPTH_CONV EDWARDS448_CB128_EQ_CONV) THEN
  REWRITE_TAC[EDWARDS448_CB_AND_MASK] THEN
  REWRITE_TAC[EDWARDS448_CB_ZX_QCHUNK] THEN
  REWRITE_TAC(edwards448_cb_step_insts (4 * g) (map (fun j -> 16 * j) (0--9)));;

(* The group theorems of a routine; the simulation needs the selection      *)
(* conversions in extra_word_CONV, there only during these proofs.          *)

let EDWARDS448_CB128_GROUPS execth groups winoff =
  let mc = rand(lhs(concl(fst execth))) in
  let saved = !extra_word_CONV in
  extra_word_CONV := EDWARDS448_CB128_SEL_CONVS @ saved;
  let ni = if winoff >= 0 then 157 else 156 in
  let prove_group (g,offlen) =
    prove(edwards448_cb128_group_goal mc offlen g winoff,
          EDWARDS448_CB128_GROUP_TAC execth g ni) in
  try let ths = map prove_group (zip (0--(length groups - 1)) groups) in
      extra_word_CONV := saved; Array.of_list ths
  with e -> extra_word_CONV := saved; raise e;;

(* ------------------------------------------------------------------------- *)
(* The words of the stored selection. After the stores of the scan          *)
(* accumulators and MEMORY_SPLIT_TAC, the 21 words at out + 8 * i are those *)
(* of the selected entry E = edwards448_cb_entry w (val bf).                *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_CB_SUBWORD_WORD = prove
 (`(!x p. p + 128 <= 256
          ==> word_subword (word x:int256) (p,128):int128 =
              word(x DIV 2 EXP p)) /\
   (!x q. q + 64 <= 128
          ==> word_subword (word x:int128) (q,64):int64 =
              word(x DIV 2 EXP q))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD;
              DIMINDEX_64; DIMINDEX_128; DIMINDEX_256] THEN
  REPEAT STRIP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ADD_SYM] THEN
  MATCH_MP_TAC(TAUT `p ==> (p /\ q <=> q)`) THEN ASM_ARITH_TAC);;

let EDWARDS448_CB_WORD_MOD_64 = prove
 (`!n. word(n MOD 2 EXP 64):int64 = word n`,
  REWRITE_TAC[GSYM DIMINDEX_64; WORD_MOD_SIZE]);;

(* The 64-bit pieces of the scan chunks of the selected entry b = val bf    *)
(* (0 < b): word(w DIV 2 EXP (1280 * (b - 1) + c)).                          *)

let EDWARDS448_CB_WORD_OF_PSCAN = prove
 (`(!w bf n k p q.
      0 < val(bf:int64) /\ val bf <= n /\ p + 128 <= 256 /\ q + 64 <= 128
      ==> word_subword
           (word_subword (edwards448_cb_pscan w bf n k:int256) (p,128):int128)
           (q,64):int64 =
          word(w DIV 2 EXP (1280 * (val bf - 1) + (8 * k + p + q)))) /\
   (!w bf n k q.
      0 < val(bf:int64) /\ val bf <= n /\ q + 64 <= 128
      ==> word_subword (edwards448_cb_pscan w bf n k:int128) (q,64):int64 =
          word(w DIV 2 EXP (1280 * (val bf - 1) + (8 * k + q))))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[edwards448_cb_pscan; edwards448_cb_wchunk] THEN
  ASM_SIMP_TAC[EDWARDS448_CB_SUBWORD_WORD] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let EDWARDS448_CB_ZX_WORD128 = prove
 (`(!m. word_zx (word m:int128):int64 = word m) /\
   (!m. word_subword (word m:int128) (0,64):int64 = word m)`,
  CONJ_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_128] THEN
    ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
    REWRITE_TAC[DIMINDEX_64; MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV;
    SIMP_TAC[CONJUNCT2 EDWARDS448_CB_SUBWORD_WORD; ARITH] THEN
    REWRITE_TAC[EXP; DIV_1]]);;

let EDWARDS448_CB_WORD_OF_TSCAN = prove
 (`!w bf n.
     0 < val(bf:int64) /\ val bf <= n
     ==> word_zx (edwards448_cb_tail w bf n):int64 =
         word(w DIV 2 EXP (40960 + 64 * (val bf - 1))) /\
         word_subword (edwards448_cb_tail w bf n) (0,64):int64 =
         word(w DIV 2 EXP (40960 + 64 * (val bf - 1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[edwards448_cb_tail; edwards448_cb_tchunk;
                  EDWARDS448_CB_ZX_WORD128; EDWARDS448_CB_WORD_MOD_64] THEN
  REWRITE_TAC[ARITH_RULE `8 * (5120 + 8 * b) = 40960 + 64 * b`]);;

let EDWARDS448_CB_JOIN6_0 = prove
 (`!x. bignum_of_wordlist
         [word x:int64; word(x DIV 2 EXP 64); word(x DIV 2 EXP 128);
          word(x DIV 2 EXP 192); word(x DIV 2 EXP 256);
          word(x DIV 2 EXP 320)] =
       x MOD 2 EXP 384`,
  GEN_TAC THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64] THEN
  MAP_EVERY (fun k ->
    let tm = if k = 0 then `x:num`
             else subst [mk_small_numeral k,`k:num`] `x DIV 2 EXP k` in
    MP_TAC(SPECL [tm; `2 EXP 64`] (CONJUNCT1 DIVISION_SIMP)))
   [0;64;128;192;256;320] THEN
  MP_TAC(SPECL [`x:num`; `2 EXP 384`] (CONJUNCT1 DIVISION_SIMP)) THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let EDWARDS448_CB_JOIN7_0 = prove
 (`!x. bignum_of_wordlist
         [word x:int64; word(x DIV 2 EXP 64); word(x DIV 2 EXP 128);
          word(x DIV 2 EXP 192); word(x DIV 2 EXP 256);
          word(x DIV 2 EXP 320); word(x DIV 2 EXP 384)] =
       x MOD 2 EXP 448`,
  GEN_TAC THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64] THEN
  MAP_EVERY (fun k ->
    let tm = if k = 0 then `x:num`
             else subst [mk_small_numeral k,`k:num`] `x DIV 2 EXP k` in
    MP_TAC(SPECL [tm; `2 EXP 64`] (CONJUNCT1 DIVISION_SIMP)))
   [0;64;128;192;256;320;384] THEN
  MP_TAC(SPECL [`x:num`; `2 EXP 448`] (CONJUNCT1 DIVISION_SIMP)) THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let EDWARDS448_CB_WL7_SPLIT = prove
 (`!a b c d e f g:int64.
     bignum_of_wordlist [a;b;c;d;e;f;g] =
     bignum_of_wordlist [a;b;c;d;e;f] + 2 EXP 384 * val g`,
  REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC);;

let EDWARDS448_CB_JOIN = prove
 (`(!x k. bignum_of_wordlist
          [word(x DIV 2 EXP k):int64;
           word(x DIV 2 EXP (k + 64));
           word(x DIV 2 EXP (k + 128));
           word(x DIV 2 EXP (k + 192));
           word(x DIV 2 EXP (k + 256));
           word(x DIV 2 EXP (k + 320));
           word(x DIV 2 EXP (k + 384))] =
         (x DIV 2 EXP k) MOD 2 EXP 448) /\
   (!x k t. bignum_of_wordlist
          [word(x DIV 2 EXP k):int64;
           word(x DIV 2 EXP (k + 64));
           word(x DIV 2 EXP (k + 128));
           word(x DIV 2 EXP (k + 192));
           word(x DIV 2 EXP (k + 256));
           word(x DIV 2 EXP (k + 320));
           word(x DIV 2 EXP t)] =
         (x DIV 2 EXP k) MOD 2 EXP 384 + 2 EXP 384 * (x DIV 2 EXP t) MOD 2 EXP 64)`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[EXP_ADD; GSYM DIV_DIV; EDWARDS448_CB_JOIN7_0];
    REWRITE_TAC[EDWARDS448_CB_WL7_SPLIT] THEN
    REWRITE_TAC[EXP_ADD; GSYM DIV_DIV; EDWARDS448_CB_JOIN6_0] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64]]);;

(* ------------------------------------------------------------------------- *)
(* The routine proofs follow the code as lists of actions: plain steps,     *)
(* scan groups (by their group theorems), local mul/sqr calls with the      *)
(* output named, and inlined library bodies (add, sub, optneg) by their     *)
(* CORRECT theorems.                                                         *)
(* ------------------------------------------------------------------------- *)

type edwards448_cb_action =
    Ed448cb_steps of int
  | Ed448cb_group of thm
  | Ed448cb_mul of string * int
  | Ed448cb_sqr of string * int
  | Ed448cb_inline of (int -> tactic) * string * int;;

let edwards448_cb_state_num (asl,w) =
  let fils = can (term_match [] `read RIP s = a`) o concl o snd in
  let rips = concl(snd(find fils asl)) in
  let sv = rand(lhand rips) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

(* Apply a scan-group lemma as one big step from the current state. *)

let EDWARDS448_CB_GROUP_STEP_TAC exec th (asl,w) =
  let n = edwards448_cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rspth = find (fun th -> let c = concl th in
     is_eq c && lhand c = mk_comb(`read RSP`,sv)) (map snd asl) in
  let sp = rand(concl rspth) in
  let gth = SPECL [`pc:num`; sp; `win:int64`; `w:num`; `bf:int64`] th in
  let gth' = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) gth in
  (FIRST_ASSUM(fun bth ->
     if concl bth = lhand(concl gth') then MP_TAC(MP gth' bth)
     else NO_TAC) THEN
   X86_BIGSTEP_TAC exec ("s"^string_of_int(n+1)))
  (asl,w);;

(* Name the output of a field operation, the 7 words at stackpointer + k. *)

let EDWARDS448_CB_ABBREV_OUT_TAC v k n (asl,w) =
  let addr = subst [mk_small_numeral k,`k:num`]
               `word_add stackpointer (word k):int64` in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rd = subst [addr,`a:int64`; sv,`s:x86state`]
             `read (memory :> bytes(a,8 * 7)) s` in
  let avoids = itlist (union o thm_frees o snd) asl (frees w) in
  let abv = mk_primed_var avoids (mk_var(v,`:num`)) in
  ABBREV_TAC(mk_eq(abv,rd)) (asl,w);;

(* The calls of the local copies of the field multiplication and squaring   *)
(* in the routines blob (mc,execth): the callee at offset off with trimmed  *)
(* code tmc, NOIBT subroutine theorem noibtth, core theorem coreth, its     *)
(* callee-saved registers regs and stack use stk, promoted to the return    *)
(* stack again with a frame that leaves the vector registers alone (they    *)
(* hold the table scan state across the calls).                             *)

let EDWARDS448_CB_LOCAL_CALL_TAC (mc,execth) off (tmc,noibtth,coreth,regs,stk)
                                 args =
  let th =
    X86_SIMD_SHARPEN_RULE noibtth
     (X86_PROMOTE_RETURN_STACK_TAC tmc coreth regs stk) in
  X86_SUBROUTINE_SIM_TAC (mc,execth,off,tmc,th)
   (args @ [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
            `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]);;

let EDWARDS448_CB_LOCAL_MUL_TAC blob off callee =
  EDWARDS448_CB_LOCAL_CALL_TAC blob off callee
   [`read RDI s`; `read RSI s`; `read RDX s`;
    `read(memory :> bytes(read RSI s,8 * 7)) s`;
    `read(memory :> bytes(read RDX s,8 * 7)) s`];;

let EDWARDS448_CB_LOCAL_SQR_TAC blob off callee =
  EDWARDS448_CB_LOCAL_CALL_TAC blob off callee
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 7)) s`];;

(* The inlined library bodies (BUTLAST of the trimmed code) at offset off of *)
(* the blob, by their CORRECT theorems.                                     *)

let edwards448_cb_butlast tmcth =
  (GEN_REWRITE_CONV RAND_CONV [tmcth] THENC REWRITE_CONV[BUTLAST_CLAUSES])
  (mk_comb(`BUTLAST:byte list->byte list`,lhs(concl tmcth)));;

let EDWARDS448_CB_INLINE2_TAC (mc,execth) off (tmcth,th) =
  X86_SUBROUTINE_SIM_TAC (mc,execth,off,edwards448_cb_butlast tmcth,th)
   [`read RDI s`; `read RSI s`; `read RDX s`;
    `read(memory :> bytes(read RSI s,8 * 7)) s`;
    `read(memory :> bytes(read RDX s,8 * 7)) s`;
    mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)];;

let EDWARDS448_CB_INLINE_OPTNEG_TAC (mc,execth) off =
  X86_SUBROUTINE_SIM_TAC
   (mc,execth,off,edwards448_cb_butlast bignum_optneg_p448_tmc,
    BIGNUM_OPTNEG_P448_CORRECT)
   [`read RDI s`; `read RSI s`; `read RDX s`;
    `read(memory :> bytes(read RDX s,8 * 7)) s`;
    mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)];;

(* The value facts of the field operations are wrapped with              *)
(* edwards448_cb_val during the simulation, so that the following           *)
(* simulations see their inputs as the named outputs and not as their       *)
(* values (the point algebra then matches the lemmas EDWARDS448_CB_*_LEMMA). *)

let edwards448_cb_val = new_definition
 `edwards448_cb_val (x:A) y <=> x = y`;;

let EDWARDS448_CB_WRAP_TAC v (asl,w) =
  let vn = mk_var(v,`:num`) in
  let isout t = t = vn || (is_comb t && rator t = `(&):num->int` && rand t = vn) in
  let rec body t = if is_imp t then body(rand t) else t in
  let target th = let b = body(concl th) in is_eq b && isout(lhs b) in
  let wrap th =
    let rec cv t = if is_imp t then RAND_CONV cv t
                   else let l,r = dest_eq t in
                        SYM(ISPECL [l;r] edwards448_cb_val) in
    CONV_RULE cv th in
  match filter (target o snd) asl with
    [] -> ALL_TAC (asl,w)
  | l -> MAP_EVERY (fun (_,th) ->
           FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
           ASSUME_TAC(wrap th)) l (asl,w);;

(* The actions, for the routines EXEC, the local mul and sqr call tactics    *)
(* and the base of the routine's RSP in the frame (stackpointer + base).     *)

let EDWARDS448_CB_ACTIONS_TAC exec (multac,sqrtac,base) =
  let act a (asl,w) =
    let n = edwards448_cb_state_num (asl,w) in
    let out v off (asl,w) =
      let avoids = itlist (union o thm_frees o snd) asl (frees w) in
      let v' = fst(dest_var(mk_primed_var avoids (mk_var(v,`:num`)))) in
      (EDWARDS448_CB_ABBREV_OUT_TAC v (base + off) (n+1) THEN
       EDWARDS448_CB_WRAP_TAC v') (asl,w) in
    match a with
      Ed448cb_steps k -> X86_STEPS_TAC exec ((n+1)--(n+k)) (asl,w)
    | Ed448cb_inline(tac,v,off) -> (tac (n+1) THEN out v off) (asl,w)
    | Ed448cb_mul(v,off) -> (multac (n+1) THEN out v off) (asl,w)
    | Ed448cb_sqr(v,off) -> (sqrtac (n+1) THEN out v off) (asl,w)
    | Ed448cb_group th -> EDWARDS448_CB_GROUP_STEP_TAC exec th (asl,w) in
  MAP_EVERY act;;

(* ------------------------------------------------------------------------- *)
(* The canonical scan states after the scan setup.                          *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_CB_FIX_REG_TAC ty (reg,target,tac) (asl,w) =
  let n = edwards448_cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let lt = list_mk_icomb "read" [reg; sv] in
  match List.filter (fun th -> let c = concl th in is_eq c && lhs c = lt)
                    (map snd asl) with
    th::_ ->
      let eqth = prove(mk_eq(rhs(concl th),target),tac) in
      (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
       ASSUME_TAC(TRANS th eqth)) (asl,w)
  | [] ->
      (SUBGOAL_THEN (mk_eq(lt,target)) ASSUME_TAC THENL [tac; ALL_TAC])
      (asl,w);;

let EDWARDS448_CB256_SCAN_INIT_TAC =
  let cvtac = REWRITE_TAC[edwards448_cb256_cvec] THEN CONV_TAC WORD_REDUCE_CONV
  and bftac = AP_TERM_TAC THEN CONV_TAC WORD_BLAST
  and seltac = REWRITE_TAC[EDWARDS448_CB_PSCAN_0]
  and xtac = REWRITE_TAC[XMM5; READ_ZEROTOP_128] THEN
             ASM_REWRITE_TAC[EDWARDS448_CB_PSCAN_0] THEN
             CONV_TAC WORD_REDUCE_CONV in
  MAP_EVERY (EDWARDS448_CB_FIX_REG_TAC `:int256`)
   [`YMM13`,`edwards448_cb256_cvec 1`,cvtac;
    `YMM14`,`edwards448_cb256_cvec 1`,cvtac;
    `YMM15`,`word_duplicate (word_zx (bf:int64):int16):int256`,bftac;
    `YMM0`,`edwards448_cb_pscan w bf 0 0:int256`,seltac;
    `YMM1`,`edwards448_cb_pscan w bf 0 32:int256`,seltac;
    `YMM2`,`edwards448_cb_pscan w bf 0 64:int256`,seltac;
    `YMM3`,`edwards448_cb_pscan w bf 0 96:int256`,seltac;
    `YMM4`,`edwards448_cb_pscan w bf 0 128:int256`,seltac] THEN
  MAP_EVERY (EDWARDS448_CB_FIX_REG_TAC `:int128`)
   [`XMM5`,`edwards448_cb_tail w bf 0`,xtac];;

let EDWARDS448_CB128_SCAN_INIT_TAC =
  let xtac = EDWARDS448_CB_XMM_READ_TAC THEN
             CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
             REWRITE_TAC[edwards448_cb128_cvec; EDWARDS448_CB_PSCAN_0] THEN
             CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
             TRY(CONV_TAC WORD_BLAST) in
  MAP_EVERY (EDWARDS448_CB_FIX_REG_TAC `:int128`)
   ([`XMM15`,edwards448_cb128_bfvec,xtac;
     `XMM13`,`edwards448_cb128_cvec 1`,xtac;
     `XMM14`,`edwards448_cb128_cvec 0`,xtac] @
    map (fun j -> mk_const("XMM"^string_of_int j,[]),
                  subst [mk_small_numeral(16 * j),`k:num`]
                   `edwards448_cb_pscan w bf 0 k:int128`,xtac) (0--9) @
    [`XMM10`,`edwards448_cb_tail w bf 0`,xtac]);;

(* ------------------------------------------------------------------------- *)
(* The point algebra of the routines, as lemmas whose hypotheses are the    *)
(* facts left by the field operations (the conditional ones as the library  *)
(* addition and subtraction state them).                                    *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_CB_REM_LT = prove
 (`!x:int z. &z = x rem &p_448 ==> z < p_448`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_LT_REM THEN
  REWRITE_TAC[INT_OF_NUM_LT; p_448] THEN CONV_TAC NUM_REDUCE_CONV);;

let EDWARDS448_CB_MOD_LT = prove
 (`!x z. z = x MOD p_448 ==> z < p_448`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MOD_LT_EQ; EDWARDS448_CB_P448_NZ]);;

(* Add the bounds z < p_448 of the equations z = x MOD p_448 and            *)
(* &z = x rem &p_448 in the assumptions, then discharge the implications   *)
(* whose antecedents follow; repeated, this makes all the conditional      *)
(* facts of a chain of field operations unconditional.                     *)

let EDWARDS448_CB_BOUNDS_TAC (asl,w) =
  let rule th = tryfind (fun l -> MATCH_MP l th)
                 [EDWARDS448_CB_MOD_LT; EDWARDS448_CB_REM_LT] in
  let have = map (concl o snd) asl in
  let bths = mapfilter (rule o snd) asl in
  let news = filter (fun th -> not (mem (concl th) have)) bths in
  MAP_EVERY ASSUME_TAC news (asl,w);;

let EDWARDS448_CB_DISCH_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) then
      MP_TAC th THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]
    else NO_TAC));;

let EDWARDS448_CB_UNCOND_TAC =
  let nimps (asl,w) = length (filter (is_imp o concl o snd) asl) in
  let rec loop k (asl,w) =
    if k = 0 || nimps (asl,w) = 0 then EDWARDS448_CB_BOUNDS_TAC (asl,w) else
    (EDWARDS448_CB_BOUNDS_TAC THEN EDWARDS448_CB_DISCH_TAC THEN loop (k - 1))
    (asl,w) in
  loop 10;;

let EDWARDS448_CB_CARRIER_CURVE = prove
 (`!P. P IN group_carrier edwards448_group
       ==> edwards_curve (integer_mod_ring p_448,&1,&d_448) P`,
  REWRITE_TAC[EDWARDS448_GROUP; e_448] THEN SET_TAC[]);;

let EDWARDS448_CB_FIELD_FACTS = prove
 (`field (integer_mod_ring p_448) /\
   &1 IN ring_carrier (integer_mod_ring p_448) /\
   &d_448 IN ring_carrier (integer_mod_ring p_448) /\
   edwards_nonsingular (integer_mod_ring p_448,&1,&d_448)`,
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  REWRITE_TAC[GSYM e_448; EDWARDS_NONSINGULAR_448] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; e_448; d_448; p_448] THEN
  CONV_TAC INT_REDUCE_CONV);;

let EDWARDS448_CB_MADD_LEMMA = prove
 (`!P Q x1 y1 z1 w1 x2 y2 k2 a b c s1 s2 e' h ab e f g X3 Y3 Z3 T3.
     P IN group_carrier edwards448_group /\
     Q IN group_carrier edwards448_group /\
     edwards448_exprojective P (x1,y1,z1,w1) /\
     edwards448_niels Q (x2,y2,k2) /\
     a = (x1 * x2) MOD p_448 /\
     b = (y1 * y2) MOD p_448 /\
     c = (w1 * k2) MOD p_448 /\
     (x1 < p_448 /\ y1 < p_448 ==> s1 = (x1 + y1) MOD p_448) /\
     (x2 < p_448 /\ y2 < p_448 ==> s2 = (x2 + y2) MOD p_448) /\
     e' = (s1 * s2) MOD p_448 /\
     (b < p_448 /\ a < p_448 ==> &h = (&b - &a) rem &p_448) /\
     (a < p_448 /\ b < p_448 ==> ab = (a + b) MOD p_448) /\
     (e' < p_448 /\ ab < p_448 ==> &e = (&e' - &ab) rem &p_448) /\
     (z1 < p_448 /\ c < p_448 ==> &f = (&z1 - &c) rem &p_448) /\
     (z1 < p_448 /\ c < p_448 ==> g = (z1 + c) MOD p_448) /\
     X3 = (e * f) MOD p_448 /\
     Y3 = (g * h) MOD p_448 /\
     Z3 = (f * g) MOD p_448 /\
     T3 = (e * h) MOD p_448
     ==> edwards448_exprojective (group_mul edwards448_group P Q)
                                 (X3,Y3,Z3,T3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EDWARDS448_CB_EXPROJECTIVE_BOUND) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [edwards448_niels]) THEN
  EDWARDS448_CB_UNCOND_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check
   (fun th -> is_eq(concl th) && lhs(concl th) = `Q:int#int`)) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && is_var(lhs(concl th)) &&
              mem (fst(dest_var(lhs(concl th))))
                  ["X3";"Y3";"Z3";"T3";"a";"b";"c";"s1";"s2";"e'";"ab";
                   "g";"k2"]))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EDWARDS448_CB_NIELS_EXPROJECTIVE o check
   (can (term_match [] `edwards448_niels P t`) o concl)) THEN
  REWRITE_TAC[edwards448_exprojective; GSYM INT_OF_NUM_REM;
              GSYM INT_OF_NUM_CLAUSES] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[edwards448_exprojective]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM;
              edwards448_exprojective] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_448`; `&1:int`; `&d_448:int`;
    `FST(P:int#int)`; `SND(P:int#int)`;
    `&x1:int`; `&y1:int`; `&z1:int`; `&w1:int`;
    `&x2:int`; `&y2:int`;
    `&x2:int`; `&y2:int`; `&1:int`; `(&x2 * &y2) rem &p_448`]
   EDWARDS_EXPROJADD) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EDWARDS448_CB_FIELD_FACTS] THEN
    ASM_SIMP_TAC[EDWARDS448_CB_CARRIER_CURVE];
    ALL_TAC] THEN
  REWRITE_TAC[EDWARDS448_GROUP; e_448] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[edwards_exprojadd; INTEGER_MOD_RING_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_CLAUSES]) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[PAIR_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let EDWARDS448_CB_DBL_LEMMA = prove
 (`!P x1 y1 z1 a b c s s2 g h e c2 f X3 Y3 Z3 T3.
     P IN group_carrier edwards448_group /\
     edwards448_projective P (x1,y1,z1) /\
     a = (x1 EXP 2) MOD p_448 /\
     b = (y1 EXP 2) MOD p_448 /\
     c = (z1 EXP 2) MOD p_448 /\
     (x1 < p_448 /\ y1 < p_448 ==> s = (x1 + y1) MOD p_448) /\
     s2 = (s EXP 2) MOD p_448 /\
     (a < p_448 /\ b < p_448 ==> g = (a + b) MOD p_448) /\
     (b < p_448 /\ a < p_448 ==> &h = (&b - &a) rem &p_448) /\
     (s2 < p_448 /\ g < p_448 ==> &e = (&s2 - &g) rem &p_448) /\
     (c < p_448 ==> c2 = (c + c) MOD p_448) /\
     (c2 < p_448 /\ g < p_448 ==> &f = (&c2 - &g) rem &p_448) /\
     X3 = (e * f) MOD p_448 /\
     Y3 = (g * h) MOD p_448 /\
     Z3 = (g * f) MOD p_448 /\
     T3 = (e * h) MOD p_448
     ==> edwards448_exprojective (group_mul edwards448_group P P)
                                 (X3,Y3,Z3,T3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EDWARDS448_CB_PROJECTIVE_BOUND) THEN
  EDWARDS448_CB_UNCOND_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && is_var(lhs(concl th)) &&
              mem (fst(dest_var(lhs(concl th))))
                  ["X3";"Y3";"Z3";"T3";"a";"b";"c";"s";"s2";"g";"c2"]))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[edwards448_projective]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM;
              edwards448_exprojective] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_448`; `&1:int`; `&d_448:int`;
    `FST(P:int#int)`; `SND(P:int#int)`;
    `&x1:int`; `&y1:int`; `&z1:int`]
   EDWARDS_PREXPROJDOUBLE) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EDWARDS448_CB_FIELD_FACTS] THEN
    ASM_SIMP_TAC[EDWARDS448_CB_CARRIER_CURVE];
    ALL_TAC] THEN
  REWRITE_TAC[EDWARDS448_GROUP; e_448] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[edwards_prexprojdouble; INTEGER_MOD_RING_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_CLAUSES]) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[PAIR_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The comb digits as computed by the main code. Each digit reads two pairs  *)
(* of words a, b and c, d of the scalar word w and gathers 6 teeth at stride *)
(* 15: teeth 0..4 from the 64-bit chunk c1 = word_subword (word_join b a)    *)
(* (r1,64) at bits 0, 15, ..., 60, tooth 5 from the chunk c2 =               *)
(* word_subword (word_join d c) (r2,64) at bit 0; the result is r9 = the     *)
(* negation flag and r8 = index + 1. With the comb mathematics applied to w  *)
(* itself in round 14 (bit 90 * m + 15 * t + 14 of w is tooth t of block m), *)
(* the digit of block m of w is edwards448_comb_comb w m 14, and for         *)
(* w = 2^(14 - i) * u this is edwards448_comb_comb u m i.                    *)
(* ------------------------------------------------------------------------- *)

let edwards448_cb_dwin = new_definition
 `edwards448_cb_dwin x1 x2 =
    (x1 DIV 2 EXP 0) MOD 2 + (x1 DIV 2 EXP 15) MOD 2 * 2 +
    (x1 DIV 2 EXP 30) MOD 2 * 4 + (x1 DIV 2 EXP 45) MOD 2 * 8 +
    (x1 DIV 2 EXP 60) MOD 2 * 16 +
    (x2 DIV 2 EXP 0) MOD 2 * 32`;;

let edwards448_cb_dneg = new_definition
 `edwards448_cb_dneg v = if v < 32 then 1 else 0`;;

let edwards448_cb_didx = new_definition
 `edwards448_cb_didx v = if v < 32 then 31 - v else v - 32`;;

let EDWARDS448_CB_VAL_BIT = prove
 (`!(x:N word) k. (val x DIV 2 EXP k) MOD 2 = bitval(bit k x)`,
  REWRITE_TAC[BIT_VAL; BITVAL_ODD]);;

let EDWARDS448_CB_DIGIT_TAC =
  REWRITE_TAC[edwards448_cb_dwin; edwards448_cb_dneg; edwards448_cb_didx;
              EDWARDS448_CB_VAL_BIT] THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_USHR;
              DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun k ->
    BOOL_CASES_TAC (subst [mk_small_numeral k,`k:num`] `bit k (c1:int64)`))
   [0; 15; 30; 45; 60] THEN
  BOOL_CASES_TAC `bit 0 (c2:int64)` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV);;

(* The r8 and r9 terms of the digit code at pc + off (len bytes, n           *)
(* instructions) reading the scalar words at [rsp + qoff1], [rsp + qoff1 +   *)
(* 8] (chunk c1, shift r1) and [rsp + qoff2], [rsp + qoff2 + 8] (chunk c2,   *)
(* shift r2), as functions of c1 and c2.                                     *)

let edwards448_cb_digit_terms (tmc,execth) (off,len,qoff1,r1,qoff2,r2,n) =
  let same = (qoff2 = qoff1 + 8) in
  let tm = subst [tmc,`tmc:num->num->byte list`;
                  mk_small_numeral off,`off:num`;
                  mk_small_numeral (off + len),`offe:num`;
                  mk_small_numeral qoff1,`qoff1:num`;
                  mk_small_numeral (qoff1 + 8),`qoff18:num`;
                  mk_small_numeral qoff2,`qoff2:num`;
                  mk_small_numeral (qoff2 + 8),`qoff28:num`]
   (if same then
    `!pc tables sp a b d.
     ensures x86
      (\s. bytes_loaded s (word pc) (tmc pc (tables:num)) /\
           read RIP s = word(pc + off) /\
           read RSP s = sp /\
           read (memory :> bytes64 (word_add sp (word qoff1))) s = a /\
           read (memory :> bytes64 (word_add sp (word qoff18))) s = b /\
           read (memory :> bytes64 (word_add sp (word qoff28))) s = d)
      (\s. read RIP s = word(pc + offe))
      (MAYCHANGE [RIP; RAX; RCX; RDX; R8; R9] ,, MAYCHANGE SOME_FLAGS)`
    else
    `!pc tables sp a b c d.
     ensures x86
      (\s. bytes_loaded s (word pc) (tmc pc (tables:num)) /\
           read RIP s = word(pc + off) /\
           read RSP s = sp /\
           read (memory :> bytes64 (word_add sp (word qoff1))) s = a /\
           read (memory :> bytes64 (word_add sp (word qoff18))) s = b /\
           read (memory :> bytes64 (word_add sp (word qoff2))) s = c /\
           read (memory :> bytes64 (word_add sp (word qoff28))) s = d)
      (\s. read RIP s = word(pc + offe))
      (MAYCHANGE [RIP; RAX; RCX; RDX; R8; R9] ,, MAYCHANGE SOME_FLAGS)`) in
  let _,gls,_ = (REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
                 ENSURES_INIT_TAC "s0" THEN
                 X86_STEPS_TAC execth (1--n)) ([],tm) in
  let asl = map (concl o snd) (fst(hd gls)) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let get r = rand(find (fun t -> is_eq t &&
     lhand t = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                            [r;sv])) asl) in
  let ctm1 = subst [mk_small_numeral r1,`r:num`]
    `word_subword (word_join (b:int64) (a:int64):int128) (r,64):int64`
  and ctm2 = subst [mk_small_numeral r2,`r:num`]
    (if same
     then `word_subword (word_join (d:int64) (b:int64):int128) (r,64):int64`
     else `word_subword (word_join (d:int64) (c:int64):int128) (r,64):int64`) in
  let abs t = subst [`c1:int64`,ctm1; `c2:int64`,ctm2] t in
  abs(get `R8`), abs(get `R9`);;

let EDWARDS448_CB_MOD2_TRUNC = prove
 (`!x k n. k < n
           ==> ((x MOD 2 EXP n) DIV 2 EXP k) MOD 2 = (x DIV 2 EXP k) MOD 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DIV_MOD] THEN
  SUBGOAL_THEN `2 EXP k * 2 = 2 EXP (k + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN n (k + 1) = k + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let EDWARDS448_CB_VAL_JOIN_64 = prove
 (`!(a:int64) (b:int64).
     val(word_join b a:int128) = val a + 2 EXP 64 * val b`,
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_64; DIMINDEX_128; ARITH; ADD_SYM]);;

let EDWARDS448_CB_JOIN_BIT = prove
 (`!(a:int64) (b:int64) k. k < 128
     ==> ((val a + 2 EXP 64 * val b) DIV 2 EXP k) MOD 2 =
         bitval(if k < 64 then bit k a else bit (k - 64) b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM EDWARDS448_CB_VAL_JOIN_64; EDWARDS448_CB_VAL_BIT] THEN
  ASM_REWRITE_TAC[BIT_WORD_JOIN; DIMINDEX_64; DIMINDEX_128]);;

let EDWARDS448_CB_CHUNK_BIT = prove
 (`!W q r t (a:int64) (b:int64).
     (W DIV 2 EXP (64 * q)) MOD 2 EXP 128 = val a + 2 EXP 64 * val b /\
     r < 64 /\ t < 64 /\ r + t < 128
     ==> (val(word_subword (word_join b a:int128) (r,64):int64) DIV
          2 EXP t) MOD 2 =
         (W DIV 2 EXP (64 * q + r + t)) MOD 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EDWARDS448_CB_VAL_BIT] THEN
  REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int64`; `b:int64`; `r + t:num`] EDWARDS448_CB_JOIN_BIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MP_TAC(SPECL [`W DIV 2 EXP (64 * q)`; `r + t:num`; `128`]
    EDWARDS448_CB_MOD2_TRUNC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; ADD_ASSOC]);;

let EDWARDS448_CB_DWIN_WINDOW = prove
 (`!W m (a:int64) (b:int64) (c:int64) (d:int64) q1 r1 q2 r2.
     (W DIV 2 EXP (64 * q1)) MOD 2 EXP 128 = val a + 2 EXP 64 * val b /\
     (W DIV 2 EXP (64 * q2)) MOD 2 EXP 128 = val c + 2 EXP 64 * val d /\
     64 * q1 + r1 = 14 + 90 * m /\ r1 < 64 /\ r1 + 60 < 128 /\
     64 * q2 + r2 = 89 + 90 * m /\ r2 < 64 /\ r2 < 128
     ==> edwards448_cb_dwin
           (val(word_subword (word_join b a:int128) (r1,64):int64))
           (val(word_subword (word_join d c:int128) (r2,64):int64)) =
         edwards448_comb_window W m 14`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun (k,ch) ->
    let x,q,r,a,b,e =
      if ch = 1 then
        `val(word_subword (word_join (b:int64) (a:int64):int128)
                          (r1,64):int64)`,
                     `q1:num`,`r1:num`,`a:int64`,`b:int64`,k
      else
        `val(word_subword (word_join (d:int64) (c:int64):int128)
                          (r2,64):int64)`,
           `q2:num`,`r2:num`,`c:int64`,`d:int64`,k + 75 in
    let lhs = subst [x,`x:num`; mk_small_numeral k,`k:num`]
                `(x DIV 2 EXP k) MOD 2`
    and rhs = subst [mk_small_numeral e,`e:num`]
                `(W DIV 2 EXP (90 * m + e + 14)) MOD 2` in
    SUBGOAL_THEN (mk_eq(lhs,rhs)) ASSUME_TAC THENL
     [MP_TAC(SPECL [`W:num`; q; r; mk_small_numeral k; a; b]
        EDWARDS448_CB_CHUNK_BIT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC])
   [0,1; 15,1; 30,1; 45,1; 60,1; 0,2] THEN
  ASM_REWRITE_TAC[edwards448_cb_dwin] THEN
  REWRITE_TAC[edwards448_comb_window] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV THENC DEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES] THEN
  REWRITE_TAC[ADD_AC] THEN ARITH_TAC);;

let EDWARDS448_CB_DIGIT_IDX_NEG = prove
 (`!u m i. edwards448_cb_didx (edwards448_comb_window u m i) =
           edwards448_comb_idx u m i /\
           edwards448_cb_dneg (edwards448_comb_window u m i) =
           (if edwards448_comb_neg u m i then 1 else 0)`,
  REWRITE_TAC[edwards448_cb_didx; edwards448_cb_dneg; edwards448_comb_idx;
              edwards448_comb_neg] THEN
  MESON_TAC[]);;

let EDWARDS448_CB_WL_CHUNK = prove
 (`!(l:int64 list) a b r.
     (bignum_of_wordlist (APPEND l (CONS a (CONS b r))) DIV
      2 EXP (64 * LENGTH l)) MOD 2 EXP 128 =
     val a + 2 EXP 64 * val b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIGNUM_OF_WORDLIST_APPEND] THEN
  SUBGOAL_THEN
   `(bignum_of_wordlist l +
     2 EXP (64 * LENGTH l) * bignum_of_wordlist (CONS a (CONS b r))) DIV
    2 EXP (64 * LENGTH l) =
    bignum_of_wordlist (CONS a (CONS b r))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `bignum_of_wordlist (l:int64 list)` THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_BOUND_LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `bignum_of_wordlist (r:int64 list)` THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let EDWARDS448_CB_VAL_IMP_WORD = prove
 (`!(t:int64) n. val t = n ==> t = word n`,
  MESON_TAC[WORD_VAL]);;

(* The digit theorems of the main code (trimmed code tmcth with EXEC         *)
(* execth, the digit code of block 1 at (off,len,n)), one for each block m:  *)
(*   bignum_of_wordlist [h0; ...; h8] = W                                    *)
(*   ==> r8 = word(edwards448_comb_idx W m 14 + 1) /\                        *)
(*       r9 = word(if edwards448_comb_neg W m 14 then 1 else 0).             *)

let EDWARDS448_CB_DIGIT_THMS tmcth execth scalarw (off,len,n) =
  let tmc = repeat rator (lhs(snd(strip_forall(concl tmcth)))) in
  let qr m = let p1 = 14 + 90 * m and p2 = 89 + 90 * m in
             (p1 / 64,p1 mod 64,p2 / 64,p2 mod 64) in
  let q1b,r1b,q2b,r2b = qr 1 in
  let r8t,r9t = edwards448_cb_digit_terms (tmc,execth)
    (off,len,scalarw + 8 * q1b,r1b,scalarw + 8 * q2b,r2b,n) in
  let digth =
    prove(mk_conj(mk_eq(mk_comb(`val:int64->num`,r8t),
                    `edwards448_cb_didx (edwards448_cb_dwin (val(c1:int64))
                                                (val(c2:int64))) + 1`),
                  mk_eq(mk_comb(`val:int64->num`,r9t),
                    `edwards448_cb_dneg (edwards448_cb_dwin (val(c1:int64))
                                                (val(c2:int64)))`)),
          EDWARDS448_CB_DIGIT_TAC) in
  let lemma m =
    let q1,r1,q2,r2 = qr m in
    let hs = map (fun k -> mk_var("h"^string_of_int k,`:int64`)) (0--8) in
    let chunk q r = list_mk_comb(`word_subword:int128->num#num->int64`,
                [list_mk_comb(`word_join:int64->int64->int128`,
                              [el (q+1) hs; el q hs]);
                 mk_pair(mk_small_numeral r,`64`)]) in
    let ct1 = chunk q1 r1 and ct2 = chunk q2 r2 in
    let mt = mk_small_numeral m in
    let wl = mk_list(hs,`:int64`) in
    let inst t = subst [ct1,`c1:int64`; ct2,`c2:int64`] t in
    let tm = subst [wl,`wl:int64 list`; mt,`m:num`;
                    inst r8t,`r8t:int64`; inst r9t,`r9t:int64`]
     `!W. bignum_of_wordlist wl = W
          ==> (r8t:int64) = word(edwards448_comb_idx W m 14 + 1) /\
              (r9t:int64) =
              word(if edwards448_comb_neg W m 14 then 1 else 0)` in
    let chunkth q =
      let l = mk_list(fst(chop_list q hs),`:int64`)
      and rest = mk_list(snd(chop_list (q+2) hs),`:int64`) in
      CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV)
       (REWRITE_RULE[APPEND]
         (ISPECL [l; el q hs; el (q+1) hs; rest] EDWARDS448_CB_WL_CHUNK)) in
    prove(tm,
     GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
     CONJ_TAC THEN MATCH_MP_TAC EDWARDS448_CB_VAL_IMP_WORD THEN
     REWRITE_TAC[INST [ct1,`c1:int64`; ct2,`c2:int64`] digth] THEN
     (MP_TAC(SPECL [mk_comb(`bignum_of_wordlist`,wl); mt;
                    el q1 hs; el (q1+1) hs; el q2 hs; el (q2+1) hs;
                    mk_small_numeral q1; mk_small_numeral r1;
                    mk_small_numeral q2; mk_small_numeral r2]
              EDWARDS448_CB_DWIN_WINDOW) THEN
      REWRITE_TAC[chunkth q1; chunkth q2] THEN CONV_TAC NUM_REDUCE_CONV THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPECL [mk_comb(`bignum_of_wordlist`,wl); mt; `14`]
        EDWARDS448_CB_DIGIT_IDX_NEG) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[])) in
  map lemma (0--4);;

(* The digit of w = 2^(14 - i) * u is the comb digit of u in round i. *)

let EDWARDS448_CB_DIV_SHIFT = prove
 (`!u a k. (2 EXP a * u) DIV 2 EXP (a + k) = u DIV 2 EXP k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ]);;

let EDWARDS448_CB_SBIT_SHIFT = prove
 (`!u j p. edwards448_comb_sbit (2 EXP j * u) (p + j) =
           edwards448_comb_sbit u p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards448_comb_sbit] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[EDWARDS448_CB_DIV_SHIFT]);;

let EDWARDS448_CB_COMB_SHIFT = prove
 (`!u m i. i <= 14
           ==> edwards448_comb_comb (2 EXP (14 - i) * u) m 14 =
               edwards448_comb_comb u m i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards448_comb_comb] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `90 * m + 15 * t + 14 = (90 * m + 15 * t + i) + (14 - i)`
  SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[EDWARDS448_CB_SBIT_SHIFT]]);;

(* ------------------------------------------------------------------------- *)
(* The statements of the three local routines on the routines blob mc, at    *)
(* offset off. They work on the frame of the main code just above their      *)
(* return address (stackpointer): the accumulator (X,Y,Z,T) at 8, the        *)
(* selected entry (x,y,k) at 232. Their own frames, with those of the calls  *)
(* of the local multiplication and squaring, take 424 (mixed addition), 400  *)
(* or 504 (doubling, with the 216 bytes of the alt squaring) and 8           *)
(* (selection) bytes below the return address.                               *)
(* ------------------------------------------------------------------------- *)

let edwards448_cb_pc0 tm =
  rhs(concl(TRY_CONV(ONCE_DEPTH_CONV
    (GEN_REWRITE_CONV I [ARITH_RULE `x + 0 = x`])) tm));;

let edwards448_cb_madd_goal mc off =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `!x1 y1 z1 w1 x2 y2 k2 win w bf neg pc stackpointer returnaddress.
     0 < val bf /\ val bf <= 32 /\
     ALL (nonoverlapping (word_sub stackpointer (word 424),824))
         [(word pc,LENGTH (mc:byte list)); (win,5376)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RCX s = win /\ read R8 s = bf /\ read R9 s = neg /\
               read (memory :> bytes(word_add stackpointer (word 8),8 * 7)) s =
               x1 /\
               read (memory :> bytes(word_add stackpointer (word 64),8 * 7)) s =
               y1 /\
               read (memory :> bytes(word_add stackpointer (word 120),8 * 7))
                    s = z1 /\
               read (memory :> bytes(word_add stackpointer (word 176),8 * 7))
                    s = w1 /\
               read (memory :> bytes(word_add stackpointer (word 232),8 * 7))
                    s = x2 /\
               read (memory :> bytes(word_add stackpointer (word 288),8 * 7))
                    s = y2 /\
               read (memory :> bytes(word_add stackpointer (word 344),8 * 7))
                    s = k2 /\
               read (memory :> bytes(win,5376)) s = w)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P Q. P IN group_carrier edwards448_group /\
                      Q IN group_carrier edwards448_group /\
                      edwards448_exprojective P (x1,y1,z1,w1) /\
                      edwards448_niels Q (x2,y2,k2)
                      ==> edwards448_exprojective
                           (group_mul edwards448_group P Q)
                           (read (memory :> bytes(word_add stackpointer
                                   (word 8),8 * 7)) s,
                            read (memory :> bytes(word_add stackpointer
                                   (word 64),8 * 7)) s,
                            read (memory :> bytes(word_add stackpointer
                                   (word 120),8 * 7)) s,
                            read (memory :> bytes(word_add stackpointer
                                   (word 176),8 * 7)) s)) /\
               (edwards448_cb_selok w (val bf)
                ==> (read (memory :> bytes(word_add stackpointer
                            (word 232),8 * 7)) s,
                     read (memory :> bytes(word_add stackpointer
                            (word 288),8 * 7)) s,
                     read (memory :> bytes(word_add stackpointer
                            (word 344),8 * 7)) s) =
                    edwards448_cb_sel w (val bf) (val neg)))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 8),392);
             memory :> bytes(word_sub stackpointer (word 424),424)])`);;

let edwards448_cb_dbl_goal mc off frame =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`;
                            mk_small_numeral frame,`frame:num`;
                            mk_small_numeral (frame + 232),`region:num`]
 `!x1 y1 z1 pc stackpointer returnaddress.
     nonoverlapping (word_sub stackpointer (word frame),region)
                    (word pc,LENGTH (mc:byte list))
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read (memory :> bytes(word_add stackpointer (word 8),8 * 7)) s =
               x1 /\
               read (memory :> bytes(word_add stackpointer (word 64),8 * 7)) s =
               y1 /\
               read (memory :> bytes(word_add stackpointer (word 120),8 * 7))
                    s = z1)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P. P IN group_carrier edwards448_group /\
                    edwards448_projective P (x1,y1,z1)
                    ==> edwards448_exprojective
                         (group_mul edwards448_group P P)
                         (read (memory :> bytes(word_add stackpointer
                                 (word 8),8 * 7)) s,
                          read (memory :> bytes(word_add stackpointer
                                 (word 64),8 * 7)) s,
                          read (memory :> bytes(word_add stackpointer
                                 (word 120),8 * 7)) s,
                          read (memory :> bytes(word_add stackpointer
                                 (word 176),8 * 7)) s)))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 8),224);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`);;

let edwards448_cb_select_goal mc off =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `!out win w bf neg pc stackpointer returnaddress.
     0 < val bf /\ val bf <= 32 /\
     ALL (nonoverlapping (out,168))
         [(word pc,LENGTH (mc:byte list)); (win,5376);
          (word_sub stackpointer (word 8),16)] /\
     ALL (nonoverlapping (word_sub stackpointer (word 8),16))
         [(word pc,LENGTH (mc:byte list)); (win,5376)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDX s = out /\ read RCX s = win /\
               read R8 s = bf /\ read R9 s = neg /\
               read (memory :> bytes(win,5376)) s = w)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (edwards448_cb_selok w (val bf)
                ==> (read (memory :> bytes(out,8 * 7)) s,
                     read (memory :> bytes(word_add out (word 56),8 * 7)) s,
                     read (memory :> bytes(word_add out (word 112),8 * 7)) s) =
                    edwards448_cb_sel w (val bf) (val neg)))
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,168);
                      memory :> bytes(word_sub stackpointer (word 8),8)])`);;

(* ------------------------------------------------------------------------- *)
(* The opening of a routine proof: the variables vars of the statement,      *)
(* the frame of the given size below the return address, the callee-saved   *)
(* registers, then the tactic pretac and the initial state.                  *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_CB_ROUTINE_INTRO_TAC execth vars frame pretac =
  MAP_EVERY X_GEN_TAC vars THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst execth] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  pretac THEN
  ENSURES_INIT_TAC "s0";;

let EDWARDS448_CB_SELECT_INTRO_TAC execth pretac =
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; SOME_FLAGS; fst execth] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  pretac THEN
  ENSURES_INIT_TAC "s0";;

(* ------------------------------------------------------------------------- *)
(* The mathematics of the main code of the comb.                             *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_CB_ZPOW_IN = prove
 (`!a. group_zpow edwards448_group F_448 a IN group_carrier edwards448_group`,
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448]);;

(* One routine call of the comb: the first entry (copied with z = 1 and the  *)
(* product x * y), the addition of block m < 4, the doubling and the        *)
(* addition of the top block after it.                                       *)

let EDWARDS448_CB_FIRST_STEP = prove
 (`!u x y k.
     edwards448_niels
      (group_zpow edwards448_group F_448 (edwards448_comb_comb u 4 14))
      (x,y,k)
     ==> edwards448_exprojective
          (group_zpow edwards448_group F_448 (edwards448_comb_acc u 14 4))
          (x,y,1,(x * y) MOD p_448)`,
  REWRITE_TAC[EDWARDS448_COMB_ACC_FIRST_GROUP;
              EDWARDS448_CB_NIELS_EXPROJECTIVE]);;

let EDWARDS448_CB_ADD_STEP = prove
 (`!u i m t1 t2 t3.
     i < 15 /\ m < 4 /\
     edwards448_exprojective
      (group_zpow edwards448_group F_448 (edwards448_comb_acc u i (m + 1))) t1 /\
     edwards448_niels
      (group_zpow edwards448_group F_448 (edwards448_comb_comb u m i)) t2 /\
     (!P Q. P IN group_carrier edwards448_group /\
            Q IN group_carrier edwards448_group /\
            edwards448_exprojective P t1 /\ edwards448_niels Q t2
            ==> edwards448_exprojective (group_mul edwards448_group P Q) t3)
     ==> edwards448_exprojective
          (group_zpow edwards448_group F_448 (edwards448_comb_acc u i m)) t3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `m:num`] EDWARDS448_COMB_ACC_STEP_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[EDWARDS448_CB_ZPOW_IN]);;

let EDWARDS448_CB_DOUBLE_STEP = prove
 (`!a t1 t3.
     edwards448_projective (group_zpow edwards448_group F_448 a) t1 /\
     (!P. P IN group_carrier edwards448_group /\ edwards448_projective P t1
          ==> edwards448_exprojective (group_mul edwards448_group P P) t3)
     ==> edwards448_exprojective
          (group_mul edwards448_group (group_zpow edwards448_group F_448 a)
                                      (group_zpow edwards448_group F_448 a))
          t3`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[EDWARDS448_CB_ZPOW_IN]);;

let EDWARDS448_CB_ADD_TOP = prove
 (`!u i t1 t2 t3.
     i < 14 /\
     edwards448_exprojective
      (group_mul edwards448_group
        (group_zpow edwards448_group F_448 (edwards448_comb_acc u (i + 1) 0))
        (group_zpow edwards448_group F_448 (edwards448_comb_acc u (i + 1) 0)))
      t1 /\
     edwards448_niels
      (group_zpow edwards448_group F_448 (edwards448_comb_comb u 4 i)) t2 /\
     (!P Q. P IN group_carrier edwards448_group /\
            Q IN group_carrier edwards448_group /\
            edwards448_exprojective P t1 /\ edwards448_niels Q t2
            ==> edwards448_exprojective (group_mul edwards448_group P Q) t3)
     ==> edwards448_exprojective
          (group_zpow edwards448_group F_448 (edwards448_comb_acc u i 4)) t3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`] EDWARDS448_COMB_ACC_DOUBLE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[EDWARDS448_CB_ZPOW_IN] THEN
  MATCH_MP_TAC GROUP_MUL THEN REWRITE_TAC[EDWARDS448_CB_ZPOW_IN]);;

(* The negation of an entry by the selection. *)

let EDWARDS448_CB_NIELS_NEG = prove
 (`!P x y k. edwards448_niels P (x,y,k)
             ==> edwards448_niels (group_inv edwards448_group P)
                  ((p_448 - x) MOD p_448,y,(p_448 - k) MOD p_448)`,
  REWRITE_TAC[edwards448_niels] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `x <= p_448 /\ (d_448 * x * y) MOD p_448 <= p_448`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LT_IMP_LE THEN
    ASM_REWRITE_TAC[MOD_LT_EQ; EDWARDS448_CB_P448_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[EDWARDS448_GROUP; edwards_neg; PAIR_EQ;
                  INTEGER_MOD_RING_CLAUSES; MOD_LT_EQ; EDWARDS448_CB_P448_NZ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_REM] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; GSYM INT_OF_NUM_REM;
               GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONJ_TAC THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The table windows of the routine calls and the selected entries.          *)
(* ------------------------------------------------------------------------- *)

let edwards448_cb_win = new_definition
 `edwards448_cb_win t m =
    (t DIV 2 EXP (8 * (5376 * (4 - m)))) MOD 2 EXP (8 * 5376)`;;

let EDWARDS448_CB_WIN_READ = prove
 (`!s tab t m.
     read (memory :> bytes(tab,26880)) s = t /\ m <= 4
     ==> read (memory :> bytes(word_add tab (word(5376 * (4 - m))),5376)) s =
         edwards448_cb_win t m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[edwards448_cb_win] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let EDWARDS448_CB_WIN_FIELDS = prove
 (`!s tab t m idx.
     read (memory :> bytes(tab,26880)) s = t /\ m <= 4 /\ idx < 32
     ==> edwards448_cb_selx (edwards448_cb_win t m) (idx + 1) =
         bignum_from_memory
          (word_add tab (word(5376 * (4 - m) + 160 * idx)),7) s /\
         edwards448_cb_sely (edwards448_cb_win t m) (idx + 1) =
         bignum_from_memory
          (word_add tab (word(5376 * (4 - m) + 160 * idx + 56)),7) s /\
         edwards448_cb_selk (edwards448_cb_win t m) (idx + 1) =
         bignum_from_memory
          (word_add tab (word(5376 * (4 - m) + 160 * idx + 112)),6) s +
         2 EXP 384 *
         bignum_from_memory
          (word_add tab (word(5376 * (4 - m) + 5120 + 8 * idx)),1) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:x86state`; `tab:int64`; `t:num`; `m:num`]
    EDWARDS448_CB_WIN_READ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[edwards448_cb_selx; edwards448_cb_sely; edwards448_cb_selk;
              ADD_SUB] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `1280 * idx = 8 * (160 * idx)`;
              ARITH_RULE `1280 * idx + 448 = 8 * (160 * idx + 56)`;
              ARITH_RULE `1280 * idx + 896 = 8 * (160 * idx + 112)`;
              ARITH_RULE `40960 + 64 * idx = 8 * (5120 + 8 * idx)`;
              ARITH_RULE `448 = 8 * 56`; ARITH_RULE `384 = 8 * 48`;
              ARITH_RULE `64 = 8 * 8`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  REPEAT CONJ_TAC THEN TRY(AP_TERM_TAC) THEN
  TRY(AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[PAIR_EQ] THEN
      (CONJ_TAC THENL [CONV_TAC WORD_RULE; ASM_ARITH_TAC])) THEN
  BINOP_TAC THEN TRY AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN
  (CONJ_TAC THENL [CONV_TAC WORD_RULE; ASM_ARITH_TAC]));;

(* The entry selected by a routine call represents the signed multiple of    *)
(* F_448, for the table lemma tableth of the proof.                          *)

let EDWARDS448_CB_WIN_SEL tableth =
  let t = rand(lhand(concl tableth)) in
  let tm = subst [t,`t:num`]
   `!s tab m idx neg.
     read (memory :> bytes(tab,26880)) s = t /\ m <= 4 /\ idx < 32
     ==> edwards448_cb_selok (edwards448_cb_win t m) (idx + 1) /\
         edwards448_niels
          (group_zpow edwards448_group F_448
            (if neg then --(edwards448_comb_entry m idx)
             else edwards448_comb_entry m idx))
          (edwards448_cb_sel (edwards448_cb_win t m) (idx + 1)
                             (if neg then 1 else 0))` in
  prove(tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:x86state`; `tab:int64`; t; `m:num`; `idx:num`]
    EDWARDS448_CB_WIN_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP tableth) THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `idx:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[edwards448_cb_selok; edwards448_cb_sel] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC
   (`bignum_from_memory
      (word_add tab (word(5376 * (4 - m) + 160 * idx + 112)),6) s +
     2 EXP 384 *
     bignum_from_memory
      (word_add tab (word(5376 * (4 - m) + 5120 + 8 * idx)),1) s`,
    `k:num`) THEN
  SPEC_TAC
   (`bignum_from_memory
      (word_add tab (word(5376 * (4 - m) + 160 * idx + 56)),7) s`,`y:num`) THEN
  SPEC_TAC
   (`bignum_from_memory
      (word_add tab (word(5376 * (4 - m) + 160 * idx)),7) s`,`x:num`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [edwards448_niels]) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `k:num`)) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; EDWARDS448_CB_P448_NZ] THEN
  REWRITE_TAC[edwards448_cb_optneg] THEN
  ASM_CASES_TAC `neg:bool` THEN ASM_REWRITE_TAC[ARITH_EQ] THENL
   [REWRITE_TAC[EDWARDS448_COMB_ZPOW_NEG] THEN
    MATCH_MP_TAC EDWARDS448_CB_NIELS_NEG THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[edwards448_niels]]);;

(* ------------------------------------------------------------------------- *)
(* The end of a scanning routine, from the state after its last scan group:  *)
(* the store of the selected entry at out (5 + 1 AVX2 stores, or 10 + 1     *)
(* SSE2 stores), the words of the stored entry, the two inlined optional    *)
(* negations (x and k, in place) and the return.                             *)
(* ------------------------------------------------------------------------- *)

let edwards448_cb_addr outv i =
  if i = 0 then outv else
  match outv with
    Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),k)) when is_numeral k ->
      mk_comb(mk_comb(`word_add:int64->int64->int64`,b),
              mk_comb(`word:num->int64`,
                      mk_small_numeral(dest_small_numeral k + i)))
  | _ -> mk_comb(mk_comb(`word_add:int64->int64->int64`,outv),
                 mk_comb(`word:num->int64`,mk_small_numeral i));;

let EDWARDS448_CB_SEL_WORDS_TAC outv (asl,w) =
  let n = edwards448_cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let bth = find (fun th -> concl th = `val(bf:int64) <= 32`) (map snd asl)
  and pth = find (fun th -> concl th = `0 < val(bf:int64)`) (map snd asl) in
  let ths = CONJUNCTS EDWARDS448_CB_WORD_OF_PSCAN @
            map (fun th -> GEN_ALL(DISCH_ALL th))
                (CONJUNCTS(UNDISCH(SPEC_ALL EDWARDS448_CB_WORD_OF_TSCAN))) in
  let fix i (asl,w) =
    let lt = list_mk_icomb "read"
              [list_mk_icomb ":>" [`memory`;
                 mk_comb(`bytes64`,edwards448_cb_addr outv (8 * i))]; sv] in
    let th = find (fun th -> let c = concl th in is_eq c && lhs c = lt)
                  (map snd asl) in
    let tm = rhs(concl th) in
    let eth = tryfind (fun lth ->
       let ith = PART_MATCH (if is_imp(snd(strip_forall(concl lth)))
                             then lhand o rand else lhand) lth tm in
       let ith' =
         if is_imp(concl ith) then
           let ant = lhand(concl ith) in
           MP ith (EQT_ELIM((REWRITE_CONV[bth; pth] THENC
                             NUM_REDUCE_CONV) ant))
         else PROVE_HYP (CONJ pth (SPEC `32` (GEN `n:num` bth))) ith in
       CONV_RULE(RAND_CONV(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV) THENC
                           REWRITE_CONV[ADD_CLAUSES])) ith') ths in
    (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
     ASSUME_TAC(TRANS th eth)) (asl,w) in
  MAP_EVERY fix (0--20) (asl,w);;

(* The three fields of the stored entry, before the negations. *)

let EDWARDS448_CB_FIELDS_TAC outv (asl,w) =
  let n = edwards448_cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let j1,j2 = CONJ_PAIR EDWARDS448_CB_JOIN in
  let fld (k,dth,jth) =
    let lt = subst [edwards448_cb_addr outv k,`a:int64`; sv,`s:x86state`]
              `read (memory :> bytes(a,8 * 7)) s` in
    let rt = list_mk_comb(fst(strip_comb(lhs(snd(strip_forall(concl dth))))),
                          [`w:num`; `val(bf:int64)`]) in
    SUBGOAL_THEN (mk_eq(lt,rt)) ASSUME_TAC THENL
     [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[dth; GSYM jth] THEN
      REWRITE_TAC[GSYM ADD_ASSOC; ADD_CLAUSES] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REFL_TAC;
      ALL_TAC] in
  MAP_EVERY fld [0,edwards448_cb_selx,j1; 56,edwards448_cb_sely,j1;
                 112,edwards448_cb_selk,j2] (asl,w);;

let EDWARDS448_CB_SUBWORD_JOIN_LO = prove
 (`!(h:int128) (l:int128). word_subword (word_join h l:int256) (0,128) = l`,
  CONV_TAC WORD_BLAST);;

let EDWARDS448_CB_STORE_TAC execth outv nstore =
  fun (asl,w) ->
    let k = edwards448_cb_state_num (asl,w) in
    (X86_STEPS_TAC execth ((k+1)--(k+nstore)) THEN
     RULE_ASSUM_TAC(REWRITE_RULE[EDWARDS448_CB_ZX_ZX; EDWARDS448_CB_ZX_JOIN;
                                 EDWARDS448_CB_SUBWORD_JOIN_LO]) THEN
     MEMORY_SPLIT_TAC 0 THEN MEMORY_SPLIT_TAC 1 THEN
     EDWARDS448_CB_SEL_WORDS_TAC outv THEN
     EDWARDS448_CB_FIELDS_TAC outv) (asl,w);;

(* The selection claim at the end, from the facts of the two negations. *)

let EDWARDS448_CB_SEL_TAC =
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  REWRITE_TAC[edwards448_cb_selok; edwards448_cb_sel; edwards448_cb_optneg] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_EQ_0; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];;

(* The stores of the AVX2 / SSE2 accumulators (with ghost tops for the      *)
(* 128-bit ones) and the words of the stored entry.                          *)

let EDWARDS448_CB_YMMSTORE_TAC execth outv ns =
  EDWARDS448_CB_XMM_EXISTSTOP_TAC 5 THEN
  EDWARDS448_CB_STORE_TAC execth outv ns;;

let EDWARDS448_CB_XMMSTORE_TAC execth outv ns =
  MAP_EVERY EDWARDS448_CB_XMM_EXISTSTOP_TAC (0--10) THEN
  EDWARDS448_CB_STORE_TAC execth outv ns;;

(* The point algebra at the end of the mixed addition and the doubling. *)

let EDWARDS448_CB_MADD_POINT_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[edwards448_cb_val]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC EDWARDS448_CB_MADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`x1:num`; `y1:num`; `z1:num`; `w1:num`; `x2:num`; `y2:num`; `k2:num`;
    `a:num`; `b:num`; `c:num`; `s1:num`; `s2:num`; `e':num`; `h:num`;
    `ab:num`; `e:num`; `f:num`; `g:num`] THEN
  ASM_REWRITE_TAC[];;

let EDWARDS448_CB_DBL_POINT_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[edwards448_cb_val]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC EDWARDS448_CB_DBL_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`x1:num`; `y1:num`; `z1:num`;
    `a:num`; `b:num`; `c:num`; `s:num`; `s2:num`; `g:num`; `h:num`;
    `e:num`; `c2:num`; `f:num`] THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The final conversions: the affine form of an extended point, and the      *)
(* field identity behind the u-coordinate (y / x)^2 = (Y / X)^2 of the x448  *)
(* function (whose use of RFCX448_BASE_EDWARDS448 is in its proof file).     *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_CB_INVMOD = prove
 (`!z. z < p_448
       ==> ring_inv (integer_mod_ring p_448) (&z) =
           &(if p_448 divides z then 0 else inverse_mod p_448 z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_INV_INTEGER_MOD_RING] THEN
  ASM_REWRITE_TAC[EDWARDS448_CB_P448_NZ; ARITH_RULE `1 < p ==> ~(p = 1)`] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 < p ==> ~(p = 1)`; EDWARDS448_CB_P448_NZ] THEN
  MP_TAC PRIME_P448 THEN DISCH_TAC THEN
  ASM_CASES_TAC `p_448 divides z` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~coprime(z,p_448)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[COPRIME_SYM; COPRIME_DIVPROD; DIVIDES_REFL; COPRIME_REFL;
                  PRIME_1; COPRIME_DIVISORS; DIVIDES_ANTISYM; PRIME_0];
    SUBGOAL_THEN `coprime(z,p_448)` (fun th -> REWRITE_TAC[th]) THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]]);;

let EDWARDS448_CB_AFFINE = prove
 (`!P X Y Z W.
     edwards448_exprojective P (X,Y,Z,W)
     ==> paired (modular_encode (448,p_448)) P =
         ((X * (if p_448 divides Z then 0 else inverse_mod p_448 Z)) MOD p_448,
          (Y * (if p_448 divides Z then 0 else inverse_mod p_448 Z)) MOD p_448)`,
  REWRITE_TAC[FORALL_PAIR_THM; edwards448_exprojective; exprojective] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `X:num`; `Y:num`; `Z:num`; `W:num`] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ; INT_OF_NUM_LT;
              INT_POS; EDWARDS448_CB_P448_NZ] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> is_eq(concl th) && is_var(rhs(concl th))))) THEN
  ASM_SIMP_TAC[ring_div; EDWARDS448_CB_INVMOD] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; paired; modular_encode] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM;
              MOD_MOD_REFL]);;

let EDWARDS448_CB_X448_FIELD = prove
 (`!(f:A ring) X Y Z.
     field f /\
     X IN ring_carrier f /\ Y IN ring_carrier f /\ Z IN ring_carrier f /\
     ~(Z = ring_0 f)
     ==> ring_div f (ring_pow f (ring_div f Y Z) 2)
                    (ring_pow f (ring_div f X Z) 2) =
         ring_pow f (ring_mul f Y (ring_inv f X)) 2`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `X:A = ring_0 f` THENL
   [ASM_SIMP_TAC[ring_div; RING_INV_0; RING_MUL_RZERO; RING_MUL_LZERO;
                 RING_POW_ZERO; RING_INV; RING_POW; RING_MUL; RING_0; ARITH_EQ] THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[RING_POW; RING_MUL; RING_INV];
    FIELD_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main code: the comb steps in terms of the scalar word 2^jj * u.       *)
(* The table entry selected from the scalar word W in round 14 is the comb   *)
(* value of W at position 14, which is that of u in round 14 - jj when       *)
(* W = 2^jj * u (EDWARDS448_CB_COMB_SHIFT).                                  *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_CB_FIRST_STEP_W = prove
 (`!u x y k.
     edwards448_niels
      (group_zpow edwards448_group F_448
        (edwards448_comb_comb (2 EXP 0 * u) 4 14)) (x,y,k)
     ==> edwards448_exprojective
          (group_zpow edwards448_group F_448 (edwards448_comb_acc u (14 - 0) 4))
          (x,y,1,(x * y) MOD p_448)`,
  REWRITE_TAC[EXP; MULT_CLAUSES; SUB_0; EDWARDS448_CB_FIRST_STEP]);;

let EDWARDS448_CB_ADD_STEP_W = prove
 (`!u jj m t1 t2 t3.
     jj <= 14 /\ m < 4 /\
     edwards448_exprojective
      (group_zpow edwards448_group F_448
        (edwards448_comb_acc u (14 - jj) (m + 1))) t1 /\
     edwards448_niels
      (group_zpow edwards448_group F_448
        (edwards448_comb_comb (2 EXP jj * u) m 14)) t2 /\
     (!P Q. P IN group_carrier edwards448_group /\
            Q IN group_carrier edwards448_group /\
            edwards448_exprojective P t1 /\ edwards448_niels Q t2
            ==> edwards448_exprojective (group_mul edwards448_group P Q) t3)
     ==> edwards448_exprojective
          (group_zpow edwards448_group F_448 (edwards448_comb_acc u (14 - jj) m))
          t3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `14 - jj`] EDWARDS448_CB_COMB_SHIFT) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `14 - (14 - jj) = jj` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC EDWARDS448_CB_ADD_STEP THEN
  EXISTS_TAC `t1:num#num#num#num` THEN EXISTS_TAC `t2:num#num#num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `edwards448_comb_comb (2 EXP jj * u) m 14 =
    edwards448_comb_comb u m (14 - jj)`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let EDWARDS448_CB_ADD_TOP_W = prove
 (`!u j t1 t2 t3.
     j < 14 /\
     edwards448_exprojective
      (group_mul edwards448_group
        (group_zpow edwards448_group F_448 (edwards448_comb_acc u (14 - j) 0))
        (group_zpow edwards448_group F_448 (edwards448_comb_acc u (14 - j) 0)))
      t1 /\
     edwards448_niels
      (group_zpow edwards448_group F_448
        (edwards448_comb_comb (2 EXP (j + 1) * u) 4 14)) t2 /\
     (!P Q. P IN group_carrier edwards448_group /\
            Q IN group_carrier edwards448_group /\
            edwards448_exprojective P t1 /\ edwards448_niels Q t2
            ==> edwards448_exprojective (group_mul edwards448_group P Q) t3)
     ==> edwards448_exprojective
          (group_zpow edwards448_group F_448
            (edwards448_comb_acc u (14 - (j + 1)) 4)) t3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `4`; `14 - (j + 1)`] EDWARDS448_CB_COMB_SHIFT) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `14 - (14 - (j + 1)) = j + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `14 - j = (14 - (j + 1)) + 1` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EDWARDS448_CB_ADD_TOP THEN
  EXISTS_TAC `t1:num#num#num#num` THEN EXISTS_TAC `t2:num#num#num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `edwards448_comb_comb (2 EXP (j + 1) * u) 4 14 =
    edwards448_comb_comb u 4 (14 - (j + 1))`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let EDWARDS448_CB_DOUBLE_STEP_W = prove
 (`!a X Y Z W t3.
     edwards448_exprojective (group_zpow edwards448_group F_448 a) (X,Y,Z,W) /\
     (!P. P IN group_carrier edwards448_group /\
          edwards448_projective P (X,Y,Z)
          ==> edwards448_exprojective (group_mul edwards448_group P P) t3)
     ==> edwards448_exprojective
          (group_mul edwards448_group (group_zpow edwards448_group F_448 a)
                                      (group_zpow edwards448_group F_448 a))
          t3`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[EDWARDS448_CB_ZPOW_IN] THEN
  MATCH_MP_TAC EDWARDS448_CB_EXPROJECTIVE_PROJECTIVE THEN
  EXISTS_TAC `W:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The scalar preparation: u = (k + c0 + e * n_448) / 2 from the 8-word sum. *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_CB_SHIFT1 = prove
 (`!s0 s1 s2 s3 s4 s5 s6 s7:int64.
     bignum_of_wordlist
      [word_subword (word_join s1 s0:int128) (1,64);
       word_subword (word_join s2 s1:int128) (1,64);
       word_subword (word_join s3 s2:int128) (1,64);
       word_subword (word_join s4 s3:int128) (1,64);
       word_subword (word_join s5 s4:int128) (1,64);
       word_subword (word_join s6 s5:int128) (1,64);
       word_subword (word_join s7 s6:int128) (1,64);
       word_ushr s7 1] =
     bignum_of_wordlist [s0; s1; s2; s3; s4; s5; s6; s7] DIV 2`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `val(s0:int64) MOD 2` THEN
  REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST);;

(* The digit of block m: r8 and r9 become word(idx + 1) and the negation     *)
(* flag for the scalar word W = 2^jj * u, digitized as h_k.                  *)

let EDWARDS448_CB_DIGIT_FIX_TAC digits m wt =
  let th = INST (map (fun k -> mk_var("h_"^string_of_int k,`:int64`),
                               mk_var("h"^string_of_int k,`:int64`)) (0--8))
                (el m digits) in
  MP_TAC(SPEC wt th) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th]) THEN
                       RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 th]));;

let EDWARDS448_CB_VAL_WORD_COND = prove
 (`!b. val(word(if b then 1 else 0):int64) = if b then 1 else 0`,
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[VAL_WORD_0; VAL_WORD_1]);;

let EDWARDS448_CB_VAL_WORD_IDX = prove
 (`!u m i. val(word(edwards448_comb_idx u m i + 1):int64) =
           edwards448_comb_idx u m i + 1 /\
           0 < edwards448_comb_idx u m i + 1 /\
           edwards448_comb_idx u m i + 1 <= 32`,
  REPEAT GEN_TAC THEN
  ASSUME_TAC(SPECL [`u:num`; `m:num`; `i:num`] EDWARDS448_COMB_IDX_BOUND) THEN
  REPEAT CONJ_TAC THENL [ALL_TAC; ARITH_TAC; ASM_ARITH_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* The bounds 0 < val bf /\ val bf <= 32 needed by the routine calls.       *)

let EDWARDS448_CB_IDX_BOUND_TAC wt m =
  let th = SPECL [wt; mk_small_numeral m; `14`] EDWARDS448_CB_VAL_WORD_IDX in
  let th1,th23 = CONJ_PAIR th in
  let th2,th3 = CONJ_PAIR th23 in
  ASSUME_TAC(CONV_RULE(RAND_CONV(REWR_CONV(SYM th1))) th2) THEN
  ASSUME_TAC(CONV_RULE(LAND_CONV(REWR_CONV(SYM th1))) th3);;

(* ------------------------------------------------------------------------- *)
(* The correctness proof of the main code, for a value of type               *)
(* edwards448_cb_config: the trimmed main code (|- !pc tables. tmc pc tables *)
(* = ...) and its EXEC; the routines blob (|- mc = ...) at offset roff of    *)
(* the trimmed code with the theorems of its three routines; the offsets in  *)
(* the trimmed code of the local mul, sqr and inv copies with their code and *)
(* sharpened subroutine theorems; the bytes-loaded and table lemmas; whether *)
(* this is the x448 function and the final conversion lemma (affine form, or *)
(* the u-coordinate); the frame base fb (the main code runs with RSP         *)
(* = stackpointer + fb, the routines use the fb bytes below); the code       *)
(* offsets: the end of the scalar preparation and its number of steps, the   *)
(* returns in round 14 (first selection, product, second selection, three   *)
(* additions, the scalar shift, the last addition), the loop head, the       *)
(* returns in the loop body (doubling, four additions, the shift, the last   *)
(* addition), the loop branch and the end; the digit code of block 1         *)
(* (offset, length, instructions).                                           *)
(* ------------------------------------------------------------------------- *)

type edwards448_cb_config =
  {ed_tmc : thm;
   ed_exec : thm * thm option array;
   ed_routines : thm;
   ed_roff : int;
   ed_dbl : thm;
   ed_madd : thm;
   ed_sel : thm;
   ed_mul : int * thm * thm;
   ed_sqr : int * thm * thm;
   ed_inv : int * thm * thm;
   ed_bytes_loaded : thm;
   ed_table : thm;
   ed_x448 : bool;
   ed_final : thm;
   ed_fb : int;
   ed_lea : int * int;
   ed_r14 : int list;
   ed_loop : int;
   ed_body : int list;
   ed_back : int;
   ed_end : int;
   ed_digit : int * int * int};;

(* The sharpened subroutine theorems of the local copies of the field        *)
(* operations (they leave the vector registers alone).                       *)

let EDWARDS448_CB_SHARPEN (tmc,noibtth,coreth,regs,stk) =
  X86_SIMD_SHARPEN_RULE noibtth (X86_PROMOTE_RETURN_STACK_TAC tmc coreth regs stk);;

(* Frame terms: fb + k instantiated. *)

let edwards448_cb_frame fb =
  let rec inst tm =
    match tm with
      Comb(Comb(Const("+",_),Var("fb",_)),k) ->
        mk_small_numeral(fb + dest_small_numeral k)
    | Var("fb",_) -> mk_small_numeral fb
    | Comb(s,t) -> mk_comb(inst s,inst t)
    | Abs(v,b) -> mk_abs(v,inst b)
    | _ -> tm in
  inst;;

let edwards448_cb_mk_tuple l = end_itlist (curry mk_pair) l;;

let edwards448_cb_rd fb k =
  subst [mk_small_numeral (fb + k),`k:num`]
   `read (memory :> bytes(word_add stackpointer (word k),8 * 7)) s`;;

let edwards448_cb_acc_rd fb =
  edwards448_cb_mk_tuple (map (edwards448_cb_rd fb) [0;56;112;168]);;

let edwards448_cb_tab_rd fb =
  edwards448_cb_mk_tuple (map (edwards448_cb_rd fb) [224;280;336]);;

let edwards448_cb_scalar_rd fb =
  subst [mk_small_numeral (fb + 392),`k:num`]
   `read (memory :> bytes(word_add stackpointer (word k),8 * 9)) s`;;

let edwards448_cb_table_num cfg = rand(lhand(concl cfg.ed_table));;

let edwards448_cb_common cfg =
  edwards448_cb_frame cfg.ed_fb (subst [edwards448_cb_table_num cfg,`t:num`]
 `read (memory :> bytes(word tables,26880)) s = t /\
  read RSP s = word_add stackpointer (word fb) /\
  read R12 s = word tables /\
  read (memory :> bytes64 (word_add stackpointer (word(fb + 464)))) s = res`);;

let edwards448_cb_scalar cfg jj =
  mk_eq(edwards448_cb_scalar_rd cfg.ed_fb,
        mk_binop `( * ):num->num->num` (mk_binop `EXP` `2` jj) `u:num`);;

let edwards448_cb_rep cfg a =
  list_mk_comb(`edwards448_exprojective`,
   [a; edwards448_cb_acc_rd cfg.ed_fb]);;

let edwards448_cb_zpow a = mk_comb(`group_zpow edwards448_group F_448`,a);;

let edwards448_cb_accv jj m =
  list_mk_comb(`edwards448_comb_acc`,
   [`u:num`; mk_binop `(-):num->num->num` `14` jj; mk_small_numeral m]);;

let edwards448_cb_tabrep cfg jj m =
  list_mk_comb(`edwards448_niels`,
   [edwards448_cb_zpow (list_mk_comb(`edwards448_comb_comb`,
      [mk_binop `( * ):num->num->num` (mk_binop `EXP` `2` jj) `u:num`;
       mk_small_numeral m; `14`]));
    edwards448_cb_tab_rd cfg.ed_fb]);;

(* The states: the common part, the counter in the loop, the scalar word     *)
(* 2^jj * u, the accumulator (a point) and the selected entry (if any).      *)

let edwards448_cb_mid cfg loop jj acc tab =
  mk_abs(`s:x86state`,
    list_mk_conj(conjuncts(edwards448_cb_common cfg) @
                 (if loop then [`read R13 s = word(14 - j)`] else []) @
                 [edwards448_cb_scalar cfg jj; edwards448_cb_rep cfg acc] @
                 (match tab with
                    Some(jt,m) -> [edwards448_cb_tabrep cfg jt m]
                  | None -> [])));;

(* The loop invariant at the loop head and at the branch of iteration j,     *)
(* which does round 14 - (j + 1).                                            *)

let edwards448_cb_main_pq cfg =
  list_mk_abs([`j:num`; `s:x86state`],
   mk_conj(list_mk_conj(conjuncts(edwards448_cb_common cfg) @
                        [`read R13 s = word(14 - j)`;
                         edwards448_cb_scalar cfg `j + 1`;
                         edwards448_cb_rep cfg
                          (edwards448_cb_zpow (edwards448_cb_accv `j:num` 0));
                         edwards448_cb_tabrep cfg `j + 1` 4]),
           `read ZF s <=> j = 14`));;

(* ------------------------------------------------------------------------- *)
(* The context: the configuration with what the driver derives from it once *)
(* (the digit theorems, the selection theorem and the call tactics).         *)
(* ------------------------------------------------------------------------- *)

type edwards448_cb_context =
  {ed_cfg : edwards448_cb_config;
   ed_digits : thm list;
   ed_winsel : thm;
   ed_dblcall : int -> tactic;
   ed_maddcall : int -> tactic;
   ed_selcall : int -> tactic;
   ed_mulcall : int -> tactic;
   ed_sqrcall : int -> tactic;
   ed_invcall : int -> tactic};;

let edwards448_cb_call_tacs cfg =
  let tmc' = SPECL [`pc:num`; `tables:num`] cfg.ed_tmc
  and execth = cfg.ed_exec and mc = cfg.ed_routines in
  let pcr = mk_binop `(+):num->num->num` `pc:num`
                     (mk_small_numeral cfg.ed_roff) in
  let rsim th args = X86_SUBROUTINE_SIM_TAC (tmc',execth,cfg.ed_roff,mc,th)
                       (args @ [pcr; `read RSP s`;
                                `read (memory :> bytes64(read RSP s)) s`]) in
  let rd k = subst [mk_small_numeral k,`k:num`]
   `read(memory :> bytes(word_add (read RSP s) (word k),8 * 7)) s` in
  let lsim (off,tmc,th) args =
    X86_SUBROUTINE_SIM_TAC (tmc',execth,off,tmc,th)
     (args @ [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
              `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]) in
  rsim cfg.ed_dbl (map rd [8;64;120]),
  rsim cfg.ed_madd
   (map rd [8;64;120;176;232;288;344] @
    [`read RCX s`; `read(memory :> bytes(read RCX s,5376)) s`;
     `read R8 s`; `read R9 s`]),
  rsim cfg.ed_sel
   [`read RDX s`; `read RCX s`; `read(memory :> bytes(read RCX s,5376)) s`;
    `read R8 s`; `read R9 s`],
  lsim cfg.ed_mul
   [`read RDI s`; `read RSI s`; `read RDX s`;
    `read(memory :> bytes(read RSI s,8 * 7)) s`;
    `read(memory :> bytes(read RDX s,8 * 7)) s`],
  lsim cfg.ed_sqr
   [`read RDI s`; `read RSI s`; `read(memory :> bytes(read RSI s,8 * 7)) s`],
  lsim cfg.ed_inv
   [`read RDI s`; `read RSI s`; `read(memory :> bytes(read RSI s,8 * 7)) s`];;

(* The window of block m in memory, as a closed term. *)

let edwards448_cb_window_th t m =
  GEN `s:x86state`
   (REWRITE_RULE[WORD_ADD_0]
     (CONV_RULE NUM_REDUCE_CONV
       (SPECL [`s:x86state`; `word tables:int64`; t; mk_small_numeral m]
              EDWARDS448_CB_WIN_READ)));;

let EDWARDS448_CB_ABBREV_READS_TAC sv l =
  MAP_EVERY (fun (v,a) ->
    ABBREV_TAC(mk_eq(mk_var(v,`:num`),
      subst [mk_small_numeral a,`a:num`; sv,`s:x86state`]
       `read (memory :> bytes(word_add stackpointer (word a),8 * 7)) s`))) l;;

let edwards448_cb_acc_names fb p =
  map (fun (v,k) -> v^p,fb + k) ["x",0; "y",56; "z",112; "w",168];;

let edwards448_cb_tab_names fb p =
  map (fun (v,k) -> v^p,fb + k) ["x",224; "y",280; "k",336];;

(* The selected entry is the niels form of the comb value of block m of the  *)
(* scalar word W, from the routine's implication (whose consequent is an    *)
(* equation of the reads of the destination).                               *)

let EDWARDS448_CB_SEL_REP_TAC ctx wt m sv tv =
  let mt = mk_small_numeral m in
  let valth = CONJUNCT1(SPECL [wt; mt; `14`] EDWARDS448_CB_VAL_WORD_IDX) in
  let gl = subst [wt,`W:num`; mt,`m:num`; tv,`tv:num#num#num`]
   `edwards448_niels
     (group_zpow edwards448_group F_448 (edwards448_comb_comb W m 14)) tv` in
  SUBGOAL_THEN gl ASSUME_TAC THENL
   [MP_TAC(SPECL [wt; mt; `14`] EDWARDS448_COMB_IDX_BOUND) THEN DISCH_TAC THEN
    REWRITE_TAC[SPECL [wt; mt; `14`] EDWARDS448_COMB_COMB_ENTRY] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && free_in `edwards448_cb_selok` (concl th))) THEN
    REWRITE_TAC[valth; EDWARDS448_CB_VAL_WORD_COND] THEN
    MP_TAC(SPECL [sv; `word tables:int64`; mt;
                  list_mk_comb(`edwards448_comb_idx`,[wt; mt; `14`]);
                  list_mk_comb(`edwards448_comb_neg`,[wt; mt; `14`])]
            ctx.ed_winsel) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun okth -> DISCH_THEN(MP_TAC o C MP okth))
                               ASSUME_TAC) THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let EDWARDS448_CB_FINISH_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The segments of the comb.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The digit code before a routine call: digitize the scalar word, step k   *)
(* instructions, then fix the digit of block m and the routine's bounds.     *)

let EDWARDS448_CB_DIGIT_STEPS_TAC ctx jj m k =
  let cfg = ctx.ed_cfg in
  let wt = mk_binop `( * ):num->num->num` (mk_binop `EXP` `2` jj) `u:num` in
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (edwards448_cb_scalar_rd cfg.ed_fb)) THEN
  X86_STEPS_TAC cfg.ed_exec (1--k) THEN
  EDWARDS448_CB_DIGIT_FIX_TAC ctx.ed_digits m wt THEN
  EDWARDS448_CB_IDX_BOUND_TAC wt m;;

(* The first selection: the entry of block 4 in round 14 into the            *)
(* accumulator (x, y, k).                                                    *)

let edwards448_cb_sel1_state cfg =
  let fb = cfg.ed_fb in
  mk_abs(`s:x86state`,
    list_mk_conj(conjuncts(edwards448_cb_common cfg) @
                 [edwards448_cb_scalar cfg `0`;
                  list_mk_comb(`edwards448_niels`,
                   [`group_zpow edwards448_group F_448
                      (edwards448_comb_comb (2 EXP 0 * u) 4 14)`;
                    edwards448_cb_mk_tuple (map (edwards448_cb_rd fb) [0;56;112])])]));;

let EDWARDS448_CB_SEL1_TAC ctx =
  let cfg = ctx.ed_cfg in
  let fb = cfg.ed_fb in
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_DIGIT_STEPS_TAC ctx `0` 4 43 THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (edwards448_cb_window_th (edwards448_cb_table_num cfg) 4)) THEN
  ctx.ed_selcall 44 THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s44:x86state` ["xu",fb; "yu",fb + 56;
                                                 "ku",fb + 112] THEN
  EDWARDS448_CB_SEL_REP_TAC ctx `2 EXP 0 * u` 4 `s44:x86state`
   `(xu,yu,ku):num#num#num` THEN
  EDWARDS448_CB_FINISH_TAC;;

(* The product: z = 1 and w = x * y make the accumulator the extended form   *)
(* of the first entry.                                                       *)

let EDWARDS448_CB_TMUL_TAC ctx =
  let cfg = ctx.ed_cfg in
  let fb = cfg.ed_fb in
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s0:x86state`
   ["xa",fb; "ya",fb + 56; "ka",fb + 112] THEN
  X86_STEPS_TAC cfg.ed_exec (1--12) THEN
  ctx.ed_mulcall 13 THEN
  SUBGOAL_THEN
   (subst [mk_small_numeral(fb + 112),`k:num`]
     `read (memory :> bytes(word_add stackpointer (word k),8 * 7)) s13 = 1`)
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP EDWARDS448_CB_FIRST_STEP_W o check (fun th ->
    can (term_match [] `edwards448_niels P (x,y,k)`) (concl th))) THEN
  DISCH_TAC THEN
  EDWARDS448_CB_FINISH_TAC;;

(* The second selection: the entry of block 3 in round 14. *)

let EDWARDS448_CB_SEL2_TAC ctx =
  let cfg = ctx.ed_cfg in
  let fb = cfg.ed_fb in
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s0:x86state` (edwards448_cb_acc_names fb "a") THEN
  EDWARDS448_CB_DIGIT_STEPS_TAC ctx `0` 3 43 THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (edwards448_cb_window_th (edwards448_cb_table_num cfg) 3)) THEN
  ctx.ed_selcall 44 THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s44:x86state` (edwards448_cb_tab_names fb "u") THEN
  EDWARDS448_CB_SEL_REP_TAC ctx `2 EXP 0 * u` 3 `s44:x86state`
   `(xu,yu,ku):num#num#num` THEN
  EDWARDS448_CB_FINISH_TAC;;

(* A mixed addition of the entry of block madd (in the entry slot, selected  *)
(* from the scalar word 2^jt * u), selecting block msel from 2^jj * u; the   *)
(* accumulator goes from acc0 to acc1 (the lemma instance addth proves it).  *)

let EDWARDS448_CB_MADD_TAC ctx jj msel addth =
  let cfg = ctx.ed_cfg in
  let fb = cfg.ed_fb in
  let wt = mk_binop `( * ):num->num->num` (mk_binop `EXP` `2` jj) `u:num` in
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s0:x86state`
   (edwards448_cb_acc_names fb "a" @ edwards448_cb_tab_names fb "t") THEN
  EDWARDS448_CB_DIGIT_STEPS_TAC ctx jj msel 42 THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (edwards448_cb_window_th (edwards448_cb_table_num cfg) msel)) THEN
  ctx.ed_maddcall 43 THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s43:x86state`
   (edwards448_cb_acc_names fb "b" @ edwards448_cb_tab_names fb "u") THEN
  EDWARDS448_CB_SEL_REP_TAC ctx wt msel `s43:x86state`
   `(xu,yu,ku):num#num#num` THEN
  MP_TAC addth THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC));
    DISCH_TAC] THEN
  EDWARDS448_CB_FINISH_TAC;;

(* The doubling. *)

let EDWARDS448_CB_DBL_TAC ctx =
  let cfg = ctx.ed_cfg in
  let fb = cfg.ed_fb in
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s0:x86state`
   (edwards448_cb_acc_names fb "a" @ edwards448_cb_tab_names fb "t") THEN
  X86_STEPS_TAC cfg.ed_exec (1--1) THEN
  ctx.ed_dblcall 2 THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s2:x86state` (edwards448_cb_acc_names fb "b") THEN
  SUBGOAL_THEN
   `edwards448_exprojective
     (group_mul edwards448_group
       (group_zpow edwards448_group F_448 (edwards448_comb_acc u (14 - j) 0))
       (group_zpow edwards448_group F_448 (edwards448_comb_acc u (14 - j) 0)))
     (xb,yb,zb,wb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EDWARDS448_CB_DOUBLE_STEP_W THEN
    MAP_EVERY EXISTS_TAC [`xa:num`; `ya:num`; `za:num`; `wa:num`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EDWARDS448_CB_FINISH_TAC;;

(* Accumulating steps that never accumulate the registers excl (the stack  *)
(* pointer is a sum word_add stackpointer (word fb) the accumulation would  *)
(* otherwise take for a result).                                            *)

let EDWARDS448_CB_ACCSTEPS_TAC execth excl anums snums =
  MAP_EVERY (fun n ->
    let s = "s"^string_of_int n in
    X86_SINGLE_STEP_TAC execth s THEN
    (if mem n anums then TRY(ACCUMULATEX_ARITH_TAC excl s THEN CLARIFY_TAC)
     else ALL_TAC)) snums;;

(* The doubling of the scalar word (24 steps, the add/adc at 2, 5, ..., 23); *)
(* the top word (at 456) stays zero.                                         *)

let EDWARDS448_CB_SHIFT_BOUND = prove
 (`!j u. j <= 15 /\ u < 2 EXP 450
         ==> 2 EXP j * u < 2 EXP 511 /\ 2 * (2 EXP j * u) < 2 EXP 512`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP j * u < 2 EXP 511` ASSUME_TAC THENL
   [TRANS_TAC LET_TRANS `2 EXP 15 * u` THEN CONJ_TAC THENL
     [REWRITE_TAC[LE_MULT_RCANCEL; LE_EXP] THEN ASM_ARITH_TAC;
      UNDISCH_TAC `u < 2 EXP 450` THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC];
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `2 EXP j * u < 2 EXP 511` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]);;

let EDWARDS448_CB_WL9_0 = prove
 (`!a0 a1 a2 a3 a4 a5 a6 a7:int64.
     bignum_of_wordlist [a0; a1; a2; a3; a4; a5; a6; a7; word 0] =
     bignum_of_wordlist [a0; a1; a2; a3; a4; a5; a6; a7]`,
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0; MULT_CLAUSES; ADD_CLAUSES]);;

let EDWARDS448_CB_TOP_ZERO = prove
 (`!h0 h1 h2 h3 h4 h5 h6 h7 h8:int64 x.
     bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8] = x /\
     x < 2 EXP 512
     ==> h8 = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[APPEND]
   (ISPECL [`[h0; h1; h2; h3; h4; h5; h6; h7]:int64 list`; `[h8]:int64 list`]
     BIGNUM_OF_WORDLIST_APPEND)] THEN
  REWRITE_TAC[LENGTH; bignum_of_wordlist; GSYM VAL_EQ_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let EDWARDS448_CB_SHIFT_MATH_TAC jj =
  let wt = mk_binop `( * ):num->num->num` (mk_binop `EXP` `2` jj) `u:num` in
  let hs = map (fun k -> mk_var("h_"^string_of_int k,`:int64`)) (0--8) in
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC wt (SPECL hs EDWARDS448_CB_TOP_ZERO)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [jj; `u:num`] EDWARDS448_CB_SHIFT_BOUND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    DISCH_THEN SUBST_ALL_TAC] THEN
  REWRITE_TAC[EDWARDS448_CB_WL9_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EDWARDS448_CB_WL9_0]) THEN
  SUBGOAL_THEN
   (mk_eq(mk_binop `( * ):num->num->num`
            (mk_binop `EXP` `2` (mk_binop `(+):num->num->num` jj `1`)) `u:num`,
          `2 * bignum_of_wordlist [h_0; h_1; h_2; h_3; h_4; h_5; h_6; h_7]`))
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXP_ADD; EXP_1] THEN CONV_TAC NUM_RING; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`512`; `&0:real`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_POS];
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
    MP_TAC(ISPEC `[sum_s2; sum_s5; sum_s8; sum_s11; sum_s14; sum_s17;
                   sum_s20; sum_s23]:int64 list`
      BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[REAL_POS];
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [jj; `u:num`] EDWARDS448_CB_SHIFT_BOUND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; SIMP_TAC[]];
    REAL_INTEGER_TAC;
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];;

let EDWARDS448_CB_SHIFT_TAC ctx jj =
  let cfg = ctx.ed_cfg in
  let fb = cfg.ed_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (edwards448_cb_scalar_rd fb)) THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s0:x86state`
   (edwards448_cb_acc_names fb "a" @ edwards448_cb_tab_names fb "t") THEN
  EDWARDS448_CB_ACCSTEPS_TAC cfg.ed_exec [`RSP`; `R12`; `R13`]
   [2;5;8;11;14;17;20;23] (1--24) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EDWARDS448_CB_SHIFT_MATH_TAC jj;;

(* The counter at the end of a loop iteration, and its zero flag. *)

let EDWARDS448_CB_SUBIT_TAC ctx =
  let cfg = ctx.ed_cfg in
  let fb = cfg.ed_fb in
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s0:x86state`
   (edwards448_cb_acc_names fb "a" @ edwards448_cb_tab_names fb "t") THEN
  X86_STEPS_TAC cfg.ed_exec (1--1) THEN
  SUBGOAL_THEN `word_sub (word (14 - j)) (word 1):int64 = word (14 - (j + 1))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[ARITH_RULE `14 - (j + 1) = (14 - j) - 1`] THEN
    MATCH_MP_TAC WORD_SUB2 THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `14 - (j + 1) < 2 EXP 64` (fun th -> SIMP_TAC[MOD_LT; th]) THENL
   [CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ASM_ARITH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The scalar preparation: the scalar k (clamped first for x448), then       *)
(* u = (k + c0 + e * n_448) / 2 where e = (k + c0) MOD 2, into the scalar    *)
(* word, and the table pointer.                                              *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_CB_CLAMP_ARITH = prove
 (`!q0 r0 r q6 r6.
     r0 < 4 /\ r < 2 EXP 320 /\ r6 < 2 EXP 63 /\ q0 * 4 + r0 < 2 EXP 64
     ==> ((q0 * 4 + r0) + 2 EXP 64 * r + 2 EXP 384 * (q6 * 2 EXP 63 + r6))
         MOD 2 EXP 447 =
         (q0 * 4 + r0) + 2 EXP 64 * r + 2 EXP 384 * r6 /\
         ((q0 * 4 + r0) + 2 EXP 64 * r + 2 EXP 384 * (q6 * 2 EXP 63 + r6))
         MOD 4 = r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC MOD_UNIQ THENL
   [EXISTS_TAC `q6:num`;
    EXISTS_TAC `q0 + 2 EXP 62 * r + 2 EXP 382 * (q6 * 2 EXP 63 + r6)`] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let EDWARDS448_CB_CLAMP = prove
 (`!k0 k1 k2 k3 k4 k5 k6:int64.
     bignum_of_wordlist
      [word_and k0 (word 18446744073709551612); k1; k2; k3; k4; k5;
       word_or k6 (word 9223372036854775808)] =
     2 EXP 447 +
     (bignum_of_wordlist [k0; k1; k2; k3; k4; k5; k6] MOD 2 EXP 447 -
      bignum_of_wordlist [k0; k1; k2; k3; k4; k5; k6] MOD 4)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `val(word_and k0 (word 18446744073709551612):int64) =
    val k0 - val k0 MOD 4 /\
    val(word_or k6 (word 9223372036854775808):int64) =
    2 EXP 63 + val k6 MOD 2 EXP 63`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `word_and k0 (word 18446744073709551612):int64 =
        word_sub k0 (word_and k0 (word(2 EXP 2 - 1)))`
      SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
      REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_AND_MASK_WORD] THEN
      REWRITE_TAC[ARITH_RULE `2 EXP 2 = 4`] THEN
      SIMP_TAC[MOD_LE];
      SUBGOAL_THEN
       `word_or k6 (word 9223372036854775808):int64 =
        word_add (word_and k6 (word(2 EXP 63 - 1))) (word(2 EXP 63))`
      SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
      REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_AND_MASK_WORD; VAL_WORD;
                  DIMINDEX_64] THEN
      MP_TAC(SPECL [`val(k6:int64)`; `2 EXP 63`] MOD_LT_EQ) THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MOD_LT; ARITH_RULE
       `x < 9223372036854775808
        ==> x + 9223372036854775808 < 18446744073709551616`] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REWRITE_RULE[APPEND; LENGTH]
   (ISPECL [`[k0; k1; k2; k3; k4; k5]:int64 list`; `[k6]:int64 list`]
     BIGNUM_OF_WORDLIST_APPEND)] THEN
  REWRITE_TAC[REWRITE_RULE[APPEND; LENGTH]
   (ISPECL [`[word_and k0 (word 18446744073709551612); k1; k2; k3; k4; k5]
             :int64 list`;
            `[word_or k6 (word 9223372036854775808)]:int64 list`]
     BIGNUM_OF_WORDLIST_APPEND)] THEN
  ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
  REWRITE_TAC[CONJUNCT1 bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `[k1; k2; k3; k4; k5]:int64 list`
    BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SPEC_TAC(`bignum_of_wordlist [k1; k2; k3; k4; k5]`,`r:num`) THEN
  MP_TAC(ISPEC `k0:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `k6:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  SPEC_TAC(`val(k0:int64)`,`v0:num`) THEN
  SPEC_TAC(`val(k6:int64)`,`v6:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `v0:num` (MATCH_MP DIVISION (ARITH_RULE `~(4 = 0)`))) THEN
  MP_TAC(SPEC `v6:num` (MATCH_MP DIVISION (ARITH_RULE `~(2 EXP 63 = 0)`))) THEN
  SPEC_TAC(`v0 MOD 4`,`r0:num`) THEN SPEC_TAC(`v0 DIV 4`,`q0:num`) THEN
  SPEC_TAC(`v6 MOD 2 EXP 63`,`r6:num`) THEN
  SPEC_TAC(`v6 DIV 2 EXP 63`,`q6:num`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`q0:num`; `r0:num`; `r:num`; `q6:num`; `r6:num`]
    EDWARDS448_CB_CLAMP_ARITH) THEN
  ANTS_TAC THENL
   [POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM ADD_ASSOC; MOD_MULT_ADD] THEN
  SUBGOAL_THEN `r6 MOD 9223372036854775808 = r6` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* The recoding arithmetic: with the 8-word sum s of k + c0 and the second  *)
(* sum t of s + e * n_448 (e the low bit of s), u = t DIV 2.                 *)

let EDWARDS448_CB_MASK_BIT = prove
 (`!x:int64. word_neg(word_zx(word_and (word_zx x:int32) (word 1)):int64) =
             if bit 0 x then word 18446744073709551615 else word 0`,
  GEN_TAC THEN REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; DIMINDEX_32; ARITH] THEN
  BOOL_CASES_TAC `bit 0 (x:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let EDWARDS448_CB_E_BIT = prove
 (`!k s0 s1 s2 s3 s4 s5 s6 s7:int64.
     bignum_of_wordlist [s0; s1; s2; s3; s4; s5; s6; s7] =
     k + edwards448_comb_c0
     ==> edwards448_comb_e k = bitval(bit 0 s0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards448_comb_e] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bignum_of_wordlist; BIT_LSB; BITVAL_ODD] THEN
  ONCE_REWRITE_TAC[prove
   (`!a b. a + 2 EXP 64 * b = (2 EXP 63 * b) * 2 + a`,
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC)] THEN
  REWRITE_TAC[MOD_MULT_ADD]);;

let EDWARDS448_CB_VAL_NOT_GE = prove
 (`!x:int64. (2 EXP 64 <= val x) <=> F`,
  REWRITE_TAC[NOT_LE; VAL_BOUND_64]);;

(* The equality of an 8-word accumulated sum with a number below 2^512.     *)

let EDWARDS448_CB_SUM_EQ_TAC =
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`512`; `&0:real`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_POS];
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
    W(fun (asl,w) ->
      MP_TAC(ISPEC (rand(lhand w)) BIGNUM_OF_WORDLIST_BOUND_LENGTH)) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[REAL_POS];
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
    W(fun (asl,w) ->
      let l = find_term (fun t -> is_comb t &&
                rator t = `bignum_of_wordlist` && is_list(rand t)) (lhand w) in
      MP_TAC(ISPEC (rand l) BIGNUM_OF_WORDLIST_BOUND_LENGTH)) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REAL_INTEGER_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; EDWARDS448_CB_VAL_NOT_GE;
                                BITVAL_CLAUSES; VAL_WORD_BITVAL]) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL; VAL_WORD_0] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; VAL_WORD_BITVAL]) THEN
    REAL_INTEGER_TAC];;

let EDWARDS448_CB_INIT_TAC ctx =
  let cfg = ctx.ed_cfg in
  let execth = cfg.ed_exec and c = if cfg.ed_x448 then 2 else 0 in
  let ninit = snd cfg.ed_lea in
  let sv n = mk_var("s"^string_of_int n,`:x86state`) in
  let kws = if cfg.ed_x448 then
    `[word_and k_0 (word 18446744073709551612); k_1; k_2; k_3; k_4; k_5;
      word_or k_6 (word 9223372036854775808)]:int64 list`
    else `[k_0; k_1; k_2; k_3; k_4; k_5; k_6]:int64 list` in
  let kt = mk_comb(`bignum_of_wordlist`,kws) in
  let regs = [`R8`; `R9`; `R10`; `R11`; `RBX`; `RBP`; `R13`; `R14`] in
  let regval s r (asl,w) =
    let lt = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                          [r; s]) in
    rhs(find (fun t -> is_eq t && lhs t = lt) (map (concl o snd) asl)) in
  let rcx = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                         [`RCX`; sv(24 + c)]) in
  let r12 = mk_comb(`read R12`,sv ninit) in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "k_" `read (memory :> bytes(scalar,8 * 7)) s0` THEN
  EDWARDS448_CB_ACCSTEPS_TAC execth [`RSP`]
   (map (fun n -> n + c) [11;13;15;17;18;19;20;21]) (1--(24 + c)) THEN
  W(fun (asl,w) ->
    let ys = map (fun r -> regval (sv(24 + c)) r (asl,w)) regs in
    let l1 = mk_comb(`bignum_of_wordlist`,mk_list(ys,`:int64`)) in
    let bt = mk_comb(`bit 0:int64->bool`,hd ys) in
    SUBGOAL_THEN (mk_eq(l1,mk_binop `(+):num->num->num` kt
                                     `edwards448_comb_c0`))
    ASSUME_TAC THENL
     [REWRITE_TAC[CONJUNCT1 EDWARDS448_COMB_C0] THEN EDWARDS448_CB_SUM_EQ_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP EDWARDS448_CB_E_BIT) THEN
    ASM_CASES_TAC bt THEN
    POP_ASSUM(fun bth ->
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhs(concl th) = rcx then
          ASSUME_TAC(CONV_RULE(RAND_CONV
           (REWRITE_CONV[WORD_AND_1_BITVAL; BIT_WORD_ZX; DIMINDEX_8;
                         DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH] THENC
            REWRITE_CONV[bth; BITVAL_CLAUSES] THENC WORD_REDUCE_CONV)) th)
        else failwith "") THEN
      RULE_ASSUM_TAC(REWRITE_RULE[bth]) THEN ASSUME_TAC bth)) THEN
  EDWARDS448_CB_ACCSTEPS_TAC execth [`RSP`]
   (map (fun n -> n + c) [36;37;38;39;40;41;42;43]) ((25 + c)--ninit) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     lhand(concl th) = r12)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EDWARDS448_CB_WL9_0; EDWARDS448_CB_SHIFT1] THEN
  EXPAND_TAC "u" THEN REWRITE_TAC[EXP; MULT_CLAUSES; edwards448_comb_u] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `n:num`)) THEN
  (if cfg.ed_x448 then REWRITE_TAC[GSYM EDWARDS448_CB_CLAMP] else ALL_TAC) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  REWRITE_TAC[CONJUNCT1 EDWARDS448_COMB_C0; n_448; MULT_CLAUSES; ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  EDWARDS448_CB_SUM_EQ_TAC;;

(* ------------------------------------------------------------------------- *)
(* Round 14, the loop body, the back edge and the final conversion.          *)
(* ------------------------------------------------------------------------- *)

let edwards448_cb_pcp k =
  mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral k);;

let edwards448_cb_addth jj m =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (SPECL [`u:num`; jj; mk_small_numeral m;
           `(xa,ya,za,wa):num#num#num#num`; `(xt,yt,kt):num#num#num`;
           `(xb,yb,zb,wb):num#num#num#num`] EDWARDS448_CB_ADD_STEP_W);;

let edwards448_cb_topth =
  SPECL [`u:num`; `j:num`;
         `(xa,ya,za,wa):num#num#num#num`; `(xt,yt,kt):num#num#num`;
         `(xb,yb,zb,wb):num#num#num#num`] EDWARDS448_CB_ADD_TOP_W;;

let EDWARDS448_CB_MOVIT_TAC ctx =
  let cfg = ctx.ed_cfg in
  let fb = cfg.ed_fb in
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s0:x86state`
   (edwards448_cb_acc_names fb "a" @ edwards448_cb_tab_names fb "t") THEN
  X86_STEPS_TAC cfg.ed_exec (1--1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let EDWARDS448_CB_ROUND14_TAC ctx =
  let cfg = ctx.ed_cfg in
  let rs = Array.of_list cfg.ed_r14 in
  let p k = edwards448_cb_pcp rs.(k) in
  let z = `0` and z1 = `0 + 1` in
  let zp jj m = edwards448_cb_zpow (edwards448_cb_accv jj m) in
  ENSURES_SEQUENCE_TAC (p 0) (edwards448_cb_sel1_state cfg) THEN
  CONJ_TAC THENL [EDWARDS448_CB_SEL1_TAC ctx; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (p 1) (edwards448_cb_mid cfg false z (zp z 4) None) THEN
  CONJ_TAC THENL [EDWARDS448_CB_TMUL_TAC ctx; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (p 2)
   (edwards448_cb_mid cfg false z (zp z 4) (Some(z,3))) THEN
  CONJ_TAC THENL [EDWARDS448_CB_SEL2_TAC ctx; ALL_TAC] THEN
  MAP_EVERY (fun (m,k) ->
    ENSURES_SEQUENCE_TAC (p k)
     (edwards448_cb_mid cfg false z (zp z m) (Some(z,m - 1))) THEN
    CONJ_TAC THENL
     [EDWARDS448_CB_MADD_TAC ctx z (m - 1) (edwards448_cb_addth z m);
      ALL_TAC])
   [3,3; 2,4; 1,5] THEN
  ENSURES_SEQUENCE_TAC (p 6)
   (edwards448_cb_mid cfg false z1 (zp z 1) (Some(z,0))) THEN
  CONJ_TAC THENL [EDWARDS448_CB_SHIFT_TAC ctx z; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (p 7)
   (edwards448_cb_mid cfg false z1 (zp z 0) (Some(z1,4))) THEN
  CONJ_TAC THENL
   [EDWARDS448_CB_MADD_TAC ctx z1 4 (edwards448_cb_addth z 0); ALL_TAC] THEN
  EDWARDS448_CB_MOVIT_TAC ctx;;

let EDWARDS448_CB_BODY_TAC ctx =
  let cfg = ctx.ed_cfg in
  let rs = Array.of_list cfg.ed_body in
  let p k = edwards448_cb_pcp rs.(k) in
  let jj = `j + 1` and jj1 = `(j + 1) + 1` in
  let zp jj m = edwards448_cb_zpow (edwards448_cb_accv jj m) in
  let a = zp `j:num` 0 in
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC (p 0)
   (edwards448_cb_mid cfg true jj
     (list_mk_comb(`group_mul edwards448_group`,[a; a])) (Some(jj,4))) THEN
  CONJ_TAC THENL [EDWARDS448_CB_DBL_TAC ctx; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (p 1)
   (edwards448_cb_mid cfg true jj (zp jj 4) (Some(jj,3))) THEN
  CONJ_TAC THENL [EDWARDS448_CB_MADD_TAC ctx jj 3 edwards448_cb_topth;
                  ALL_TAC] THEN
  MAP_EVERY (fun (m,k) ->
    ENSURES_SEQUENCE_TAC (p k)
     (edwards448_cb_mid cfg true jj (zp jj m) (Some(jj,m - 1))) THEN
    CONJ_TAC THENL
     [EDWARDS448_CB_MADD_TAC ctx jj (m - 1) (edwards448_cb_addth jj m);
      ALL_TAC])
   [3,2; 2,3; 1,4] THEN
  ENSURES_SEQUENCE_TAC (p 5)
   (edwards448_cb_mid cfg true jj1 (zp jj 1) (Some(jj,0))) THEN
  CONJ_TAC THENL [EDWARDS448_CB_SHIFT_TAC ctx jj; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (p 6)
   (edwards448_cb_mid cfg true jj1 (zp jj 0) (Some(jj1,4))) THEN
  CONJ_TAC THENL
   [EDWARDS448_CB_MADD_TAC ctx jj1 4 (edwards448_cb_addth jj 0); ALL_TAC] THEN
  EDWARDS448_CB_SUBIT_TAC ctx;;

let EDWARDS448_CB_BACKEDGE_TAC ctx =
  let cfg = ctx.ed_cfg in
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s0:x86state`
   (edwards448_cb_acc_names cfg.ed_fb "a" @
    edwards448_cb_tab_names cfg.ed_fb "t") THEN
  X86_STEPS_TAC cfg.ed_exec (1--1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The final conversion: the affine (x, y) = (X / Z, Y / Z), or for x448     *)
(* u = (Y / X)^2.                                                            *)

let EDWARDS448_CB_EXIT_TAC ctx =
  let cfg = ctx.ed_cfg in
  let fb = cfg.ed_fb and execth = cfg.ed_exec in
  REWRITE_TAC[ARITH_RULE `14 - 14 = 0`] THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_ABBREV_READS_TAC `s0:x86state`
   (edwards448_cb_acc_names fb "a") THEN
  X86_STEPS_TAC execth (1--4) THEN ctx.ed_invcall 5 THEN
  (if cfg.ed_x448 then
     X86_STEPS_TAC execth (6--9) THEN ctx.ed_mulcall 10 THEN
     X86_STEPS_TAC execth (11--13) THEN ctx.ed_sqrcall 14
   else
     X86_STEPS_TAC execth (6--9) THEN ctx.ed_mulcall 10 THEN
     X86_STEPS_TAC execth (11--15) THEN ctx.ed_mulcall 16) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `edwards448_exprojective P (x,y,z,w)`) (concl th))) THEN
  W(fun (asl,w) ->
    let kt = if cfg.ed_x448
             then `2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4)` else `n:num` in
    MP_TAC(SPEC kt EDWARDS448_COMB_FINAL_GROUP)) THEN
  ANTS_TAC THENL
   [(if cfg.ed_x448 then
       MP_TAC(SPECL [`n:num`; `2 EXP 447`] MOD_LT_EQ) THEN
       CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC
     else ASM_REWRITE_TAC[ARITH_RULE `2 EXP 448 = 2 EXP (64 * 7)`]);
    DISCH_THEN(fun th -> EXPAND_TAC "u" THEN REWRITE_TAC[th])] THEN
  (if cfg.ed_x448 then
     DISCH_THEN(SUBST1_TAC o MATCH_MP cfg.ed_final) THEN
     REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[]
   else
     DISCH_THEN(SUBST1_TAC o MATCH_MP cfg.ed_final) THEN
     REWRITE_TAC[bignum_pair_from_memory] THEN
     CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
     REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The whole main code.                                                      *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_CB_OPEN_TAC cfg =
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; cfg.ed_bytes_loaded] THEN
  BIGNUM_TERMRANGE_TAC `7` `n:num` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ABBREV_TAC
   (if cfg.ed_x448
    then `u = edwards448_comb_u (2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4))`
    else `u = edwards448_comb_u n`) THEN
  SUBGOAL_THEN `u < 2 EXP 450` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC EDWARDS448_COMB_U_BOUND THEN
    (if cfg.ed_x448 then
       MP_TAC(SPECL [`n:num`; `2 EXP 447`] MOD_LT_EQ) THEN
       CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC
     else ASM_REWRITE_TAC[ARITH_RULE `2 EXP 448 = 2 EXP (64 * 7)`]);
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP`;;

let EDWARDS448_CB_DRIVER_TAC cfg =
  let dbl,madd,sel,mul,sqr,inv = edwards448_cb_call_tacs cfg in
  let ctx = {ed_cfg = cfg;
             ed_digits = EDWARDS448_CB_DIGIT_THMS cfg.ed_tmc cfg.ed_exec 392
                           cfg.ed_digit;
             ed_winsel = EDWARDS448_CB_WIN_SEL cfg.ed_table;
             ed_dblcall = dbl; ed_maddcall = madd; ed_selcall = sel;
             ed_mulcall = mul; ed_sqrcall = sqr; ed_invcall = inv} in
  let pq = edwards448_cb_main_pq cfg in
  let p0 = rhs(concl(TOP_DEPTH_CONV BETA_CONV
             (list_mk_comb(pq,[`0`; `s:x86state`])))) in
  EDWARDS448_CB_OPEN_TAC cfg THEN
  ENSURES_SEQUENCE_TAC (edwards448_cb_pcp (fst cfg.ed_lea))
   (mk_abs(`s:x86state`,
     list_mk_conj(conjuncts(edwards448_cb_common cfg) @
                  [edwards448_cb_scalar cfg `0`]))) THEN
  CONJ_TAC THENL [EDWARDS448_CB_INIT_TAC ctx; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (edwards448_cb_pcp cfg.ed_loop)
   (mk_abs(`s:x86state`,lhand p0)) THEN
  CONJ_TAC THENL [EDWARDS448_CB_ROUND14_TAC ctx; ALL_TAC] THEN
  ENSURES_WHILE_PUP_TAC `14` (edwards448_cb_pcp cfg.ed_loop)
   (edwards448_cb_pcp cfg.ed_back) pq THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    EDWARDS448_CB_BODY_TAC ctx; EDWARDS448_CB_BACKEDGE_TAC ctx;
    EDWARDS448_CB_EXIT_TAC ctx];;

(* ------------------------------------------------------------------------- *)
(* The subroutine wrappers. The standard ABI subroutine theorems are first   *)
(* proved with the precise SIMD frame ZMM0, ..., ZMM15, which the Windows    *)
(* wrappers need since they save only xmm6, ..., xmm15, and the usual        *)
(* theorems with MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI follow by frame   *)
(* weakening.                                                                *)
(* ------------------------------------------------------------------------- *)

let edwards448_cb_simd_frame =
  let fr =
   `MAYCHANGE [RIP] ,,
    MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
    MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
               ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
    MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events]` in
  subst [fr,`MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI`];;

let EDWARDS448_CB_FRAME_WEAKEN_TAC th =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC_ALL o MATCH_MP th) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_FRAME_SUBSUMED) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC;;

let EDWARDS448_CB_FRAME_WEAKEN_SAFE_TAC th =
  MP_TAC th THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> (p ==> q) ==> (p ==> r)`) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_FRAME_SUBSUMED) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC;;

(* The Windows entry saves rdi, rsi and xmm6, ..., xmm15, moves the two      *)
(* arguments, calls the standard entry at offset 0x9c (step 17) and         *)
(* restores them (up to step 31).                                            *)

let EDWARDS448_CB_WINDOWS_PRESERVE_TAC =
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  MAP_EVERY (fun i ->
    ENSURES_PRESERVED_TAC ("init_xmm"^string_of_int i)
     (parse_term("ZMM"^string_of_int i^" :> bottomhalf :> bottomhalf")))
   (6--15) THEN
  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM
   [YMM6; YMM7; YMM8; YMM9; YMM10; YMM11; YMM12; YMM13; YMM14; YMM15]) THEN
  MAP_EVERY (fun i ->
    GHOST_INTRO_TAC (mk_var("init_ymm"^string_of_int i,`:int256`))
     (mk_comb(`read:(x86state,int256)component->x86state->int256`,
              mk_const("YMM"^string_of_int i,[]))))
   (6--15) THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0";;

let EDWARDS448_CB_WINDOWS_EPILOG_TAC n =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  MAP_EVERY (fun i ->
    ABBREV_TAC(mk_eq(mk_var("ymm"^string_of_int i^"_epilog",`:int256`),
      list_mk_comb(`read:(x86state,int256)component->x86state->int256`,
                   [mk_const("YMM"^string_of_int i,[]); sv])))) (6--15);;

let EDWARDS448_CB_WINDOWS_TAIL_TAC wexec (n1,n2) =
  EDWARDS448_CB_WINDOWS_EPILOG_TAC n1 THEN
  X86_STEPS_TAC wexec ((n1+1)--n2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC;;

let EDWARDS448_CB_WINDOWS_CORRECT_TAC (wtmc,wexec) (tmc,execth,th) bldth
                                      frame =
  let off = 0x9c and n1 = 17 and n2 = 31 in
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  REWRITE_TAC[bldth; fst wexec] THEN
  REPLICATE_TAC 5 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  EDWARDS448_CB_WINDOWS_PRESERVE_TAC THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  X86_SUBROUTINE_SIM_TAC (wtmc,wexec,off,tmc,REWRITE_RULE[bldth] th)
    [`read RDI s`; `read RSI s`;
     `read (memory :> bytes (read RSI s,8 * 7)) s`; `tables:num`;
     pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] n1 THEN
  EDWARDS448_CB_WINDOWS_TAIL_TAC wexec (n1,n2) THEN CONV_TAC WORD_BLAST;;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety. The routines are simulated instruction   *)
(* by instruction from entry to return, the calls of the local field         *)
(* operations by their safety theorems. No address and no branch depends on  *)
(* bf, neg or the scalar: the scans load every table entry and bf only       *)
(* enters the masks.                                                         *)
(* ------------------------------------------------------------------------- *)

let edwards448_cb_madd_safe_goal mc off =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `exists f_events.
    forall e win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 424),824))
         [(word pc,LENGTH (mc:byte list)); (win,5376)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RCX s = win /\ read R8 s = bf /\ read R9 s = neg /\
               read events s = e)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events win pc stackpointer returnaddress /\
                  memaccess_inbounds e2
                   [(word_sub stackpointer (word 424),824); (win,5376)]
                   [(word_sub stackpointer (word 424),424);
                    (word_add stackpointer (word 8),392)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 8),392);
             memory :> bytes(word_sub stackpointer (word 424),424)])`);;

let edwards448_cb_dbl_safe_goal mc off frame =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`;
                            mk_small_numeral frame,`frame:num`;
                            mk_small_numeral (frame + 232),`region:num`]
 `exists f_events.
    forall e pc stackpointer returnaddress.
     nonoverlapping (word_sub stackpointer (word frame),region)
                    (word pc,LENGTH (mc:byte list))
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read events s = e)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events pc stackpointer returnaddress /\
                  memaccess_inbounds e2
                   [(word_sub stackpointer (word frame),region)]
                   [(word_sub stackpointer (word frame),frame);
                    (word_add stackpointer (word 8),224)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 8),224);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`);;

let edwards448_cb_select_safe_goal mc off =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `exists f_events.
    forall e out win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (out,168))
         [(word pc,LENGTH (mc:byte list)); (win,5376);
          (word_sub stackpointer (word 8),16)] /\
     ALL (nonoverlapping (word_sub stackpointer (word 8),16))
         [(word pc,LENGTH (mc:byte list)); (win,5376)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDX s = out /\ read RCX s = win /\
               read R8 s = bf /\ read R9 s = neg /\
               read events s = e)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events out win pc stackpointer returnaddress /\
                  memaccess_inbounds e2
                   [(out,168); (win,5376); (word_sub stackpointer (word 8),16)]
                   [(out,168); (word_sub stackpointer (word 8),8)]))
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,168);
                      memory :> bytes(word_sub stackpointer (word 8),8)])`);;

(* The safety of a local copy of a field operation (trimmed code tmc,        *)
(* NOIBT subroutine safety theorem noibtth, safety theorem safeth,           *)
(* callee-saved registers regs, stack use stk), sharpened as the correctness *)
(* theorems used for the calls.                                              *)

let EDWARDS448_CB_LOCAL_SAFE (tmc,noibtth,safeth,regs,stk) =
  X86_SIMD_SHARPEN_RULE noibtth
   (X86_PROMOTE_RETURN_STACK_TAC tmc safeth regs stk THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

(* Simulate a call of the callee at offset off (code subtmc) of the code      *)
(* (mc,exec) at step n, with the callee safety theorem in the assumption     *)
(* th_name, the arguments args after e and before pc + off.                  *)

let EDWARDS448_CB_SAFE_CALL_TAC (mc,exec) (off,subtmc) args th_name allowed n =
  REMOVE_THEN th_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (mc,exec,off,subtmc,safety_th)
      ([`e:(uarch_event)list`] @ args @
       [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
        `read RSP s`; `read (memory :> bytes64(read RSP s)) s`])
      n THENL
     [EXISTS_E2_TAC(ref allowed); LABEL_TAC th_name safety_th]);;

(* Run until RIP = stop, the calls simulated when RIP reaches their entry.   *)

let EDWARDS448_CB_SAFE_RUN_TAC exec calls stop =
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = edwards448_cb_state_num (asl,w) in
    let tac = match List.filter (fun (r',_) -> r' = r) calls with
        (_,t)::_ -> t (n+1)
      | [] -> X86_STEPS_TAC exec [n+1] in
    (tac THEN loop) (asl,w) in
  loop;;

let edwards448_cb_entry off =
  mk_comb(`word:num->int64`,
          mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off));;

(* A routine of the blob (mc,exec) with a frame below the return address,     *)
(* calling the local multiplication and squaring (offset, trimmed code,      *)
(* safety theorem from EDWARDS448_CB_LOCAL_SAFE). The f_events of the        *)
(* statement, of the arguments vars and the entry stack pointer, is          *)
(* expressed through f_ev_body of the frame bottom.                          *)

let EDWARDS448_CB_SAFE_ROUTINE_TAC (mc,exec) (muloff,multmc,multh)
                                   (sqroff,sqrtmc,sqrth) vars frame =
  let allowed = vars @ [`pc:num`; `stackpointer:int64`;
                        `returnaddress:int64`] in
  let calls =
   [edwards448_cb_entry muloff,
    EDWARDS448_CB_SAFE_CALL_TAC (mc,exec) (muloff,multmc)
      [`read RDI s`; `read RSI s`; `read RDX s`] "H_MUL_SAFE" allowed;
    edwards448_cb_entry sqroff,
    EDWARDS448_CB_SAFE_CALL_TAC (mc,exec) (sqroff,sqrtmc)
      [`read RDI s`; `read RSI s`] "H_SQR_SAFE" allowed]
  and callees = [multh,"H_MUL_SAFE"; sqrth,"H_SQR_SAFE"] in
  let fv = mk_var("f_ev_body",
             itlist mk_fun_ty (map type_of allowed) `:(uarch_event)list`) in
  let body = list_mk_comb(fv, vars @
               [`pc:num`;
                subst [mk_small_numeral frame,`n:num`]
                 `word_sub stackpointer (word n):int64`;
                `returnaddress:int64`]) in
  MAP_EVERY (fun (th,nm) -> ASSUME_CALLEE_SAFETY_TAILED_TAC th nm) callees THEN
  CONCRETIZE_F_EVENTS_TAC (list_mk_abs(allowed,body)) THEN
  META_EXISTS_TAC THEN
  REPEAT(W(fun (asl,w) ->
    if name_of(fst(dest_forall w)) = "stackpointer" then NO_TAC
    else GEN_TAC)) THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_SAFE_RUN_TAC exec calls `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* The selection routine: a frame of 8 bytes, no calls. *)

let EDWARDS448_CB_SAFE_SELECT_TAC (mc,exec) =
  CONCRETIZE_F_EVENTS_TAC
   `\(out:int64) (win:int64) (pc:num) (stackpointer:int64)
     (returnaddress:int64).
      f_ev_sel out win pc (word_sub stackpointer (word 8)) returnaddress
      :(uarch_event)list` THEN
  META_EXISTS_TAC THEN
  REPEAT(W(fun (asl,w) ->
    if name_of(fst(dest_forall w)) = "stackpointer" then NO_TAC
    else GEN_TAC)) THEN
  WORD_FORALL_OFFSET_TAC 8 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_SAFE_RUN_TAC exec [] `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* ------------------------------------------------------------------------- *)
(* The main code, for the configuration with the routine offsets in the     *)
(* blob, the safety theorems of the three routines and of the local mul,    *)
(* sqr and inv copies.                                                       *)
(* ------------------------------------------------------------------------- *)

let edwards448_cb_safe_main_allowed_body =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `i:num`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

let edwards448_cb_safe_main_allowed =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

(* The RIP after the jne closing the loop, counted down in r13 from 14:      *)
(* back to the loop head unless i + 1 = 14.                                  *)

let EDWARDS448_CB_LOOP_PC_TAC k =
  let tm = subst [k,`k:num`]
    `~(val (word_sub (word (k - i)) (word 1):int64) = 0) <=> i + 1 < k` in
  fun i ->
    let tm' = subst [i,`i:num`] tm in
    SUBGOAL_THEN tm' SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_1] THEN
      W(fun (asl,w) ->
        let t = lhand(rand(lhand w)) in
        SUBGOAL_THEN (mk_eq(t,rand(rand t))) SUBST1_TAC) THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN REFL_TAC];;

let EDWARDS448_CB_COUNTER_TAC =
  IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];;

let edwards448_cb_safe_inv fb =
  subst [mk_small_numeral fb,`fb:num`; mk_small_numeral (fb + 464),`fr:num`]
 `\i s. read RSP s = word_add stackpointer (word fb) /\
        read R12 s = word tables /\
        read R13 s = word(14 - i) /\
        read (memory :> bytes64 (word_add stackpointer (word fr))) s = res`;;

let edwards448_cb_f_events =
 `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
    APPEND (f_ev_post scalar res tables pc stackpointer)
     (APPEND
       (ENUMERATEL 14 (\i. f_ev_body scalar res tables pc stackpointer i))
       (f_ev_pre scalar res tables pc stackpointer))
    :(uarch_event)list`;;

let EDWARDS448_CB_MAIN_SAFE_TAC cfg (dbloff,maddoff,seloff)
                                dblth maddth selth mulsafe sqrsafe invsafe =
  let execth = cfg.ed_exec in
  let tmc' = SPECL [`pc:num`; `tables:num`] cfg.ed_tmc in
  let r = cfg.ed_roff in
  let rcall off nm args allowed =
    edwards448_cb_entry(r + off),
    EDWARDS448_CB_SAFE_CALL_TAC (tmc',execth) (r,cfg.ed_routines)
      args nm allowed in
  let lcall (off,tmc,_) nm args allowed =
    edwards448_cb_entry off,
    EDWARDS448_CB_SAFE_CALL_TAC (tmc',execth) (off,tmc) args nm allowed in
  let calls allowed =
   [rcall dbloff "H_DBL_SAFE" [] allowed;
    rcall maddoff "H_MADD_SAFE" [`read RCX s`; `read R8 s`; `read R9 s`]
      allowed;
    rcall seloff "H_SEL_SAFE"
      [`read RDX s`; `read RCX s`; `read R8 s`; `read R9 s`] allowed;
    lcall cfg.ed_mul "H_MUL_SAFE" [`read RDI s`; `read RSI s`; `read RDX s`]
      allowed;
    lcall cfg.ed_sqr "H_SQR_SAFE" [`read RDI s`; `read RSI s`] allowed;
    lcall cfg.ed_inv "H_INV_SAFE" [`read RDI s`; `read RSI s`] allowed] in
  let pcp = edwards448_cb_pcp in
  ASSUME_CALLEE_SAFETY_TAILED_TAC dblth "H_DBL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC maddth "H_MADD_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC selth "H_SEL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC mulsafe "H_MUL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC sqrsafe "H_SQR_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC invsafe "H_INV_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC edwards448_cb_f_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; ALL; fst execth] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; cfg.ed_bytes_loaded] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `14` (pcp cfg.ed_loop) (pcp (cfg.ed_back + 6))
    (edwards448_cb_safe_inv cfg.ed_fb) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Before the loop ***)

    ENSURES_INIT_TAC "s0" THEN
    EDWARDS448_CB_SAFE_RUN_TAC execth (calls edwards448_cb_safe_main_allowed)
     (edwards448_cb_entry (fst cfg.ed_lea - 7)) THEN
    W(fun (asl,w) ->
      X86_STEPS_TAC execth [edwards448_cb_state_num (asl,w) + 1]) THEN
    FIRST_X_ASSUM(fun th ->
      if can (term_match [] `read R12 s = a`) (concl th)
      then MP_TAC th else NO_TAC) THEN
    IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    EDWARDS448_CB_SAFE_RUN_TAC execth (calls edwards448_cb_safe_main_allowed)
     (edwards448_cb_entry cfg.ed_loop) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body: the routine calls, the scalar word, the jne ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    EDWARDS448_CB_SAFE_RUN_TAC execth
     (calls edwards448_cb_safe_main_allowed_body)
     (edwards448_cb_entry cfg.ed_back) THEN
    W(fun (asl,w) ->
      X86_STEPS_TAC execth [edwards448_cb_state_num (asl,w) + 1]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [EDWARDS448_CB_LOOP_PC_TAC `14` `i:num`; ALL_TAC] THEN
    CONJ_TAC THENL [EDWARDS448_CB_COUNTER_TAC; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** After the loop ***)

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    EDWARDS448_CB_SAFE_RUN_TAC execth (calls edwards448_cb_safe_main_allowed)
     (edwards448_cb_entry cfg.ed_end) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC];;

(* The Windows wrapper. *)

let EDWARDS448_CB_WINDOWS_SAFE_TAC (wtmc,wexec) (tmc,execth,th) bldth frame =
  let off = 0x9c and n1 = 17 and n2 = 31 in
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[bldth; fst execth] th) "H_CALLEE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  REWRITE_TAC[bldth; fst wexec] THEN
  REPLICATE_TAC 4 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  EDWARDS448_CB_WINDOWS_PRESERVE_TAC THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (wtmc,wexec,off,tmc,subth)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `tables:num`;
       pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
      n1) THENL
   [EXISTS_E2_TAC(ref [`tables:num`; `pc:num`; `stackpointer:int64`]);
    ALL_TAC] THEN
  EDWARDS448_CB_WINDOWS_TAIL_TAC wexec (n1,n2) THEN TRY(CONV_TAC WORD_BLAST) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;
