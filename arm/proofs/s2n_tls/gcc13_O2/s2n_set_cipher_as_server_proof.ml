(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_set_cipher_as_server_spec.ml.                 *)
(*                                                                           *)
(* The function is proved by symbolic execution of its code, with the        *)
(* callees used through their theorems (the key exchange callbacks through   *)
(* their contracts). The loop over the cipher suites of the preferences,     *)
(* whose body has many paths, is cut at the labels where the paths merge:    *)
(* each tail of the code is a lemma (an assumption of the main proof, built  *)
(* by S2N_SCA_TAIL from the strings of its precondition facts) of the form   *)
(* !ghosts. hypotheses ==> ensures arm (facts at the label) (the state at    *)
(* the return) (the frame of the theorem). The lemmas, from the end of the   *)
(* code: tailE70 (the body for a suite of the list), tailI (the suite is in  *)
(* the list), scan (the list of the client for the IANA value of a suite, by *)
(* induction on the entries left), tailG (the start of the body), loop (the  *)
(* loop, by induction on the suites left), n1 (the entry of the loop), n2    *)
(* (the boosting of chacha20), n3 (the security policy), rs and rsetup (the  *)
(* scan for TLS_EMPTY_RENEGOTIATION_INFO_SCSV) and fs (the scan for          *)
(* TLS_FALLBACK_SCSV).                                                       *)
(*                                                                           *)
(* The data that the code reads with quantified addresses is carried across  *)
(* steps and calls as predicates on the states (the simulation drops         *)
(* quantified facts), which the frame of the code preserves.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_cipher_as_server_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* ------------------------------------------------------------------------- *)
(* The execution of the image, the registers that the proof preserves, and   *)
(* the lemmas on the bytes of the structures read by the code.               *)
(* ------------------------------------------------------------------------- *)
let S2N_SET_CIPHER_AS_SERVER_GCC13_O2_EXEC = S2N_TLS_GCC13_O2_EXEC
  ["s2n_set_cipher_as_server"; "plt_tls_get_addr"];;
let sca_ex = S2N_SET_CIPHER_AS_SERVER_GCC13_O2_EXEC;;
let sca_cst = S2N_CALCULATE_STACKTRACE_TAC sca_ex;;
let sca_pre =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
  ENSURES_PRESERVED_TAC "x26_init" `X26` THEN
  ENSURES_PRESERVED_TAC "x27_init" `X27` THEN
  ENSURES_PRESERVED_TAC "x28_init" `X28`;;
let sca_fin = S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE);;
let sca_nonnull t =
    SUBGOAL_THEN (mk_comb(`~`,mk_comb(mk_comb(`(=):num->num->bool`,
      mk_comb(`val:int64->num`,t)),`0`))) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

let S2N_SCA_READ_FIELD = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_sca_field_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;
let S2N_SCA_VAL_BYTES = prove
 (`(!(a:int64) s. val(read (memory :> bytes8 a) s) =
                  read (memory :> bytes(a,1)) s) /\
   (!(a:int64) s. val(read (memory :> bytes16 a) s) =
                  read (memory :> bytes(a,2)) s) /\
   (!(a:int64) s. val(read (memory :> bytes32 a) s) =
                  read (memory :> bytes(a,4)) s) /\
   (!(a:int64) s. val(read (memory :> bytes64 a) s) =
                  read (memory :> bytes(a,8)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; BYTES16_WBYTES;
              BYTES32_WBYTES; BYTES64_WBYTES; VAL_READ_WBYTES; DIMINDEX_8;
              DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SCA_READ_WORDS = prove
 (`(!(a:int64) n N k s.
      read (memory :> bytes(a,n)) s = N /\ k + 1 <= n
      ==> read (memory :> bytes8(word_add a (word k))) s =
          word(s2n_sca_field_gcc13_O2 N k 1)) /\
   (!(a:int64) n N k s.
      read (memory :> bytes(a,n)) s = N /\ k + 4 <= n
      ==> read (memory :> bytes32(word_add a (word k))) s =
          word(s2n_sca_field_gcc13_O2 N k 4)) /\
   (!(a:int64) n N k s.
      read (memory :> bytes(a,n)) s = N /\ k + 8 <= n
      ==> read (memory :> bytes64(word_add a (word k))) s =
          word(s2n_sca_field_gcc13_O2 N k 8))`,
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[S2N_SCA_VAL_BYTES] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_SCA_READ_FIELD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* the fields at offset 0 *)
let S2N_SCA_READ_WORDS0 =
  let mk th = GEN_ALL(REWRITE_RULE[WORD_ADD_0; ADD_CLAUSES]
                (INST [`0`,`k:num`] (SPEC_ALL th))) in
  end_itlist CONJ (map mk (CONJUNCTS S2N_SCA_READ_WORDS));;
let S2N_SCA_BYTE_MOD = prove
 (`!n. word(n MOD 256):byte = word n`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_SCA_TLS_U16 = prove
 (`!w:int16. tls_u16 w = [word(val w DIV 256); word(val w)]`,
  GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND] THEN
  REWRITE_TAC[S2N_SCA_BYTE_MOD]);;

let S2N_SCA_MOD16 = GEN `x:num`
  (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
    (SPECL [`x:num`; `256`; `256`] MOD_MULT_MOD));;

let S2N_SCA_B01 = prove
 (`!b0 b1. b0 < 256 /\ b1 < 256
    ==> (((256 * b0 + b1) MOD 65536) DIV 256) MOD 256 +
        256 * ((256 * b0 + b1) MOD 65536 MOD 256 + 0) = b0 + 256 * b1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(256 * b0 + b1) MOD 65536 = 256 * b0 + b1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(256 * b0 + b1) DIV 256 = b0 /\
                (256 * b0 + b1) MOD 256 = b1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `b1:num` THEN ASM_ARITH_TAC;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `b0:num` THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_SCA_READ_IANA = prove
 (`!(a:int64) n N s.
     read (memory :> bytes(a,n)) s = N /\ 26 <= n
     ==> read (memory :> bytelist(word_add a (word 24),2)) s =
         tls_u16(s2n_sca_iana_gcc13_O2 N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `N:num`; `24`; `2`; `s:armstate`]
         S2N_SCA_READ_FIELD) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[S2N_SCA_TLS_U16; READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[LENGTH; ARITH] THEN ASM_REWRITE_TAC[num_of_bytelist] THEN
  REWRITE_TAC[s2n_sca_iana_gcc13_O2; s2n_sca_field_gcc13_O2] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_16] THEN
  ABBREV_TAC `x = N DIV 2 EXP (8 * 24)` THEN
  SUBGOAL_THEN `N DIV 2 EXP (8 * 25) = x DIV 256` SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[DIV_DIV] THEN
    AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  MP_TAC(SPEC `x:num` S2N_SCA_MOD16) THEN
  MP_TAC(SPECL [`x MOD 256`; `(x DIV 256) MOD 256`] S2N_SCA_B01) THEN
  ANTS_TAC THENL [CONJ_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The builders of the statements of the tail lemmas.                        *)
(* ------------------------------------------------------------------------- *)
let sca_mk_nov a b =
  mk_comb(mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`,a),b);;

(* ---- tail lemma statements ---- *)
let sca_fix_types (asl,w) tm =
  let gfvs = itlist (fun (_,th) l -> union (thm_frees th) l) asl (frees w) in
  let theta = itlist (fun v acc ->
     try let g = find (fun u -> fst(dest_var u) = fst(dest_var v)) gfvs in
         let tyv = snd(dest_var v) and tyg = snd(dest_var g) in
         if tyv = tyg then acc else type_match tyv tyg acc
     with Failure _ -> acc) (frees tm) [] in
  inst theta tm;;

let sca_conj fs = String.concat " /\\ " fs;;

let sca_tail_stmt_x ghost_names hyps hyp_fs facts post (g:goal) =
  let (asl,w) = g in
  let pre = sca_fix_types g (parse_term ("\\s. " ^ sca_conj facts)) in
  let post = sca_fix_types g (parse_term post) in
  let hyps = map (fun h -> sca_fix_types g (parse_term h)) hyps @
             map (fun f -> f g) hyp_fs in
  let fvs = frees pre @ frees post @ flat (map frees hyps) in
  let ghosts = map (fun n -> find (fun v -> fst(dest_var v) = n) fvs)
                   ghost_names in
  let c = rand w in
  let ens = list_mk_icomb "ensures" [`arm`; pre; post; c] in
  list_mk_forall(ghosts,
    if hyps = [] then ens else mk_imp(list_mk_conj hyps,ens));;

let sca_tail_stmt ghost_names hyps facts post (g:goal) =
  sca_tail_stmt_x ghost_names hyps [] facts post g;;

let S2N_SCA_TAIL name ghost_names hyps facts post tac =
  W(fun g ->
    SUBGOAL_THEN (sca_tail_stmt ghost_names hyps facts post g) (LABEL_TAC name)
    THENL [tac; ALL_TAC]);;

let S2N_SCA_TAILX name ghost_names hyps hyp_fs facts post tac =
  W(fun g ->
    SUBGOAL_THEN (sca_tail_stmt_x ghost_names hyps hyp_fs facts post g)
      (LABEL_TAC name) THENL [tac; ALL_TAC]);;

(* the stack slots of the frame of the function *)
let sca_sp = "word_sub stackpointer (word 176)";;
let sca_slot k = if k = 0 then sca_sp
                 else Printf.sprintf "word_add (%s) (word %d)" sca_sp k;;
let sca_saved =
  ["x29_init";"returnaddress";"x19_init";"x20_init";"x21_init";"x22_init";
   "x23_init";"x24_init";"x25_init";"x26_init";"x27_init";"x28_init"];;
let sca_saved_facts =
  mapi (fun i v -> Printf.sprintf "read (memory :> bytes64 (%s)) s = %s"
                    (sca_slot (8 * i)) v) sca_saved;;
let sca_common label =
  ["aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc";
   Printf.sprintf "read PC s = word(pc + %d)" label;
   Printf.sprintf "read SP s = %s" sca_sp;
   Printf.sprintf "read X29 s = %s" sca_sp] @ sca_saved_facts;;

(* the memory facts that hold throughout the loop *)
let sca_env_facts =
  ["read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga";
   "read (memory :> bytes64(word(pc + got_memcmp))) s = mcf";
   "read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s = \
     word 0";
   "read (memory :> bytes(ea,el)) s = ev";
   "read (memory :> bytes64(word(pc + got_s2n_chacha20_poly1305))) s = \
     word(pc + data_s2n_chacha20_poly1305)"];;
let sca_conn_facts =
  ["read (memory :> bytes64(word_add conn (word 176))) s = sec";
   "read (memory :> bytes32 conn) s = fl2";
   "read (memory :> bytes8(word_add conn (word 163))) s = av";
   "read (memory :> bytes64(word_add conn (word 1592))) s = psk";
   "read (memory :> bytes64(word_add conn (word 8))) s = config";
   "read (memory :> bytes(word_add conn (word 4),900)) s = c1";
   "read (memory :> bytes(word_add conn (word 912),3368)) s = c2";
   "read (memory :> bytes(xa,xl)) s = xv";
   "read (memory :> bytes8(word_add conn (word 1504))) s = ex";
   "read (memory :> bytes8(word_add conn (word 1505))) s = wcf";
   "(!t. t < 3 ==> read (memory :> bytes64(word_add conn (word (1440 + 8 * \
     t)))) s = em t /\\ read (memory :> bytes64(word_add conn (word (1472 + 8 \
     * t)))) s = wm t /\\ read (memory :> bytes64(word_add config (word (24 + \
     8 * t)))) s = dc t)";
   "read (memory :> bytes16 cp) s = ncs";
   "read (memory :> bytes64(word_add cp (word 8))) s = suites";
   "(~(psk = word 0) ==> read (memory :> bytes32(word_add psk (word 56))) s = \
     hm)";
   "s2n_sca_data_gcc13_O2 pc (val ncs) suites av cs csv svv fs fc ciph rafn \
     cifn s";
   "s2n_sca_wire_gcc13_O2 wire count len e s"];;

(* the registers and stack slots of the loop *)
let sca_loop_facts =
  ["read X20 s = word_zx (count:int32)"; "read X21 s = word_zx (len:int32)";
   "read X23 s = cp"; "read X26 s = word_zx (count:int32)";
   "read X27 s = wire";
   Printf.sprintf "read (memory :> bytes64 (%s)) s = word_zx (word_sub len \
     (word 2):int32):int64" (sca_slot 96);
   Printf.sprintf "read (memory :> bytes64 (%s)) s = conn" (sca_slot 104);
   Printf.sprintf "read (memory :> bytes64 (%s)) s = word_add (%s) (word 168)"
     (sca_slot 112) sca_sp;
   Printf.sprintf "read (memory :> bytes64 (%s)) s = f" (sca_slot 120);
   Printf.sprintf "read (memory :> bytes64 (%s)) s = l" (sca_slot 128);
   Printf.sprintf "read (memory :> bytes32 (%s)) s = (if st then word \
     0xffffffff else word 0)" (sca_slot 140)];;

let sca_post_regs =
  ["read SP s = stackpointer"; "read X30 s = returnaddress";
   "read X29 s = x29_init"; "read X19 s = x19_init"; "read X20 s = x20_init";
   "read X21 s = x21_init"; "read X22 s = x22_init"; "read X23 s = x23_init";
   "read X24 s = x24_init"; "read X25 s = x25_init"; "read X26 s = x26_init";
   "read X27 s = x27_init"; "read X28 s = x28_init"];;

let sca_post_loop res =
  "\\s. " ^ sca_conj (["read PC s = returnaddress";
    "read (memory :> bytes32 conn) s = fl2";
    "s2n_sca_final_gcc13_O2 (" ^ res ^ ") sec tlsb s"] @ sca_post_regs);;

(* loop state facts for given pointers f l and index term it in X22 *)
let sca_loop_facts_fl fv lv =
  ["read X20 s = word_zx (count:int32)"; "read X21 s = word_zx (len:int32)";
   "read X23 s = cp"; "read X26 s = word_zx (count:int32)";
   "read X27 s = wire";
   Printf.sprintf "read (memory :> bytes64 (%s)) s = word_zx (word_sub len \
     (word 2):int32):int64" (sca_slot 96);
   Printf.sprintf "read (memory :> bytes64 (%s)) s = conn" (sca_slot 104);
   Printf.sprintf "read (memory :> bytes64 (%s)) s = word_add (%s) (word 168)"
     (sca_slot 112) sca_sp;
   Printf.sprintf "read (memory :> bytes64 (%s)) s = %s" (sca_slot 120) fv;
   Printf.sprintf "read (memory :> bytes64 (%s)) s = %s" (sca_slot 128) lv;
   Printf.sprintf "read (memory :> bytes32 (%s)) s = (if st then word \
     0xffffffff else word 0)" (sca_slot 140)];;
let sca_env_all = sca_env_facts @ sca_conn_facts;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic lemmas on the entries, the data and the cipher preferences.    *)
(* ------------------------------------------------------------------------- *)
let S2N_SCA_CONT_SUB = prove
 (`!(a:int64) off m n. off + m <= n
     ==> contained (word_add a (word off),m) (a,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXISTS_TAC `off + j` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]]);;

let sca_nov5 x =
  list_mk_conj (map (fun r -> sca_mk_nov x r)
    [`(conn:int64,4)`; `(word_add conn (word 904):int64,8)`;
     `(sec:int64,8)`; `(tlsb:int64,36)`;
     `(word_sub stackpointer (word 704):int64,704)`]);;

let S2N_SCA_DATA_APART = prove
 (list_mk_forall([`x:int64`;`xn:num`;`d:int64`;`dn:num`],
   mk_imp(list_mk_conj
     [`nonoverlapping (conn:int64,4280) (d:int64,dn)`;
      `nonoverlapping (sec:int64,8) (d:int64,dn)`;
      `nonoverlapping (tlsb:int64,36) (d:int64,dn)`;
      `nonoverlapping (word_sub stackpointer (word 704):int64,704)
        (d:int64,dn)`;
      `contained (x:int64,xn) (d:int64,dn)`], sca_nov5 `(x:int64,xn:num)`)),
  REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `(d:int64,dn:num)` THEN
  ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let S2N_SCA_WIRE_APART = prove
 (list_mk_forall([`wire:int64`;`count:int32`;`len:int32`;`k:num`],
   mk_imp(list_mk_conj
     [`2 <= val (len:int32)`; `k < val (count:int32)`;
      `val (wire:int64) + (val (count:int32) + 1) * val (len:int32) <= 2 EXP
        64`;
      `nonoverlapping (wire:int64,(val (count:int32) + 1) * val (len:int32))
        (conn:int64,4280)`;
      `nonoverlapping (wire:int64,(val (count:int32) + 1) * val (len:int32))
        (sec:int64,8)`;
      `nonoverlapping (wire:int64,(val (count:int32) + 1) * val (len:int32))
        (tlsb:int64,36)`;
      `nonoverlapping (wire:int64,(val (count:int32) + 1) * val (len:int32))
        (word_sub stackpointer (word 704):int64,704)`],
     sca_nov5 `(word_add wire (word(val (len:int32) - 2 + k * val
       len)):int64,2)`)),
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `(k + 1) * val (len:int32) <= (val (count:int32) + 1) * val len`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_add (wire:int64) (word(val (len:int32) - 2 + k * val
     len)),2)
              (wire,(val (count:int32) + 1) * val len)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_CONT_SUB THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RIGHT_ADD_DISTRIB; MULT_CLAUSES]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(wire:int64,(val (count:int32) + 1) * val (len:int32))` THEN
  ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let S2N_SCA_ARR_CONT = prove
 (`!(suites:int64) n i (d:int64) dn.
     contained (suites,8 * n) (d,dn) /\ i < n
     ==> contained (word_add suites (word (8 * i)),8) (d,dn)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_TRANS THEN
  EXISTS_TAC `suites:int64` THEN EXISTS_TAC `8 * n` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_SCA_CONT_SUB THEN ASM_ARITH_TAC);;

let S2N_SCA_KX_CONT = prove
 (`!(kx:int64) (d:int64) dn.
     contained (word_add kx (word 24),16) (d,dn)
     ==> contained (word_add kx (word 24),8) (d,dn) /\
         contained (word_add kx (word 32),8) (d,dn)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CONTAINED_TRANS THEN
    EXISTS_TAC `word_add (kx:int64) (word 24)` THEN EXISTS_TAC `16` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`word_add (kx:int64) (word 24)`; `0`; `8`; `16`]
                 S2N_SCA_CONT_SUB) THEN
    REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[]];
    MATCH_MP_TAC CONTAINED_TRANS THEN
    EXISTS_TAC `word_add (kx:int64) (word 24)` THEN EXISTS_TAC `16` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`word_add (kx:int64) (word 24)`; `8`; `8`; `16`]
                 S2N_SCA_CONT_SUB) THEN
    ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]
      THEN
                    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[]]]);;

let S2N_SCA_NUM_CONT = prove
 (`!pc c m. libs2n_data <= c /\ c + m <= libs2n_data + libs2n_data_size
     ==> contained (word(pc + c):int64,m)
                   (word(pc + libs2n_data),libs2n_data_size)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXISTS_TAC `(c - libs2n_data) + j` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_SCA_READ_BYTELIST = prove
 (`!(a:int64) n s. read (memory :> bytelist(a,n)) s =
                   bytelist_of_num n (read (memory :> bytes(a,n)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read]);;

let S2N_SCA_FR64 = prove
 (`!(a:int64) s s'. read (memory :> bytes(a,8)) s' = read (memory :>
   bytes(a,8)) s
     ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; S2N_SCA_VAL_BYTES] THEN
  ASM_REWRITE_TAC[]);;

let S2N_SCA_FRBL = prove
 (`!(a:int64) n s s'. read (memory :> bytes(a,n)) s' = read (memory :>
   bytes(a,n)) s
     ==> read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_SCA_READ_BYTELIST] THEN
  ASM_REWRITE_TAC[]);;

let S2N_SCA_TBL_BOUNDS = prove
 (`!i. i < 36
       ==> libs2n_data <= SND(EL i s2n_all_cipher_suites_gcc13_O2) /\
           SND(EL i s2n_all_cipher_suites_gcc13_O2) + 104 <=
           libs2n_data + libs2n_data_size`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[SND] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SCA_NONNULL = prove
 (`!a:int64 n. nonoverlapping (a,n) (word 0,1) /\ ~(n = 0) ==> ~(a = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `0`]) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ARITH] THEN ASM_ARITH_TAC);;

let S2N_SCA_CP_CONT = prove
 (`!(cp:int64) (d:int64) dn.
     contained (cp,24) (d,dn)
     ==> contained (cp,2) (d,dn) /\ contained (word_add cp (word 8),8) (d,dn)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CONTAINED_TRANS THEN
    EXISTS_TAC `cp:int64` THEN EXISTS_TAC `24` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`cp:int64`; `0`; `2`; `24`] S2N_SCA_CONT_SUB) THEN
    REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[]];
    MATCH_MP_TAC CONTAINED_TRANS THEN
    EXISTS_TAC `cp:int64` THEN EXISTS_TAC `24` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`cp:int64`; `8`; `8`; `24`] S2N_SCA_CONT_SUB) THEN
    ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[]]]);;

let S2N_SCA_FR16 = prove
 (`!(a:int64) s s'. read (memory :> bytes(a,2)) s' = read (memory :>
   bytes(a,2)) s
     ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; S2N_SCA_VAL_BYTES] THEN
  ASM_REWRITE_TAC[]);;

let S2N_SCA_FR32 = prove
 (`!(a:int64) s s'. read (memory :> bytes(a,4)) s' = read (memory :>
   bytes(a,4)) s
     ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; S2N_SCA_VAL_BYTES] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The data read through quantified addresses as predicates on the state,    *)
(* and its preservation by the frame.                                        *)
(* ------------------------------------------------------------------------- *)
(* the preservation of the quantified data by the frame *)

(* the facts about the cipher preferences and the PSK that the loop reads,   *)
(* as a predicate on the state (the simulation does not carry facts with an  *)
(* explicit read of an old state across steps, but does keep predicates)     *)
let s2n_sca_cpsk_gcc13_O2 = new_definition
 `s2n_sca_cpsk_gcc13_O2 (cp:int64) (ncs:int16) (suites:int64) (psk:int64)
    (hm:int32) (s:armstate) <=>
    read (memory :> bytes16 cp) s = ncs /\
    read (memory :> bytes64(word_add cp (word 8))) s = suites /\
    (~(psk = word 0)
     ==> read (memory :> bytes32(word_add psk (word 56))) s = hm)`;;

let sca_ct_tm s =
  vsubst [s,`s:armstate`]
   `s2n_sca_data_gcc13_O2 pc (val (ncs:int16)) suites av cs csv svv fs fc ciph
     rafn cifn s /\
    s2n_sca_wire_gcc13_O2 wire (count:int32) (len:int32) e s /\
    s2n_sca_cpsk_gcc13_O2 cp ncs suites psk hm s`;;

let sca_frame_of_goal (asl,w) = rand w;;

let sca_pres_stmt (asl,w) =
  let c = sca_frame_of_goal (asl,w) in
  let s = `s:armstate` and s' = `s':armstate` in
  mk_forall(s,mk_forall(s',
    mk_imp(mk_comb(mk_comb(c,s),s'), mk_imp(sca_ct_tm s, sca_ct_tm s'))));;

(* reads of a region that the frame does not write *)
let sca_fr_stmt (asl,w) =
  let c = sca_frame_of_goal (asl,w) in
  let s = `s:armstate` and s' = `s':armstate` in
  let a = `a:int64` and n = `n:num` in
  let nov r = sca_mk_nov `(a:int64,n:num)` r in
  list_mk_forall([a;n;s;s'],
   mk_imp(mk_comb(mk_comb(c,s),s'),
    mk_imp(list_mk_conj [
     nov `(conn:int64,4)`; nov `(word_add conn (word 904):int64,8)`;
     nov `(sec:int64,8)`; nov `(tlsb:int64,36)`;
     nov `(word_sub stackpointer (word 704):int64,704)`],
     `read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s`)));;

let S2N_SCA_FR_TAC tac =
  W(fun g -> SUBGOAL_THEN (sca_fr_stmt g) (LABEL_TAC "fr") THENL [tac;
    ALL_TAC]);;

let S2N_SCA_PRES_TAC tac =
  W(fun g -> SUBGOAL_THEN (sca_pres_stmt g) (LABEL_TAC "pres") THENL [tac;
    ALL_TAC]);;

let S2N_SCA_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;
let sca_expand_frame_tac =
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM);;
let sca_fr_proof_tac =
  REPEAT GEN_TAC THEN sca_expand_frame_tac THEN STRIP_TAC THEN
  S2N_SCA_READ_FRAME_TAC THEN REFL_TAC;;

let S2N_SCA_HI_LEMMA = prove
 (`!i (n:int16). i + 1 <= val n
     ==> ((val (word_add (word i:int64) (word 1)) <=
           val (word_zx (word_zx n:int32):int64) /\
           ~(val (word_sub (word_zx (word_zx n:int32):int64)
                           (word_add (word i:int64) (word 1))) = 0))
          <=> i + 1 < val n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `n:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD; VAL_WORD_SUB_CASES; VAL_WORD_ZX_GEN; VAL_WORD;
              DIMINDEX_64; DIMINDEX_32] THEN
  SUBGOAL_THEN `val (n:int16) < 2 EXP 32 /\ val n < 2 EXP 64 /\
                i + 1 < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC);;

let S2N_SCA_BR_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let pct = mk_comb(`read PC:armstate->int64`,s) in
    let pcth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
    let c = match rand(concl pcth) with
        Comb(Comb(Comb(Const("COND",_),c),_),_) -> c
      | _ -> failwith "S2N_SCA_BR_TAC: no conditional PC" in
    ASM_CASES_TAC c THEN S2N_PC_TAC [] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = c || concl th = mk_neg c
      then ASSUME_TAC(REWRITE_RULE[VAL_EQ_0] th) else NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The tactic that runs the code, and the callee handlers.                   *)
(* ------------------------------------------------------------------------- *)
(* ---- run tactic (adapted from S2N_CSC_RUN_TAC) ---- *)
let sca_sp_norm tm =
  match tm with
    Comb(Comb(Const("word_add",_),
              Comb(Comb(Const("word_sub",_),x),Comb(Const("word",_),a))),
         Comb(Const("word",_),b))
      when is_numeral a && is_numeral b ->
        let an = dest_numeral a and bn = dest_numeral b in
        let tm' =
          if bn =/ an then x
          else if bn >/ an then
            mk_binop `word_add:int64->int64->int64` x
              (mk_comb(`word:num->int64`,mk_numeral(bn -/ an)))
          else
            mk_binop `word_sub:int64->int64->int64` x
              (mk_comb(`word:num->int64`,mk_numeral(an -/ bn))) in
        prove(mk_eq(tm,tm'),CONV_TAC WORD_RULE)
  | _ -> failwith "sc_sp_norm";;

let S2N_SCA_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_SCA_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_SCA_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_SCA_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         if mem n stops then ALL_TAC gl else
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_SCA_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_SCA_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run)
         gl in
    run;;

let sca_lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;
let sca_cs_tac = S2N_CALCULATE_STACKTRACE_TAC sca_ex;;
let sca_gsp k =
  S2N_SUBROUTINE_SIM_TAC (sca_lth, sca_ex,
    S2N_CONNECTION_GET_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `read X1 s`; `config:int64`; `override:int64`;
    `cpolicy:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;
let sca_subs0 =
  [layout "s2n_calculate_stacktrace",
   (fun k -> sca_cs_tac [`pc:num`; `read X30 s`] k);
   layout "s2n_connection_get_security_policy", sca_gsp];;

(* run, split at unresolved branches, finish the paths that return *)
let sca_pc_value (asl,w) =
  let s = rand w in
  let pct = mk_comb(`read PC:armstate->int64`,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = pct) asl)));;

let rec S2N_SCA_PATHS_TAC run fret (asl,w as g) =
  (run THEN
   (fun (asl,w as g) ->
      match sca_pc_value g with
        Var("returnaddress",_) -> fret g
      | _ -> (S2N_SCA_BR_TAC THEN S2N_SCA_PATHS_TAC run fret) g)) g;;

(* instantiate the quantified assumptions at the index term it *)
let sca_has_const name tm = can (find_term (fun t -> is_const t &&
  fst(dest_const t) = name)) tm;;
let sca_inst_tac it =
  W(fun (asl,w) ->
    let lt = snd(find (fun (_,th) -> concl th = mk_binop `(<):num->num->bool`
      it `val (ncs:int16)`) asl) in
    let data = snd(find (fun (_,th) -> is_comb(concl th) && sca_has_const
      "s2n_sca_data_gcc13_O2" (concl th) && not(is_forall(concl th)) &&
      not(is_conj(concl th))) asl) in
    let dth = CONJUNCT1(REWRITE_RULE[s2n_sca_data_gcc13_O2] data) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC it dth) lt)) THEN
    MAP_EVERY (fun (_,th) ->
      let c = concl th in
      if is_forall c && (sca_has_const "contained" c || sca_has_const
        "s2n_kex_supported_callback_contract_gcc13_O2" c) &&
         not(sca_has_const "ensures" c) &&
         (try lhand(snd(dest_forall c)) = mk_binop `(<):num->num->bool`
           (bndvar(rand c)) `val (ncs:int16)` with Failure _ -> false)
      then MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC it th) lt)) else ALL_TAC)
        asl);;

let sca_rd kindidx ep eb k =
  let lem = el kindidx (CONJUNCTS S2N_SCA_READ_WORDS) in
  let lem0 = el kindidx (CONJUNCTS S2N_SCA_READ_WORDS0) in
  if k = 0 then
    MP_TAC(SPECL [`104`; ep; `s0:armstate`; eb] lem0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; DISCH_TAC]
  else
    MP_TAC(SPECL [ep; `104`; eb; mk_small_numeral k; `s0:armstate`] lem) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; DISCH_TAC];;

let sca_cand_tac it =
  sca_inst_tac it THEN
  ABBREV_TAC `ep = s2n_sca_eff_gcc13_O2 av cs csv i` THEN
  ABBREV_TAC `eb = s2n_sca_effv_gcc13_O2 av csv svv i` THEN
  ABBREV_TAC `kx = s2n_sca_kex_gcc13_O2 eb` THEN
  ABBREV_TAC `ra = s2n_sca_ra_gcc13_O2 eb` THEN
  sca_rd 0 `ep:int64` `eb:num` 0 THEN sca_rd 0 `ep:int64` `eb:num` 100 THEN
  sca_rd 1 `ep:int64` `eb:num` 40 THEN sca_rd 1 `ep:int64` `eb:num` 96 THEN
  sca_rd 2 `ep:int64` `eb:num` 48 THEN sca_rd 2 `ep:int64` `eb:num` 32;;

(* nonoverlapping facts of a region contained in the library data with the   *)
(* regions that the function writes                                          *)
let sca_apart_one reg other =
  SUBGOAL_THEN (sca_mk_nov reg other) ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word (pc + 1016080):int64,205832)` THEN ASM_REWRITE_TAC[];
    ALL_TAC];;
let sca_apart reg =
  MAP_EVERY (sca_apart_one reg)
   [`(word_sub stackpointer (word 704):int64,704)`; `(tlsb:int64,36)`;
    `(conn:int64,4280)`; `(sec:int64,8)`];;

let sca_lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;
let sca_vfa k =
  S2N_SUBROUTINE_SIM_TAC (sca_lth, sca_ex,
    S2N_IS_CIPHER_SUITE_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `ep:int64`; `word(s2n_sca_field_gcc13_O2 eb 40 4):int32`;
    `ex:byte`; `wcf:byte`; `em:num->int64`; `wm:num->int64`;
    `config:int64`; `dc:num->int64`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let sca_norm_cand_tac =
  W(fun (asl,w) ->
    let kxth = REWRITE_RULE[s2n_sca_kex_gcc13_O2]
      (snd(find (fun (_,th) -> let c = concl th in is_eq c && rand c =
        `kx:int64` && lhand c = `s2n_sca_kex_gcc13_O2 eb`) asl)) in
    let rath = REWRITE_RULE[s2n_sca_ra_gcc13_O2]
      (snd(find (fun (_,th) -> let c = concl th in is_eq c && rand c =
        `ra:int64` && lhand c = `s2n_sca_ra_gcc13_O2 eb`) asl)) in
    RULE_ASSUM_TAC(REWRITE_RULE[kxth; rath]));;

let sca_ks k =
  S2N_SUBROUTINE_SIM_TAC (sca_lth, sca_ex,
    S2N_KEX_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`ep:int64`; `conn:int64`; `read X2 s`; `kx:int64`; `(fs:num->int64) i`;
    `eb:num`; `c1:num`; `c2:num`; `xa:int64`; `xl:num`; `xv:num`;
    `(r:num->int32) i`; `(b:num->byte) i`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] k;;
let sca_cfg k =
  S2N_SUBROUTINE_SIM_TAC (sca_lth, sca_ex,
    S2N_CONFIGURE_KEX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`ep:int64`; `conn:int64`; `kx:int64`; `(fc:num->int64) i`;
    `eb:num`; `c1:num`; `c2:num`; `xa:int64`; `xl:num`; `xv:num`;
    `(cr:num->int32) i`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* instantiate the quantified assumption of CT s whose body mentions the
   constant cn at it *)
let sca_spec_asm it cn =
  W(fun (asl,w) ->
    let lt = snd(find (fun (_,th) -> let c = concl th in is_binary "<" c &&
      lhand c = it && (rand c = `val (ncs:int16)` || rand c = `val
      (count:int32)` || rand c = `36`)) asl) in
    let th = snd(find (fun (_,th) -> let c = concl th in is_forall c &&
      sca_has_const cn c && can (find_term ((=) `s:armstate`)) c && not(can
      (find_term ((=) `s':armstate`)) c)) asl) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC it th) lt)));;

(* the atom: the goal read X s' = V with the hypothesis read X s = V; the
   frame equality is by fr *)
let sca_atom lemma_tac =
  fun (asl,w) ->
    let l' = lhand w in
    let l = vsubst [`s:armstate`,`s':armstate`] l' in
    let h = snd(find (fun (_,th) -> let c = concl th in is_eq c && lhand c = l)
      asl) in
    (SUBGOAL_THEN (mk_eq(l',l)) (fun eq -> ACCEPT_TAC (TRANS eq h)) THEN
     lemma_tac) (asl,w);;

(* the five nonoverlapping facts of a region contained in the data *)
let sca_apart5 a n =
  MP_TAC(SPECL [a; n; `word (pc + 1016080):int64`; `205832`]
    S2N_SCA_DATA_APART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC];;

(* the equality of the reads at s' and s from the frame *)
let sca_fr64 = MATCH_MP_TAC S2N_SCA_FR64 THEN USE_THEN "fr" (fun th ->
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] th)) THEN ASM_REWRITE_TAC[];;
let sca_frb = USE_THEN "fr" (fun th -> MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] th))
  THEN ASM_REWRITE_TAC[];;
let sca_frbl = MATCH_MP_TAC S2N_SCA_FRBL THEN USE_THEN "fr" (fun th ->
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] th)) THEN ASM_REWRITE_TAC[];;

let sca_pres_cand_tac =
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  sca_spec_asm `i:num` "s2n_sca_effv_gcc13_O2" THEN
  W(fun (asl,w) ->
    let lt = snd(find (fun (_,th) -> concl th = `i < val (ncs:int16)`) asl) in
    let cth = snd(find (fun (_,th) -> let c = concl th in is_forall c &&
      sca_has_const "contained" c && sca_has_const "s2n_sca_effv_gcc13_O2" c)
      asl) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC `i:num` cth) lt))) THEN
  ABBREV_TAC `ep = s2n_sca_eff_gcc13_O2 av cs csv i` THEN
  ABBREV_TAC `eb = s2n_sca_effv_gcc13_O2 av csv svv i` THEN
  ABBREV_TAC `kx = s2n_sca_kex_gcc13_O2 eb` THEN
  ABBREV_TAC `ra = s2n_sca_ra_gcc13_O2 eb` THEN
  (* the contained suites array entry *)
  SUBGOAL_THEN `contained (word_add suites (word (8 * i)),8) (word (pc +
    1016080):int64,205832)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_ARR_CONT THEN EXISTS_TAC `val (ncs:int16)` THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [sca_apart5 `word_add suites (word (8 * i)):int64` `8` THEN sca_atom
     sca_fr64;
    sca_apart5 `(cs:num->int64) i` `104` THEN sca_atom sca_frb;
    sca_apart5 `ep:int64` `104` THEN sca_atom sca_frb;
    DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) =
      `~(kx:int64 = word 0)` then MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th
      (ASSUME `~(kx:int64 = word 0)`))) else NO_TAC)) THEN
    MP_TAC(SPECL [`kx:int64`; `word (pc + 1016080):int64`; `205832`]
      S2N_SCA_KX_CONT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THENL
     [sca_apart5 `word_add kx (word 24):int64` `8` THEN sca_atom sca_fr64;
      sca_apart5 `word_add kx (word 32):int64` `8` THEN sca_atom sca_fr64];
    DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) =
      `~(ra:int64 = word 0)` then MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th
      (ASSUME `~(ra:int64 = word 0)`))) else NO_TAC)) THEN
    sca_apart5 `ra:int64` `8` THEN sca_atom sca_fr64];;

let sca_pres_tbl_tac =
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  sca_spec_asm `i:num` "s2n_all_cipher_suites_gcc13_O2" THEN
  MP_TAC(SPEC `i:num` S2N_SCA_TBL_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `contained (word (pc + 1067312 + 8 * i):int64,8) (word (pc +
    1016080):int64,205832)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_NUM_CONT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `contained (word (pc + SND(EL i s2n_all_cipher_suites_gcc13_O2)
    + 24):int64,2) (word (pc + 1016080):int64,205832)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_NUM_CONT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `contained (word (pc + SND(EL i s2n_all_cipher_suites_gcc13_O2)
    + 48):int64,8) (word (pc + 1016080):int64,205832)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_NUM_CONT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [sca_apart5 `word (pc + 1067312 + 8 * i):int64` `8` THEN sca_atom sca_fr64;
    sca_apart5 `word (pc + SND(EL i s2n_all_cipher_suites_gcc13_O2) +
      24):int64` `2` THEN sca_atom sca_frbl;
    sca_apart5 `word (pc + SND(EL i s2n_all_cipher_suites_gcc13_O2) +
      48):int64` `8` THEN sca_atom sca_fr64;
    DISCH_TAC THEN
    SUBGOAL_THEN `contained (rafn (i:num):int64,8) (word (pc +
      1016080):int64,205832)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_forall(concl th) && sca_has_const
       "contained" (concl th) && can (find_term ((=) `rafn:num->int64`)) (concl
       th) && not(can (find_term ((=) `csv:num->num`)) (concl th)) then
       MP_TAC(SPEC `i:num` th) else NO_TAC) THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) = `~(rafn
      (i:num):int64 = word 0)` then MP_TAC(MP th (ASSUME `~(rafn (i:num):int64
      = word 0)`)) else NO_TAC) THEN
    DISCH_TAC THEN sca_apart5 `rafn (i:num):int64` `8` THEN sca_atom
      sca_fr64];;

let sca_pres_wire_tac =
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  sca_spec_asm `k:num` "tls_u16" THEN
  SUBGOAL_THEN `~(count:int32 = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `k < val
     (count:int32)`)) THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(wire:int64 = word 0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `~(count:int32 = word 0)
     ==> ~(wire:int64 = word 0)`)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) =
    `~(wire:int64 = word 0)` then MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th
    (ASSUME `~(wire:int64 = word 0)`))) else NO_TAC)) THEN
  MP_TAC(SPECL [`wire:int64`; `count:int32`; `len:int32`; `k:num`]
    S2N_SCA_WIRE_APART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC] THEN
  sca_atom sca_frbl;;

let sca_fr16 = MATCH_MP_TAC S2N_SCA_FR16 THEN USE_THEN "fr" (fun th ->
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] th)) THEN ASM_REWRITE_TAC[];;
let sca_fr32 = MATCH_MP_TAC S2N_SCA_FR32 THEN USE_THEN "fr" (fun th ->
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] th)) THEN ASM_REWRITE_TAC[];;

let sca_pres_cp1_tac =
  MP_TAC(SPECL [`cp:int64`; `word (pc + 1016080):int64`; `205832`]
    S2N_SCA_CP_CONT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] THEN
  sca_apart5 `cp:int64` `2` THEN sca_atom sca_fr16;;
let sca_pres_cp2_tac =
  MP_TAC(SPECL [`cp:int64`; `word (pc + 1016080):int64`; `205832`]
    S2N_SCA_CP_CONT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] THEN
  sca_apart5 `word_add cp (word 8):int64` `8` THEN sca_atom sca_fr64;;
let sca_pres_psk_tac =
  DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) =
    `~(psk:int64 = word 0)` then MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th (ASSUME
    `~(psk:int64 = word 0)`))) else NO_TAC)) THEN
  SUBGOAL_THEN (sca_nov5 `(word_add psk (word 56):int64,4)`) ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  sca_atom sca_fr32;;

let sca_pres_proof_tac =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_sca_data_gcc13_O2; s2n_sca_wire_gcc13_O2;
              s2n_sca_cpsk_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [sca_pres_cand_tac; sca_pres_tbl_tac;
    sca_pres_wire_tac;
    sca_pres_cp1_tac; sca_pres_cp2_tac; sca_pres_psk_tac];;

(* CT at the current state, from CT at s0 and the frame so far; the facts   *)
(* of the cipher preferences and the PSK are also added unfolded             *)
let S2N_SCA_CT_NOW_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (sca_ct_tm s)
      (fun th -> MAP_EVERY ASSUME_TAC
                   (CONJUNCTS(REWRITE_RULE[s2n_sca_cpsk_gcc13_O2] th))) THENL
     [USE_THEN "pres" (fun th -> MP_TAC(SPECL [`s0:armstate`; s] th)) THEN
      ANTS_TAC THENL [S2N_MONOTONE_MAYCHANGE_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "ct0" ACCEPT_TAC;
      ALL_TAC]);;

(* the facts of CT at s0, kept as one assumption (of predicates, which the   *)
(* simulation leaves alone)                                                  *)
let sca_ct0_tac =
  SUBGOAL_THEN (sca_ct_tm `s0:armstate`) (LABEL_TAC "ct0") THENL
   [REWRITE_TAC[s2n_sca_cpsk_gcc13_O2] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let sca_run0 = S2N_SCA_RUN_TAC (sca_ex,sca_subs0,[]);;

let sca_hi_inst = MP (SPECL [`i:num`; `ncs:int16`] S2N_SCA_HI_LEMMA) (ASSUME `i
  + 1 <= val (ncs:int16)`);;
let sca_fret_H = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
             REWRITE_TAC[s2n_sca_loop_gcc13_O2; s2n_sca_final_gcc13_O2; FST;
               SND; ARITH_EQ] THEN
             ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE);;
let sca_thb_tac =
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC sca_ex (1--4) THEN S2N_PC_TAC [sca_hi_inst] THEN
  S2N_SCA_PATHS_TAC sca_run0 sca_fret_H;;

let sca_subs1 = sca_subs0 @
  [layout "s2n_is_cipher_suite_valid_for_auth", sca_vfa;
   layout "s2n_kex_supported", sca_ks;
   layout "s2n_configure_kex", sca_cfg];;

(* ------------------------------------------------------------------------- *)
(* More lemmas (words, IANA values, tables, bounds).                         *)
(* ------------------------------------------------------------------------- *)
let S2N_SCA_FIELD_LT = prove
 (`!N k sz. s2n_sca_field_gcc13_O2 N k sz < 2 EXP (8 * sz)`,
  REWRITE_TAC[s2n_sca_field_gcc13_O2; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

let S2N_SCA_VAL_FIELD = CONJ
 (prove(`!N k. val (word (s2n_sca_field_gcc13_O2 N k 1):byte) =
               s2n_sca_field_gcc13_O2 N k 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `1`] S2N_SCA_FIELD_LT) THEN
  CONV_TAC NUM_REDUCE_CONV))
 (prove(`!N k. val (word (s2n_sca_field_gcc13_O2 N k 4):int32) =
               s2n_sca_field_gcc13_O2 N k 4`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `4`] S2N_SCA_FIELD_LT) THEN
  CONV_TAC NUM_REDUCE_CONV));;

let S2N_SCA_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_SCA_ZX_CONV =
  SIMP_CONV[S2N_SCA_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8; DIMINDEX_32;
            DIMINDEX_64; ARITH];;

let S2N_SCA_VAL_ZX = prove
 (`!b:byte. val(word_zx b:int32) = val b /\ val(word_zx b:int64) = val b`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_SCA_SUB_EQ0 = prove
 (`!x y:N word. word_sub x y = word 0 <=> x = y`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_RULE);;

let S2N_SCA_COND_NOT = prove
 (`!p (a:A) b. (if ~p then a else b) = (if p then b else a)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `p:bool` THEN ASM_REWRITE_TAC[]);;

let S2N_SCA_FINAL_PAIR = prove
 (`!c p sec tlsb s. s2n_sca_final_gcc13_O2 (c,p) sec tlsb s <=>
     (if c = 0 then
        read X0 s = word 0 /\ read (memory :> bytes64 sec) s = p
      else if c = 1 then
        read X0 s = word 0xffffffff /\
        read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
        word S2N_ERR_NULL
      else if c = 2 then read X0 s = word 0xffffffff
      else
        read X0 s = word 0xffffffff /\
        read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
        word S2N_ERR_CIPHER_NOT_SUPPORTED)`,
  REWRITE_TAC[s2n_sca_final_gcc13_O2; FST; SND]);;

(* addresses in the data of the library are not NULL *)
let S2N_SCA_DATA_NONNULL = prove
 (`!(x:int64) n pc. contained (x,n) (word (pc + 1016080):int64,205832) /\
                    pc + 1016080 + 205832 <= 2 EXP 64 /\ 0 < n
                    ==> ~(x = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `0`) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[WORD_ADD_0; GSYM WORD_ADD] THEN
  REWRITE_TAC[WORD_EQ; CONG; DIMINDEX_64] THEN
  SUBGOAL_THEN `((pc + 1016080) + j) MOD (2 EXP 64) = (pc + 1016080) + j`
   SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_0; ARITH_EQ] THEN ASM_ARITH_TAC);;

(* the two bytes of an IANA value determine it *)
let S2N_SCA_TLS_U16_INJ = prove
 (`!a b:int16. tls_u16 a = tls_u16 b <=> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_u16] THEN
  MP_TAC(ISPEC `a:int16` VAL_BOUND) THEN MP_TAC(ISPEC `b:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`2`; `val (a:int16)`; `val (b:int16)`] TLS_UINT_EQ) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VAL_EQ]);;

let S2N_SCA_ZX_EQ30 = prove
 (`!av:byte. (word_zx av:int32 = word 30) <=> av = word 30`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; S2N_SCA_VAL_ZX; VAL_WORD; DIMINDEX_32;
              DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the pointers of the scan loop over the entries of the client's list *)
let S2N_SCA_PTR_NONNULL = prove
 (`!(w:int64) off. ~(w = word 0) /\ val w + off < 2 EXP 64
     ==> ~(word_add w (word off) = word 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `off MOD (2 EXP 64) = off` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val (w:int64) + off) MOD (2 EXP 64) = val w + off`
   SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg (concl th))) THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC);;

let S2N_SCA_PTR_STEP = prove
 (`!(w:int64) (len:int32) k.
     word_add (word_add w (word (val len - 2 + k * val len))) (word_zx len) =
     word_add w (word (val len - 2 + (k + 1) * val len))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[word_zx; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]
    THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_SCA_PTR_INIT = prove
 (`!(w:int64) (len:int32). 2 <= val len
     ==> word_add w (word_zx (word_sub len (word 2):int32):int64) =
         word_add w (word (val len - 2 + 0 * val len))`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]);;

(* the count of the loop as a 64-bit word *)
let S2N_SCA_WORD_EQ_CNT = prove
 (`!k (count:int32). k < 2 EXP 32
     ==> ((word k:int64 = word_zx count) <=> k = val count)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD;
    DIMINDEX_64] THEN
  MP_TAC(ISPEC `count:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `k MOD (2 EXP 64) = k /\ val (count:int32) MOD (2 EXP 64) = val
    count`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let S2N_SCA_ENTRY_BOUND = prove
 (`!k count len w. k < count /\ 2 <= len /\ w + (count + 1) * len <= 2 EXP 64
     ==> w + (len - 2 + k * len) < 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(k + 1) * len <= count * len` MP_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC);;

let S2N_SCA_SUCC_EQ_CNT = prove
 (`!k (count:int32). k + 1 < 2 EXP 32
     ==> ((word_add (word k) (word 1):int64 = word_zx count) <=>
          k + 1 = val count)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  MATCH_MP_TAC S2N_SCA_WORD_EQ_CNT THEN ASM_REWRITE_TAC[]);;

let S2N_SCA_IANA_NONNULL = prove
 (`!(c:int64) pc. contained (c,104) (word (pc + 1016080):int64,205832) /\
                  pc + 1016080 + 205832 <= 2 EXP 64
                  ==> ~(word_add c (word 24) = word 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`word_add c (word 24):int64`; `8`; `pc:num`]
         S2N_SCA_DATA_NONNULL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_TRANS THEN EXISTS_TAC `c:int64` THEN
      EXISTS_TAC `104` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_SCA_CONT_SUB THEN ARITH_TAC;
      ARITH_TAC];
    REWRITE_TAC[]]);;

let S2N_SCA_NOT_LISTED = prove
 (`!(e:num->int16) k n t.
     (!j. j < k ==> ~(e j = t)) /\ ~(t = e k) /\ n <= k + 1
     ==> ~(s2n_sca_listed_gcc13_O2 e n t)`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REWRITE_TAC[s2n_sca_listed_gcc13_O2; NOT_EXISTS_THM] THEN
  X_GEN_TAC `j:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_CASES_TAC `j < k` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th -> is_forall(concl th)
     && not(is_neg(concl th)))) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `j:num = k` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_eq(rand(concl th)))) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_SCA_NOT_IN_STEP = prove
 (`!(e:num->int16) k t.
     (!j. j < k ==> ~(e j = t)) /\ ~(t = e k)
     ==> (!j. j < k + 1 ==> ~(e j = t))`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN GEN_TAC THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `j < k` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th -> is_forall(concl
     th))) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `j:num = k` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_eq(rand(concl th)))) THEN
    MESON_TAC[]]);;

let S2N_SCA_LISTED_AT = prove
 (`!(e:num->int16) k n t. k < n /\ t = e k ==> s2n_sca_listed_gcc13_O2 e n t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_sca_listed_gcc13_O2] THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]);;

let S2N_SCA_SHL3 = prove
 (`!i. i < 65536 ==> word_shl (word i:int64) 3 = word (8 * i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_shl; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD (2 EXP 64) = i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  AP_TERM_TAC THEN ARITH_TAC);;

let S2N_SCA_NOT_LISTED0 = prove
 (`!(e:num->int16) t. ~(s2n_sca_listed_gcc13_O2 e 0 t)`,
  REWRITE_TAC[s2n_sca_listed_gcc13_O2; NOT_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN ARITH_TAC);;

let S2N_SCA_VAL_WORD_I64 = prove
 (`!i. i < 65536 ==> val (word i:int64) = i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let S2N_SCA_VAL_ZX16 = prove
 (`!x:int16. val(word_zx x:int32) = val x /\ val(word_zx x:int64) = val x`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_SCA_ZX_EQ0_16 = prove
 (`!x:int16. (word_zx x:int64 = word 0) <=> x = word 0`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; S2N_SCA_VAL_ZX16; VAL_WORD_0]);;

let S2N_SCA_ZX_EQ0_16_32 = prove
 (`!x:int16. (word_zx x:int32 = word 0) <=> x = word 0`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; S2N_SCA_VAL_ZX16; VAL_WORD_0]);;

(* the table of the cipher suites of s2n_cipher_suite_from_iana *)
let S2N_SCA_TBL_LENGTH = prove
 (`LENGTH s2n_all_cipher_suites_gcc13_O2 = 36`,
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN CONV_TAC(LAND_CONV
    LENGTH_CONV) THEN REFL_TAC);;

let S2N_SCA_MEM_IDX = prove
 (`!v. MEM v (MAP FST s2n_all_cipher_suites_gcc13_O2)
       ==> ?i. i < 36 /\ FST (EL i s2n_all_cipher_suites_gcc13_O2) = v`,
  GEN_TAC THEN REWRITE_TAC[MEM_EXISTS_EL; LENGTH_MAP; S2N_SCA_TBL_LENGTH] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN EXISTS_TAC `i:num`
    THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[EL_MAP; S2N_SCA_TBL_LENGTH] THEN MESON_TAC[]);;

let S2N_SCA_ASSOC_EL = prove
 (`!i. i < 36
       ==> ASSOC (FST (EL i s2n_all_cipher_suites_gcc13_O2))
                 s2n_all_cipher_suites_gcc13_O2 =
           SND (EL i s2n_all_cipher_suites_gcc13_O2)`,
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2]
    THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[FST; SND; ASSOC] THEN
  CONV_TAC(REDEPTH_CONV(CHANGED_CONV WORD_REDUCE_CONV)) THEN REWRITE_TAC[]);;

let S2N_SCA_KEY_UNIQUE = prove
 (`!i. i < 36 ==> !j. j < 36 ==>
       FST (EL i s2n_all_cipher_suites_gcc13_O2) =
       FST (EL j s2n_all_cipher_suites_gcc13_O2) ==> i = j`,
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[FST; SND] THEN
  CONV_TAC(REDEPTH_CONV(CHANGED_CONV WORD_REDUCE_CONV)) THEN
  CONV_TAC(REDEPTH_CONV(CHANGED_CONV NUM_REDUCE_CONV)) THEN REWRITE_TAC[]);;

let S2N_SCA_BOOST_AT = prove
 (`!pc wire boost rafn cifn i0. i0 < 36
    ==> (s2n_sca_boost_gcc13_O2 pc wire boost
           (FST (EL i0 s2n_all_cipher_suites_gcc13_O2)) rafn cifn <=>
         ~(wire = word 0) /\ bit 0 boost /\ ~(rafn i0 = word 0) /\
         cifn i0 = word (pc + data_s2n_chacha20_poly1305))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_sca_boost_gcc13_O2] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `i0:num = i` ASSUME_TAC THENL
     [MP_TAC(SPEC `i0:num` S2N_SCA_KEY_UNIQUE) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `i0:num` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_SCA_NOT_MEM_NOT_BOOST = prove
 (`!pc wire boost v rafn cifn.
     ~MEM v (MAP FST s2n_all_cipher_suites_gcc13_O2)
     ==> ~s2n_sca_boost_gcc13_O2 pc wire boost v rafn cifn`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun nmem ->
    REWRITE_TAC[s2n_sca_boost_gcc13_O2] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `MEM v (MAP FST s2n_all_cipher_suites_gcc13_O2)`
      (fun mem -> ACCEPT_TAC(MP (NOT_ELIM nmem) mem)) THEN
    REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `EL i s2n_all_cipher_suites_gcc13_O2`
      THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[S2N_SCA_TBL_LENGTH];
      ASM_REWRITE_TAC[]]));;

let S2N_SCA_TBL_PTR_NONNULL = prove
 (`!pc i. i < 36 /\ pc + 1016080 + 205832 <= 2 EXP 64
          ==> ~(word (pc + SND (EL i s2n_all_cipher_suites_gcc13_O2)):int64 =
                word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPEC `i:num` S2N_SCA_TBL_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  SUBGOAL_THEN `(pc + SND (EL i s2n_all_cipher_suites_gcc13_O2)) MOD (2 EXP 64)
    =
                pc + SND (EL i s2n_all_cipher_suites_gcc13_O2)` SUBST1_TAC
                  THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_SCA_LEN_SUB2 = prove
 (`!len:int32. 2 <= val len
     ==> word_sub (word_zx len:int64) (word 2) = word (val len - 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `len:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val (len:int32) MOD (2 EXP 64) = val len /\ 2 MOD (2 EXP 64) =
    2`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
     ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(val (len:int32) - 2) MOD (2 EXP 64) = val len - 2` SUBST1_TAC
    THENL
   [MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
     ALL_TAC] THEN
  REFL_TAC);;

let S2N_SCA_ADDR48 = prove
 (`!a. word_add (word (pc + a):int64) (word 48) = word (pc + a + 48)`,
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]);;

let S2N_SCA_MEM_EL = prove
 (`!i. i < 36
       ==> MEM (FST (EL i s2n_all_cipher_suites_gcc13_O2))
               (MAP FST s2n_all_cipher_suites_gcc13_O2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MEM_MAP] THEN
  EXISTS_TAC `EL i s2n_all_cipher_suites_gcc13_O2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[S2N_SCA_TBL_LENGTH]; REFL_TAC]);;

let S2N_SCA_CP16_CONT = prove
 (`!(cp:int64) (d:int64) dn.
     contained (cp,24) (d,dn) ==> contained (word_add cp (word 16),1) (d,dn)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_TRANS THEN
  EXISTS_TAC `cp:int64` THEN EXISTS_TAC `24` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`cp:int64`; `16`; `1`; `24`] S2N_SCA_CONT_SUB) THEN
  ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[]]);;

let S2N_SCA_NOT_LISTED_Z = prove
 (`!(e:num->int16) (count:int32) t.
     count = word 0 ==> ~(s2n_sca_listed_gcc13_O2 e (val count) t)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD_0; S2N_SCA_NOT_LISTED0]);;

(* the patterns of the two scans, from the 16-bit stores *)
let S2N_SCA_PAT_FF = prove
 (`!(a:int64) s. read (memory :> bytes16 a) s = word 65280
                 ==> read (memory :> bytelist(a,2)) s = tls_u16 (word 255)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:int64`; `s:armstate`] (CONJUNCT1(CONJUNCT2
    S2N_SCA_VAL_BYTES))) THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun h ->
    REWRITE_TAC[S2N_SCA_TLS_U16; READ_BYTELIST_EQ_BYTES; LENGTH; ARITH;
                num_of_bytelist] THEN
    MP_TAC(REWRITE_RULE[h] th) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_16; DIMINDEX_8] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ARITH_TAC)));;
let S2N_SCA_PAT_56 = prove
 (`!(a:int64) s. read (memory :> bytes16 a) s = word 86
                 ==> read (memory :> bytelist(a,2)) s = tls_u16 (word 22016)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:int64`; `s:armstate`] (CONJUNCT1(CONJUNCT2
    S2N_SCA_VAL_BYTES))) THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun h ->
    REWRITE_TAC[S2N_SCA_TLS_U16; READ_BYTELIST_EQ_BYTES; LENGTH; ARITH;
                num_of_bytelist] THEN
    MP_TAC(REWRITE_RULE[h] th) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_16; DIMINDEX_8] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ARITH_TAC)));;

(* ------------------------------------------------------------------------- *)
(* The tail lemmas, from the end of the code.                                *)
(* ------------------------------------------------------------------------- *)
let sca_tailH_facts = sca_common 323616 @ ["read X22 s = word i"] @
  sca_loop_facts_fl "f2" "l2" @ sca_env_all;;
let sca_tailH_post = sca_post_loop "s2n_sca_loop_gcc13_O2 (val (ncs:int16) - \
  (i + 1)) (i + 1) gg st f2 l2";;
let sca_tailH_fn = sca_tail_stmt ["f2";"l2"] [] sca_tailH_facts
  sca_tailH_post;;
let sca_e70_facts = sca_common 323440 @ ["read X19 s = s2n_sca_eff_gcc13_O2 \
  av cs csv i"; "read X22 s = word i"] @ sca_loop_facts_fl "f" "l" @
  sca_env_all;;
let sca_e70_post = sca_post_loop "s2n_sca_loop_gcc13_O2 (val (ncs:int16) - i) \
  i gg st f l";;
let sca_e70_hyps = ["i < val (ncs:int16)"; "s2n_sca_listed_gcc13_O2 e (val \
  (count:int32)) (s2n_sca_iana_gcc13_O2 (csv i))"; "33 < val (av:byte) <=> 33 \
  < s2n_sca_field_gcc13_O2 (csv i) 100 1"];;
let sca_ssc_tac = FIRST_ASSUM(fun th -> if concl th = `val (ncs:int16) - i =
  SUC(val ncs - (i + 1))` then REWRITE_TAC[th] else NO_TAC);;
let sca_e70_start =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
      [h1;h2;h3;h4] -> ASSUME_TAC h1 THEN ASSUME_TAC h2 THEN ASSUME_TAC h3 THEN
        LABEL_TAC "tailH" h4
    | _ -> failwith "sca_e70_start") THEN
  SUBGOAL_THEN `val (ncs:int16) - i = SUC(val ncs - (i + 1))` ASSUME_TAC THENL
   [MP_TAC(ASSUME `i < val (ncs:int16)`) THEN ARITH_TAC; ALL_TAC] THEN
  sca_ssc_tac;;
let sca_gg_val gv =
  SUBGOAL_THEN (mk_eq(`(gg:num->num#int64#bool) i`,gv)) ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN REWRITE_TAC[s2n_sca_g_gcc13_O2; s2n_sca_cand_gcc13_O2]
     THEN ASM_REWRITE_TAC[]; ALL_TAC];;
let sca_norm_final_asm =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if sca_has_const "s2n_sca_final_gcc13_O2" c && not(is_forall c) &&
       not(sca_has_const "ensures" c)
    then REWRITE_RULE[WORD_SUB_0; VAL_EQ_0; S2N_SCA_COND_NOT] th else th);;
let sca_fin_post =
  sca_norm_final_asm THEN
  REWRITE_TAC[s2n_sca_loop_gcc13_O2] THEN
  ASM_REWRITE_TAC[s2n_sca_loop_gcc13_O2;FST;SND;ARITH_EQ;S2N_SCA_FINAL_PAIR]
    THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;
let sca_final_tac post_tac =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then post_tac
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [post_tac; S2N_MONOTONE_MAYCHANGE_TAC]);;
let sca_leaf_fin gv = sca_gg_val gv THEN sca_final_tac sca_fin_post;;
let sca_bit_tac = [BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
  DIMINDEX_64; ARITH;
                   VAL_EQ_0; S2N_SCA_SUB_EQ0; CARRY_WORD_SUB; S2N_SCA_VAL_ZX;
                   S2N_SCA_VAL_FIELD];;
let sca_callH k = S2N_SCA_CT_NOW_TAC THEN S2N_CALL_TAC "tailH" sca_ex [`read
  (memory :> bytes64 (word_add (word_sub stackpointer (word 176)) (word 120)))
  s`; `read (memory :> bytes64 (word_add (word_sub stackpointer (word 176))
  (word 128))) s`] k;;
let sca_subs2 = sca_subs1 @ [323616, sca_callH];;
let sca_run2 = S2N_SCA_RUN_TAC (sca_ex,sca_subs2,[]);;
let sca_authok_tm = `s2n_valid_for_auth_gcc13_O2 (word (s2n_sca_field_gcc13_O2
  eb 40 4):int32)
     (s2n_compatible_cert_gcc13_O2 ex wcf (em 0) (wm 0) (dc 0))
     (s2n_compatible_cert_gcc13_O2 ex wcf (em 1) (wm 1) (dc 1))
     (s2n_compatible_cert_gcc13_O2 ex wcf (em 2) (wm 2) (dc 2))`;;
let sca_psk_step k = S2N_SCA_CT_NOW_TAC THEN ARM_STEPS_TAC sca_ex [k];;
let sca_e70_init =
  sca_e70_start THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  sca_ct0_tac THEN sca_cand_tac `i:num` THEN sca_norm_cand_tac THEN
  sca_apart `(ep:int64,104)`;;
let sca_avail_tm = `bit 0 (word(s2n_sca_field_gcc13_O2 eb 0 1):byte)`;;
let sca_e70_leaf_avail_false = sca_run2 THEN sca_leaf_fin `(0,word
  0:int64,F)`;;

(* S2N_PC_TAC with the evaluation of word and val of numerals *)
let sca_pc_tac ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct then
        ASSUM_LIST(fun asm ->
          let conv = TRY_CONV S2N_SCA_ZX_CONV THENC REWRITE_CONV (ths @ asm)
            THENC
                     DEPTH_CONV(CHANGED_CONV WORD_REDUCE_CONV ORELSEC
                            CHANGED_CONV NUM_RED_CONV) THENC
                     REWRITE_CONV[] in
          ASSUME_TAC(CONV_RULE(RAND_CONV conv) th))
      else NO_TAC));;

(* handlers of the calls and branches of the candidate body *)
let sca_out_tm = `word_add (word_sub stackpointer (word 176)) (word
  168):int64`;;
let sca_out_nonnull_tac =
  SUBGOAL_THEN `~(word_add (word_sub stackpointer (word 176)) (word 168):int64
    = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_NONNULL THEN EXISTS_TAC `8` THEN
    CONJ_TAC THENL [NONOVERLAPPING_TAC; ARITH_TAC]; ALL_TAC];;

(* the guarded facts of the data at the current state, instantiated at i *)
let sca_inst_now it =
  W(fun (asl,w) ->
    let s = rand w in
    let lt = snd(find (fun (_,th) -> concl th = mk_binop `(<):num->num->bool`
      it `val (ncs:int16)`) asl) in
    let data = snd(find (fun (_,th) -> let c = concl th in is_comb c &&
      sca_has_const "s2n_sca_data_gcc13_O2" c && not(is_forall c) &&
      not(is_conj c) && rand c = s) asl) in
    let dth = CONJUNCT1(REWRITE_RULE[s2n_sca_data_gcc13_O2] data) in
    let abbrevs = map snd (filter (fun (_,th) -> let c = concl th in is_eq c &&
      is_var(rand c) && mem (fst(dest_var(rand c))) ["ep";"eb";"kx";"ra"]) asl)
      in
    MAP_EVERY ASSUME_TAC (map (REWRITE_RULE abbrevs) (filter (fun th ->
      is_imp(concl th)) (CONJUNCTS(MP (SPEC it dth) lt)))));;
(* use the implications whose condition is the assumption c *)
let sca_resolve c =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = c
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th (ASSUME c))) else NO_TAC));;

(* the contract implication of the callee, derived from the case facts *)
let sca_contract_tac cname =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_imp c && sca_has_const cname c && not(is_forall c) &&
      not(sca_has_const "ensures" c)
    then ASSUM_LIST(fun ths -> ASSUME_TAC(MP th (EQT_ELIM(REWRITE_CONV ths
      (lhand c)))))
    else NO_TAC);;

(* the call of s2n_kex_supported (entry handler): the NULL cases of the
   method and of the callback; for the callback the cases of its result *)
let sca_ksH k =
  S2N_SCA_CT_NOW_TAC THEN sca_out_nonnull_tac THEN
  ASM_CASES_TAC `kx:int64 = word 0` THENL
   [sca_ks k;
    sca_inst_now `i:num` THEN sca_resolve `~(kx:int64 = word 0)` THEN
    sca_apart `(word_add kx (word 24):int64,16)` THEN
    ASM_CASES_TAC `(fs:num->int64) i = word 0` THENL
     [sca_ks k;
      sca_contract_tac "s2n_kex_supported_callback_contract_gcc13_O2" THEN
      sca_ks k THEN
      ASM_CASES_TAC `(r:num->int32) i = word 0` THENL
       [sca_resolve `(r:num->int32) i = word 0`; ALL_TAC]]];;

(* the call of s2n_configure_kex (entry handler) *)
let sca_cfgH k =
  S2N_SCA_CT_NOW_TAC THEN sca_inst_now `i:num` THEN
  sca_resolve `~(kx:int64 = word 0)` THEN
  ASM_CASES_TAC `(fc:num->int64) i = word 0` THENL
   [sca_cfg k;
    sca_contract_tac "s2n_kex_configure_callback_contract_gcc13_O2" THEN
    sca_cfg k];;

(* the call of s2n_is_cipher_suite_valid_for_auth: split before the bl *)
let sca_authH k = ASM_CASES_TAC sca_authok_tm THEN ARM_STEPS_TAC sca_ex [k];;

(* the PC of the current state is a conditional *)
let sca_pc_is_cond = fun (asl,w) ->
  let s = rand w in
  let pct = mk_comb(`read PC:armstate->int64`,s) in
  match rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) =
    pct) asl))) with
    Comb(Comb(Comb(Const("COND",_),_),_),_) -> true
  | _ -> false;;

(* a branch instruction: step it, and split on the semantic condition if the
   PC is conditional *)
let sca_brH cond k =
  ARM_STEPS_TAC sca_ex [k] THEN
  W(fun g -> if sca_pc_is_cond g then ASM_CASES_TAC cond THEN sca_pc_tac
    sca_bit_tac else ALL_TAC);;

(* a branch instruction decided by the facts, to be evaluated *)
let sca_evalH k =
  ARM_STEPS_TAC sca_ex [k] THEN
  W(fun g -> if sca_pc_is_cond g then sca_pc_tac sca_bit_tac else ALL_TAC);;

let sca_pskH k =
  S2N_SCA_CT_NOW_TAC THEN sca_resolve `~(psk:int64 = word 0)` THEN
  ARM_STEPS_TAC sca_ex [k];;
let sca_raH k =
  S2N_SCA_CT_NOW_TAC THEN sca_inst_now `i:num` THEN
  sca_resolve `~(ra:int64 = word 0)` THEN ARM_STEPS_TAC sca_ex [k];;

let sca_e70_subs = sca_subs0 @
  [layout "s2n_is_cipher_suite_valid_for_auth", sca_vfa;
   layout "s2n_kex_supported", sca_ksH;
   layout "s2n_configure_kex", sca_cfgH;
   323616, sca_callH;
   323444, sca_brH `bit 0 (word(s2n_sca_field_gcc13_O2 eb 0 1):byte)`;
   323460, sca_authH;
   323488, sca_evalH;
   323496, sca_brH `bit 0 ((b:num->byte) i)`;
   323512, sca_brH `(cr:num->int32) i = word 0`;
   323520, sca_brH `psk:int64 = word 0`;
   323524, sca_pskH;
   323536, sca_brH `word(s2n_sca_field_gcc13_O2 eb 96 4):int32 = hm`;
   323556, sca_brH `val (av:byte) < s2n_sca_field_gcc13_O2 eb 100 1`;
   323564, sca_brH `st:bool`;
   323572, sca_brH `ra:int64 = word 0`;
   323576, sca_raH;
   323592, sca_brH `(ciph:num->int64) i = word(pc +
     data_s2n_chacha20_poly1305)`];;
let sca_run_e70 = S2N_SCA_RUN_TAC (sca_ex,sca_e70_subs,[]);;

let sca_claim_tac claim =
  SUBGOAL_THEN claim ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN REWRITE_TAC[s2n_sca_g_gcc13_O2; s2n_sca_cand_gcc13_O2]
     THEN
    ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC];;
let sca_gg_val gv = sca_claim_tac (mk_eq(`(gg:num->num#int64#bool) i`,gv));;
let sca_leaf_fin gv = sca_gg_val gv THEN sca_final_tac sca_fin_post;;
let sca_leaf_claim claim = sca_claim_tac claim THEN sca_final_tac
  sca_fin_post;;
let sca_leaf_any = FIRST (map sca_leaf_fin
  [`(0,word 0:int64,F)`; `(1,word 0:int64,F)`; `(2,word 0:int64,F)`;
   `(3,ep:int64,F)`; `(4,ep:int64,F)`; `(4,ep:int64,T)`] @
  [sca_leaf_claim `FST ((gg:num->num#int64#bool) i) = 4 /\ FST(SND(gg i)) =
    ep:int64`]);;

(* T_I: from 4ef38, where the suite i is in the list: the version class, the
   sslv3 suite, T_E70 *)
let sca_tailI_facts = sca_common 323384 @ ["read X22 s = word i"; "read X24 s \
  = word (8 * i)"] @ sca_loop_facts_fl "f" "l" @ sca_env_all;;
let sca_tailI_hyps = ["i < val (ncs:int16)"; "s2n_sca_listed_gcc13_O2 e (val \
  (count:int32)) (s2n_sca_iana_gcc13_O2 (csv i))"];;
let sca_tailI_start =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
      [h1;h2;h3] -> ASSUME_TAC h1 THEN ASSUME_TAC h2 THEN LABEL_TAC "tailH" h3
    | _ -> failwith "sca_tailI_start") THEN
  SUBGOAL_THEN `val (ncs:int16) - i = SUC(val ncs - (i + 1))` ASSUME_TAC THENL
   [MP_TAC(ASSUME `i < val (ncs:int16)`) THEN ARITH_TAC; ALL_TAC] THEN
  sca_ssc_tac;;
let sca_tailI_init =
  sca_tailI_start THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  sca_ct0_tac THEN sca_inst_tac `i:num` THEN
  sca_rd 0 `(cs:num->int64) i` `(csv:num->num) i` 100 THEN
  sca_rd 2 `(cs:num->int64) i` `(csv:num->num) i` 88;;

let sca_hi33 = GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) (ISPECL
  [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;
let sca_bit_tac2 = S2N_SCA_ZX_EQ30 :: sca_hi33 :: sca_bit_tac;;
(* the two version class tests: split on both *)
let sca_av30_contra =
  FIRST_X_ASSUM(fun th ->
    if concl th = `33 < val (word 30:byte)` then
      CONTR_TAC(CONV_RULE(DEPTH_CONV(CHANGED_CONV WORD_REDUCE_CONV) THENC
        NUM_REDUCE_CONV) th)
    else NO_TAC);;
let sca_av30_tac =
  FIRST_X_ASSUM(fun th ->
    if concl th = `av:byte = word 30` then
      (SUBST_ALL_TAC th THEN sca_av30_contra) ORELSE ASSUME_TAC(EQT_INTRO th)
    else NO_TAC);;
let sca_vclH k =
  ARM_STEPS_TAC sca_ex [k] THEN
  ASM_CASES_TAC `33 < val (av:byte)` THEN
  ASM_CASES_TAC `33 < s2n_sca_field_gcc13_O2 ((csv:num->num) i) 100 1` THEN
  sca_pc_tac sca_bit_tac2;;
let sca_eff_tac = W(fun (asl,w) ->
  let s = rand w in
  let x19 = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl
    th) = mk_comb(`read X19:armstate->int64`,s)) asl))) in
  SUBGOAL_THEN (mk_eq(`s2n_sca_eff_gcc13_O2 av cs csv i`,x19)) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_sca_eff_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
     ALL_TAC]);;
let sca_callE70 k = S2N_SCA_CT_NOW_TAC THEN sca_eff_tac THEN S2N_CALL_TAC
  "tailE70" sca_ex [`i:num`; `read (memory :> bytes64 (word_add (word_sub
  stackpointer (word 176)) (word 120))) s`; `read (memory :> bytes64 (word_add
  (word_sub stackpointer (word 176)) (word 128))) s`; `fl2:int32`] k;;
let sca_tailI_subs = sca_subs0 @
  [323424, sca_vclH;
   323432, (fun k -> ARM_STEPS_TAC sca_ex [k] THEN W(fun g -> if sca_pc_is_cond
     g then ASM_CASES_TAC `av:byte = word 30` THEN sca_pc_tac sca_bit_tac2 THEN
     TRY sca_av30_tac else ALL_TAC));
   323440, sca_callE70;
   323616, sca_callH];;
let sca_run_tailI = S2N_SCA_RUN_TAC (sca_ex,sca_tailI_subs,[]);;

let sca_fin_pass = ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC
  WORD_RULE);;
let sca_leaf_pass = sca_final_tac sca_fin_pass THEN NO_TAC;;
let sca_leaf_i = FIRST [sca_leaf_pass; sca_leaf_any];;

(* S_c: the scan of the list of the client for the IANA value of the suite i *)
let sca_scan_facts =
  sca_common 323360 @
  ["read X22 s = word i"; "read X24 s = word (8 * i)";
   "read X19 s = word_add ((cs:num->int64) i) (word 24)";
   "read X25 s = word_add wire (word (val len - 2 + k * val len))";
   "read X28 s = word k"] @ sca_loop_facts_fl "f" "l" @ sca_env_all;;
let sca_scan_hyps =
  ["i < val (ncs:int16)"; "k + m + 1 = val (count:int32)";
   "!j. j < k ==> ~((e:num->int16) j = s2n_sca_iana_gcc13_O2 (csv i))"];;

(* the hypotheses, and what follows from them by arithmetic only *)
let sca_scan_hyp_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
    [h1;h2;h3;h4] ->
      ASSUME_TAC h1 THEN ASSUME_TAC h2 THEN ASSUME_TAC h3 THEN
      LABEL_TAC "tailH" h4 THEN
      SUBGOAL_THEN `k < val (count:int32)` ASSUME_TAC THENL
       [MP_TAC h2 THEN ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPEC `count:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `val (ncs:int16) - i = SUC(val ncs - (i + 1))` ASSUME_TAC
        THENL
       [MP_TAC h1 THEN ARITH_TAC; ALL_TAC] THEN
      sca_ssc_tac
  | _ -> failwith "sca_scan_hyp_tac");;

(* before the simulation: the list and the entry pointer are not NULL *)
let sca_scan_pre =
  SUBGOAL_THEN `~(count:int32 = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `k < val
      (count:int32)`)) THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(wire:int64 = word 0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `~(count:int32 = word 0)
     ==> ~(wire:int64 = word 0)`)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  sca_resolve `~(wire:int64 = word 0)` THEN
  SUBGOAL_THEN `~(word_add wire (word (val (len:int32) - 2 + k * val
    len)):int64 = word 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:num`; `val (count:int32)`; `val (len:int32)`; `val
     (wire:int64)`] S2N_SCA_ENTRY_BOUND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC S2N_SCA_PTR_NONNULL THEN ASM_REWRITE_TAC[];
      ALL_TAC];;

(* the instance of the facts of the list at the entry k *)
let sca_wire_inst kt =
  W(fun (asl,w) ->
    let s = rand w in
    let th = snd(find (fun (_,th) -> let c = concl th in is_comb c &&
      sca_has_const "s2n_sca_wire_gcc13_O2" c && not(is_forall c) &&
      not(is_conj c) && rand c = s) asl) in
    let lt = snd(find (fun (_,th) -> concl th = mk_binop `(<):num->num->bool`
      kt `val (count:int32)`) asl) in
    ASSUME_TAC(MP (SPEC kt (REWRITE_RULE[s2n_sca_wire_gcc13_O2] th)) lt));;

let sca_scan_init =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN sca_ct0_tac THEN
  sca_inst_tac `i:num` THEN
  MP_TAC(SPECL [`(cs:num->int64) i`; `104`; `(csv:num->num) i`; `s0:armstate`]
    S2N_SCA_READ_IANA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; DISCH_TAC] THEN
  MP_TAC(SPECL [`(cs:num->int64) i`; `pc:num`] S2N_SCA_IANA_NONNULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  sca_wire_inst `k:num`;;

let sca_iana_tm = `s2n_sca_iana_gcc13_O2 ((csv:num->num) i)`;;
let sca_stateq k = mk_var("s"^string_of_int k,`:armstate`);;

(* the call of s2n_constant_time_equals(iana pointer, entry pointer, 2) *)
let sca_cteH k =
  let s = sca_stateq (k - 1) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`] `read W2 s = word 2:int32`) ASSUME_TAC
    THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `val (word 2:int32) = 2` ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (sca_lth, sca_ex,
    S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `read X1 s`; `word 2:int32`;
    `tls_u16 (s2n_sca_iana_gcc13_O2 ((csv:num->num) i))`;
    `tls_u16 ((e:num->int16) k)`; `pc:num`; `read X30 s`] k THEN
  FIRST_X_ASSUM(fun th -> if concl th = `val (word 2:int32) = 2` then ALL_TAC
    else NO_TAC);;

let sca_h2_arith = FIRST_ASSUM(fun th ->
  if is_eq(concl th) && rand(concl th) = `val (count:int32)` then MP_TAC th
    else NO_TAC) THEN ARITH_TAC;;
let sca_cnt_eq_tac eq =
  SUBGOAL_THEN eq (fun th -> ASSUME_TAC(if is_neg(concl th) then th else
    EQT_INTRO th)) THENL
   [MP_TAC(SPECL [`k:num`; `count:int32`] S2N_SCA_SUCC_EQ_CNT) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `val
       (count:int32)` then MP_TAC th else NO_TAC) THEN
      FIRST_ASSUM(fun th -> if concl th = `val (count:int32) < 2 EXP 32` then
        MP_TAC th else NO_TAC) THEN
      ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN sca_h2_arith; ALL_TAC];;

(* the facts of the entry k that is not in the list, in the base case (the
   last entry) *)
let sca_neg_base =
  MP_TAC(SPECL [`e:num->int16`; `k:num`; `val (count:int32)`; sca_iana_tm]
    S2N_SCA_NOT_LISTED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN sca_h2_arith; DISCH_TAC] THEN
  sca_cnt_eq_tac `word_add (word k) (word 1):int64 = word_zx (count:int32)`;;

(* and in the step case *)
let sca_neg_step =
  MP_TAC(SPECL [`e:num->int16`; `k:num`; sca_iana_tm] S2N_SCA_NOT_IN_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  sca_cnt_eq_tac `~(word_add (word k) (word 1):int64 = word_zx
    (count:int32))`;;

let sca_tbzH neg_tac k =
  ARM_STEPS_TAC sca_ex [k] THEN
  ASM_CASES_TAC `s2n_sca_iana_gcc13_O2 ((csv:num->num) i) = (e:num->int16) k`
    THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `s2n_sca_iana_gcc13_O2
     ((csv:num->num) i) = (e:num->int16) k` then ASSUME_TAC(EQT_INTRO th) else
     NO_TAC) THEN
    sca_pc_tac (S2N_SCA_TLS_U16_INJ :: sca_bit_tac2);
    sca_pc_tac (S2N_SCA_TLS_U16_INJ :: sca_bit_tac2) THEN neg_tac];;

(* the suite i is in the list: T_I *)
let sca_callI k =
  S2N_SCA_CT_NOW_TAC THEN
  SUBGOAL_THEN `s2n_sca_listed_gcc13_O2 (e:num->int16) (val (count:int32))
    (s2n_sca_iana_gcc13_O2 ((csv:num->num) i))` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_LISTED_AT THEN EXISTS_TAC `k:num` THEN
    CONJ_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_CALL_TAC "tailI" sca_ex [`i:num`; `read (memory :> bytes64 (word_add
    (word_sub stackpointer (word 176)) (word 120))) s`; `read (memory :>
    bytes64 (word_add (word_sub stackpointer (word 176)) (word 128))) s`;
    `fl2:int32`] k;;

(* the end of the scan (base case): the loop exit, then T_H *)
let sca_leH k = ARM_STEPS_TAC sca_ex [k] THEN sca_pc_tac sca_bit_tac2;;

let sca_scan_subs_base =
  sca_subs0 @ [layout "s2n_constant_time_equals", sca_cteH;
   323380, sca_tbzH sca_neg_base;
   323356, sca_leH;
   323384, sca_callI;
   323616, sca_callH];;
let sca_run_scan_base = S2N_SCA_RUN_TAC (sca_ex,sca_scan_subs_base,[]);;

(* the step case: the next entry, by the induction hypothesis *)
let sca_norm_reg regtm rules =
  W(fun (asl,w) ->
    let s = rand w in
    let l = mk_comb(regtm,s) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
      asl) in
    UNDISCH_THEN (concl th) (fun th -> ASSUME_TAC(REWRITE_RULE rules th)));;

let sca_callScan k =
  S2N_SCA_CT_NOW_TAC THEN
  sca_norm_reg `read X25:armstate->int64` [S2N_SCA_PTR_STEP] THEN
  sca_norm_reg `read X28:armstate->int64` [GSYM WORD_ADD] THEN
  SUBGOAL_THEN `(k + 1) + m + 1 = val (count:int32)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `val
     (count:int32)` && can (find_term ((=) `SUC`)) (concl th) then MP_TAC th
     else NO_TAC) THEN ARITH_TAC; ALL_TAC] THEN
  S2N_CALL_TAC "scan" sca_ex [`k + 1`; `i:num`; `read (memory :> bytes64
    (word_add (word_sub stackpointer (word 176)) (word 120))) s`; `read (memory
    :> bytes64 (word_add (word_sub stackpointer (word 176)) (word 128))) s`;
    `fl2:int32`] k;;

let sca_scan_subs_step =
  sca_subs0 @ [layout "s2n_constant_time_equals", sca_cteH;
   323380, sca_tbzH sca_neg_step;
   323356, sca_leH;
   323384, sca_callI;
   323360, sca_callScan];;
let sca_run_scan_step = S2N_SCA_RUN_TAC (sca_ex,sca_scan_subs_step,[]);;
let sca_label_ih = FIRST_X_ASSUM(fun th -> if is_forall(concl th) && can
  (find_term ((=) `m:num`)) (concl th) && sca_has_const "ensures" (concl th)
  then LABEL_TAC "scan" th else NO_TAC);;

(* T_G: the head of the loop, at 4eef0 *)
let sca_tailG_facts = sca_common 323312 @ ["read X22 s = word i"] @
  sca_loop_facts_fl "f" "l" @ sca_env_all;;
let sca_tailG_hyps = ["i < val (ncs:int16)"];;
let sca_tailG_start =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
    [h1;h2] ->
      ASSUME_TAC h1 THEN LABEL_TAC "tailH" h2 THEN
      MP_TAC(ISPEC `ncs:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `i < 65536` ASSUME_TAC THENL
       [MP_TAC h1 THEN POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `val (ncs:int16) - i = SUC(val ncs - (i + 1))` ASSUME_TAC
        THENL
       [MP_TAC h1 THEN ARITH_TAC; ALL_TAC] THEN
      sca_ssc_tac
  | _ -> failwith "sca_tailG_start");;
let sca_tailG_init =
  sca_tailG_start THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  sca_ct0_tac THEN sca_inst_tac `i:num`;;

let sca_shl_i = MP (SPEC `i:num` S2N_SCA_SHL3) (ASSUME `i < 65536`);;
let sca_valw_i = MP (SPEC `i:num` S2N_SCA_VAL_WORD_I64) (ASSUME `i < 65536`);;
let sca_shl_fact =
  SUBGOAL_THEN `read (memory :> bytes64 (word_add suites (word (8 * val (word
    i:int64))))) s0 = (cs:num->int64) i` ASSUME_TAC THENL
   [REWRITE_TAC[sca_valw_i] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let sca_h_ptr_init = MP (SPECL [`wire:int64`; `len:int32`] S2N_SCA_PTR_INIT)
  (ASSUME `2 <= val (len:int32)`);;
let sca_callScan0 k =
  S2N_SCA_CT_NOW_TAC THEN
  sca_norm_reg `read X25:armstate->int64` [sca_h_ptr_init] THEN
  sca_norm_reg `read X24:armstate->int64` [sca_shl_i] THEN
  SUBGOAL_THEN `0 + (val (count:int32) - 1) + 1 = val count` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `~(count:int32 = word 0)` then
     MP_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else NO_TAC) THEN ARITH_TAC;
     ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < 0 ==> ~((e:num->int16) j = s2n_sca_iana_gcc13_O2
    ((csv:num->num) i))` ASSUME_TAC THENL
   [REWRITE_TAC[CONJUNCT1 LT]; ALL_TAC] THEN
  S2N_CALL_TAC "scan" sca_ex [`val (count:int32) - 1`; `0`; `i:num`; `read
    (memory :> bytes64 (word_add (word_sub stackpointer (word 176)) (word
    120))) s`; `read (memory :> bytes64 (word_add (word_sub stackpointer (word
    176)) (word 128))) s`; `fl2:int32`] k;;

let sca_cnt0H k =
  ARM_STEPS_TAC sca_ex [k] THEN
  W(fun g -> if sca_pc_is_cond g then
    ASM_CASES_TAC `count:int32 = word 0` THENL
     [FIRST_X_ASSUM(fun th -> if concl th = `count:int32 = word 0` then
       ASSUME_TAC(EQT_INTRO th) else NO_TAC) THEN
      sca_pc_tac sca_bit_tac2 THEN
      SUBGOAL_THEN `~(s2n_sca_listed_gcc13_O2 (e:num->int16) (val
        (count:int32)) (s2n_sca_iana_gcc13_O2 ((csv:num->num) i)))` ASSUME_TAC
        THENL
       [SUBGOAL_THEN `val (count:int32) = 0` SUBST1_TAC THENL
         [ASM_REWRITE_TAC[VAL_EQ_0]; MATCH_ACCEPT_TAC S2N_SCA_NOT_LISTED0];
        ALL_TAC];
      sca_pc_tac sca_bit_tac2]
    else ALL_TAC);;

let sca_tailG_subs = sca_subs0 @
  [323328, sca_cnt0H; 323360, sca_callScan0; 323616, sca_callH];;
let sca_run_tailG = S2N_SCA_RUN_TAC (sca_ex,sca_tailG_subs,[]);;

(* LOOP: the loop from its head, by induction on the number of the remaining
   suites *)
let sca_loop_facts_pre = sca_common 323312 @ ["read X22 s = word i"] @
  sca_loop_facts_fl "f" "l" @ sca_env_all;;
let sca_loop_post = sca_post_loop "s2n_sca_loop_gcc13_O2 (val (ncs:int16) - \
  i) i gg st f l";;

(* the end of the loop body (4f020): the facts in the context of tailH *)
let sca_hi_inst = MP (SPECL [`i:num`; `ncs:int16`] S2N_SCA_HI_LEMMA) (ASSUME `i
  + 1 <= val (ncs:int16)`);;
let sca_fret_H = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
             REWRITE_TAC[s2n_sca_loop_gcc13_O2; s2n_sca_final_gcc13_O2; FST;
               SND; ARITH_EQ] THEN
             ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE);;
let sca_thb_tac =
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC sca_ex (1--4) THEN S2N_PC_TAC [sca_hi_inst] THEN
  S2N_SCA_PATHS_TAC sca_run0 sca_fret_H;;

(* the step case of tailH: the back edge, then the induction hypothesis *)
let sca_callLoop k =
  S2N_SCA_CT_NOW_TAC THEN
  sca_norm_reg `read X22:armstate->int64` [GSYM WORD_ADD] THEN
  SUBGOAL_THEN `(i + 1) + n + 1 = val (ncs:int16)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `val
     (ncs:int16)` && can (find_term ((=) `SUC`)) (concl th) then MP_TAC th else
     NO_TAC) THEN ARITH_TAC; ALL_TAC] THEN
  S2N_CALL_TAC "loop" sca_ex [`i + 1`; `f2:int64`; `l2:int64`; `fl2:int32`] k;;
let sca_thstep_tac =
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  sca_ct0_tac THEN ARM_STEPS_TAC sca_ex (1--4) THEN S2N_PC_TAC [sca_hi_inst]
    THEN
  S2N_SCA_RUN_TAC (sca_ex, sca_subs0 @ [323312, sca_callLoop], []);;

let sca_loop_conclude =
  USE_THEN "tailG" (fun th -> MP_TAC(SPECL [`i:num`; `f:int64`; `l:int64`;
    `fl2:int32`] th)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM(fun th -> if is_forall(concl th) &&
       sca_has_const "ensures" (concl th) && can (find_term ((=) `f2:int64`))
       (concl th) then ACCEPT_TAC th else NO_TAC)];
    DISCH_THEN ACCEPT_TAC];;

let sca_loop_base =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i + 1 = val (ncs:int16)` ASSUME_TAC THENL [ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(i + 1 < val (ncs:int16))` ASSUME_TAC THENL [ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `i + 1 <= val (ncs:int16)` ASSUME_TAC THENL [ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `i < val (ncs:int16)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]
    THEN
  SUBGOAL_THEN `val (ncs:int16) - i = SUC(val ncs - (i + 1))` ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_SCA_TAIL "tailH" ["f2";"l2"] [] sca_tailH_facts sca_tailH_post
    sca_thb_tac THEN
  sca_loop_conclude;;

let sca_loop_step =
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) && can (find_term ((=)
    `n:num`)) (concl th) && sca_has_const "ensures" (concl th) then LABEL_TAC
    "loop" th else NO_TAC) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i + 1 < val (ncs:int16)` ASSUME_TAC THENL [ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `i + 1 <= val (ncs:int16)` ASSUME_TAC THENL [ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `i < val (ncs:int16)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]
    THEN
  SUBGOAL_THEN `val (ncs:int16) - i = SUC(val ncs - (i + 1))` ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_SCA_TAIL "tailH" ["f2";"l2"] [] sca_tailH_facts sca_tailH_post
    (sca_thstep_tac THEN sca_final_tac sca_fin_pass THEN NO_TAC) THEN
  sca_loop_conclude;;

(* N1: the loop entry, at 4eec8, after the determination of boosting *)
let sca_n1_facts =
  sca_common 323272 @
  ["read X20 s = word_zx (count:int32)"; "read X25 s = word_zx (len:int32)";
   "read X26 s = word_zx (count:int32)"; "read X27 s = wire";
   "read X23 s = cp";
   Printf.sprintf "read (memory :> bytes64 (%s)) s = conn" (sca_slot 104);
   Printf.sprintf "read (memory :> bytes32 (%s)) s = (if st then word \
     0xffffffff else word 0)" (sca_slot 140)] @
  sca_env_all;;
let sca_main_loop = "s2n_sca_loop_gcc13_O2 (val (ncs:int16)) 0 gg st (word 0) \
  (word 0)";;
let sca_main_post = sca_post_loop sca_main_loop;;

(* normalise the zero extensions in the value of a state component *)
let sca_norm_zx lhs_of_s =
  W(fun (asl,w) ->
    let s = rand w in
    let l = lhs_of_s s in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
      asl) in
    UNDISCH_THEN (concl th) (fun th -> ASSUME_TAC(CONV_RULE(RAND_CONV
      S2N_SCA_ZX_CONV) th)));;
let sca_callLoop0 k =
  S2N_SCA_CT_NOW_TAC THEN
  sca_norm_zx (fun s -> mk_comb(`read X21:armstate->int64`,s)) THEN
  sca_norm_zx (fun s ->
    mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,
     `memory :> bytes64 (word_add (word_sub stackpointer (word 176)) (word
       96))`),s)) THEN
  SUBGOAL_THEN `0 + (val (ncs:int16) - 1) + 1 = val ncs` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `~(ncs:int16 = word 0)` then
     MP_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else NO_TAC) THEN ARITH_TAC;
     ALL_TAC] THEN
  S2N_CALL_TAC "loop" sca_ex [`val (ncs:int16) - 1`; `0`; `word 0:int64`; `word
    0:int64`; `fl2:int32`] k;;

let sca_bit_tac3 = S2N_SCA_ZX_EQ0_16_32 :: S2N_SCA_ZX_EQ0_16 ::
  S2N_SCA_VAL_ZX16 :: sca_bit_tac2;;
let sca_n1_subs = sca_subs0 @
  [323276, (fun k -> ARM_STEPS_TAC sca_ex [k] THEN W(fun g -> if sca_pc_is_cond
    g then ASM_CASES_TAC `ncs:int16 = word 0` THEN sca_pc_tac sca_bit_tac3 else
    ALL_TAC));
   323312, sca_callLoop0];;
let sca_run_n1 = S2N_SCA_RUN_TAC (sca_ex,sca_n1_subs,[]);;
let sca_n1_init = REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN sca_ct0_tac;;

let sca_n1_leaf = FIRST
  [RULE_ASSUM_TAC(REWRITE_RULE[SUB_0]) THEN sca_final_tac sca_fin_pass THEN
    NO_TAC;
   SUBGOAL_THEN `val (ncs:int16) = 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
   sca_final_tac sca_fin_post];;

(* N2: the determination of boosting, from 4ee28 (the cipher preferences cp
   are known) *)
let sca_n2_facts =
  sca_common 323112 @
  ["read X20 s = word_zx (count:int32)"; "read X25 s = word_zx (len:int32)";
   "read X26 s = word_zx (count:int32)"; "read X27 s = wire";
   "read X23 s = cp";
   Printf.sprintf "read (memory :> bytes64 (%s)) s = conn" (sca_slot 104);
   "read (memory :> bytes8 (word_add cp (word 16))) s = boost";
   "(~(wire = word 0) ==> read (memory :> bytelist (word_add wire (word (val \
     (len:int32) - 2)),2)) s = tls_u16 v)"] @
  sca_env_all;;
let sca_n2_init = ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  sca_ct0_tac;;

(* st or ~st from the facts of the path *)
let sca_get_iff = fun (asl,w) ->
  snd(find (fun (_,th) -> let c = concl th in is_iff c && rand c = `st:bool` &&
    is_neg(lhand c)) asl);;
let sca_st_true tac =
  W(fun g ->
    let iff = sca_get_iff g in
    SUBGOAL_THEN (lhand(concl iff)) (fun nbth -> ASSUME_TAC(EQ_MP iff nbth))
      THENL [tac; ALL_TAC]);;
let sca_st_false tac =
  W(fun g ->
    let iff = sca_get_iff g in
    let b = rand(lhand(concl iff)) in
    let th = INST [b,`b:bool`; `st:bool`,`s:bool`] (TAUT `(~b <=> s) ==> b ==>
      ~s`) in
    SUBGOAL_THEN b (fun bth -> ASSUME_TAC(MP (MP th iff) bth)) THENL [tac;
      ALL_TAC]);;
let sca_n1_enter tac k =
  S2N_SCA_CT_NOW_TAC THEN tac THEN S2N_CALL_TAC "n1" sca_ex [`fl2:int32`] k;;
let sca_not_boost_tac = REWRITE_TAC[s2n_sca_boost_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN NO_TAC;;
let sca_eqt_case cond =
  FIRST_X_ASSUM(fun th -> if concl th = cond then ASSUME_TAC(EQT_INTRO th) else
    NO_TAC);;
let sca_stepR k = ARM_STEPS_TAC sca_ex [k] THEN W(fun g -> if sca_pc_is_cond g
  then sca_pc_tac sca_bit_tac2 else ALL_TAC);;

(* the call of s2n_cipher_suite_from_iana(wire + len - 2, 2, &sp+168) *)
let sca_len_sub2 = MP (SPEC `len:int32` S2N_SCA_LEN_SUB2) (ASSUME `2 <= val
  (len:int32)`);;
let sca_tbl_facts_tac =
  W(fun (asl,w) ->
    let s = rand w in
    let data = snd(find (fun (_,th) -> let c = concl th in is_comb c &&
      sca_has_const "s2n_sca_data_gcc13_O2" c && not(is_forall c) &&
      not(is_conj c) && rand c = s) asl) in
    let dth = CONJUNCT2(REWRITE_RULE[s2n_sca_data_gcc13_O2] data) in
    SUBGOAL_THEN (subst [s,`s:armstate`] `!i. i < 36
       ==> read (memory :> bytes64 (word(pc + data_s2n_all_cipher_suites + 8 *
         i))) s =
           word(pc + SND(EL i s2n_all_cipher_suites_gcc13_O2)) /\
           read (memory :> bytelist
             (word(pc + SND(EL i s2n_all_cipher_suites_gcc13_O2) +
               s2n_cipher_suite__iana_value),2)) s =
           tls_u16(FST(EL i s2n_all_cipher_suites_gcc13_O2))`) ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `i:num` dth) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
        ALL_TAC]);;

let sca_fromH vt k =
  S2N_SCA_CT_NOW_TAC THEN sca_tbl_facts_tac THEN sca_out_nonnull_tac THEN
  sca_norm_zx (fun s -> mk_comb(`read X0:armstate->int64`,s)) THEN
  sca_norm_reg `read X0:armstate->int64` [sca_len_sub2] THEN
  SUBGOAL_THEN `~(word_add wire (word (val (len:int32) - 2)):int64 = word 0)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_PTR_NONNULL THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> if concl th = `val (wire:int64) + (val (count:int32)
      + 1) * val (len:int32) <= 2 EXP 64` then MP_TAC th else NO_TAC) THEN
    FIRST_ASSUM(fun th -> if concl th = `2 <= val (len:int32)` then MP_TAC th
      else NO_TAC) THEN
    REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val (len:int32) <= (val (count:int32) + 1) * val len`
    ASSUME_TAC THENL
   [REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (sca_lth, sca_ex,
    S2N_CIPHER_SUITE_FROM_IANA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `read X1 s`; `read X2 s`; vt; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `mcf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] k THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `W0`)) (concl th)
    then REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
      READ_ZEROTOP_32] th
    else th);;

let sca_n2_subs_A = sca_subs0 @ [323112, sca_stepR; 323272, sca_n1_enter
  (sca_st_true sca_not_boost_tac)];;
let sca_n2_subs_B = sca_subs0 @ [323112, sca_stepR; 323120, sca_stepR; 323272,
  sca_n1_enter (sca_st_true sca_not_boost_tac)];;
let sca_pass_leaf = sca_final_tac sca_fin_pass THEN NO_TAC;;
let sca_n2_case_A =
  sca_eqt_case `wire:int64 = word 0` THEN sca_n2_init THEN
  S2N_SCA_RUN_TAC (sca_ex,sca_n2_subs_A,[]) THEN sca_pass_leaf;;
let sca_n2_case_B =
  sca_n2_init THEN sca_resolve `~(wire:int64 = word 0)` THEN
  S2N_SCA_RUN_TAC (sca_ex,sca_n2_subs_B,[]) THEN sca_pass_leaf;;

(* the first entry of the list (the bytes read by
   s2n_cipher_suite_from_iana) *)
let sca_wire0_apart =
  SUBGOAL_THEN `contained (word_add wire (word (val (len:int32) - 2)):int64,2)
    (wire,(val (count:int32) + 1) * val len)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_CONT_SUB THEN
    FIRST_ASSUM(fun th -> if concl th = `2 <= val (len:int32)` then MP_TAC th
      else NO_TAC) THEN
    REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun other ->
    SUBGOAL_THEN (sca_mk_nov `(word_add wire (word (val (len:int32) -
      2)):int64,2)` other) ASSUME_TAC THENL
     [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `(wire:int64,(val (count:int32) + 1) * val (len:int32))` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC])
   [`(word_sub stackpointer (word 704):int64,704)`; `(tlsb:int64,36)`;
    `(conn:int64,4280)`; `(sec:int64,8)`];;

(* C2: the suite is one of the table: the index i0 *)
let sca_c2_setup =
  FIRST_X_ASSUM(fun th -> if concl th = `MEM v (MAP FST
    s2n_all_cipher_suites_gcc13_O2)` then MP_TAC(MATCH_MP S2N_SCA_MEM_IDX th)
    else NO_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `FST (EL i0
    s2n_all_cipher_suites_gcc13_O2) = v` then SUBST_ALL_TAC (SYM th) else
    NO_TAC);;
let sca_i0_facts =
  (* the pointer of the suite, the address of its record algorithm, the
     boosting condition *)
  SUBGOAL_THEN `MEM (FST (EL i0 s2n_all_cipher_suites_gcc13_O2)) (MAP FST
    s2n_all_cipher_suites_gcc13_O2)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_MEM_EL THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ASSOC (FST (EL i0 s2n_all_cipher_suites_gcc13_O2))
    s2n_all_cipher_suites_gcc13_O2 = SND (EL i0
    s2n_all_cipher_suites_gcc13_O2)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_ASSOC_EL THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(word (pc + SND (EL i0 s2n_all_cipher_suites_gcc13_O2)):int64
    = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_TBL_PTR_NONNULL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word (pc + SND (EL i0
    s2n_all_cipher_suites_gcc13_O2)):int64) (word 48) = word (pc + SND (EL i0
    s2n_all_cipher_suites_gcc13_O2) + 48)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC];;

let sca_boost_at_i0 = MP (SPECL [`pc:num`; `wire:int64`; `boost:byte`;
  `rafn:num->int64`; `cifn:num->int64`; `i0:num`] S2N_SCA_BOOST_AT) (ASSUME `i0
  < 36`);;
let sca_addr48_i0 = SPEC `SND (EL i0 s2n_all_cipher_suites_gcc13_O2)`
  S2N_SCA_ADDR48;;

(* the data facts of the table entry i0 at the current state *)
let sca_inst_tbl =
  W(fun (asl,w) ->
    let s = rand w in
    let data = snd(find (fun (_,th) -> let c = concl th in is_comb c &&
      sca_has_const "s2n_sca_data_gcc13_O2" c && not(is_forall c) &&
      not(is_conj c) && rand c = s) asl) in
    let dth = CONJUNCT2(REWRITE_RULE[s2n_sca_data_gcc13_O2] data) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS (MP (SPEC `i0:num` dth) (ASSUME `i0 <
      36`))));;
let sca_rafnH k = S2N_SCA_CT_NOW_TAC THEN sca_inst_tbl THEN ARM_STEPS_TAC
  sca_ex [k];;
let sca_cifnH k = S2N_SCA_CT_NOW_TAC THEN sca_inst_tbl THEN sca_resolve `~(rafn
  (i0:num):int64 = word 0)` THEN ARM_STEPS_TAC sca_ex [k];;
let sca_brE cond k =
  ARM_STEPS_TAC sca_ex [k] THEN
  W(fun g -> if sca_pc_is_cond g then
    ASM_CASES_TAC cond THENL
      [sca_eqt_case cond THEN sca_pc_tac sca_bit_tac2;
       sca_pc_tac sca_bit_tac2]
  else ALL_TAC);;
let sca_st_c2_tac = FIRST
  [sca_st_true(REWRITE_TAC[sca_boost_at_i0] THEN ASM_REWRITE_TAC[] THEN
    NO_TAC);
   sca_st_false(REWRITE_TAC[sca_boost_at_i0] THEN ASM_REWRITE_TAC[] THEN
     NO_TAC)];;
let sca_n2_subs_C2 = sca_subs0 @
  [323112, sca_stepR; 323120, sca_stepR; layout "s2n_cipher_suite_from_iana",
    sca_fromH `FST (EL i0 s2n_all_cipher_suites_gcc13_O2)`;
   323156, sca_stepR; 323164, sca_stepR;
   323168, sca_rafnH;
   323172, sca_brE `(rafn:num->int64) i0 = word 0`;
   323176, sca_cifnH;
   323192, sca_brE `(cifn:num->int64) i0 = word (pc +
     data_s2n_chacha20_poly1305)`;
   323272, sca_n1_enter sca_st_c2_tac];;

let sca_n2_subs_C1 = sca_subs0 @
  [323112, sca_stepR; 323120, sca_stepR;
   layout "s2n_cipher_suite_from_iana", sca_fromH `v:int16`;
   323272, sca_n1_enter (sca_st_true (MATCH_MP_TAC S2N_SCA_NOT_MEM_NOT_BOOST
     THEN ASM_REWRITE_TAC[] THEN NO_TAC))];;
let sca_n2_case_C1 =
  sca_n2_init THEN sca_resolve `~(wire:int64 = word 0)` THEN sca_wire0_apart
    THEN
  S2N_SCA_RUN_TAC (sca_ex,sca_n2_subs_C1,[]) THEN sca_pass_leaf;;
let sca_n2_case_C2 =
  sca_n2_init THEN sca_resolve `~(wire:int64 = word 0)` THEN sca_wire0_apart
    THEN
  sca_c2_setup THEN sca_i0_facts THEN
  S2N_SCA_RUN_TAC (sca_ex,sca_n2_subs_C2,[]) THEN sca_pass_leaf;;
let sca_n2_proof =
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `wire:int64 = word 0` THENL [sca_n2_case_A; ALL_TAC] THEN
  ASM_CASES_TAC `bit 0 (boost:byte)` THENL [ALL_TAC; sca_n2_case_B] THEN
  ASM_CASES_TAC `MEM v (MAP FST s2n_all_cipher_suites_gcc13_O2)` THENL
   [sca_n2_case_C2; sca_n2_case_C1];;

(* N3: the security policy and the cipher preferences, from 4ee08 *)
let sca_pol_facts =
  ["read (memory :> bytes64(word_add conn (word 16))) s = override";
   "read (memory :> bytes64(word_add config (word 96))) s = cpolicy";
   "read (memory :> bytes64(word_add (if override = word 0 then cpolicy else \
     override) (word 8))) s = cp";
   "read (memory :> bytes8(word_add cp (word 16))) s = boost";
   "(~(wire = word 0) ==> read (memory :> bytelist(word_add wire (word(val \
     (len:int32) - 2)),2)) s = tls_u16 v)"];;
let sca_n3_facts =
  sca_common 323080 @
  ["read X20 s = word_zx (count:int32)"; "read X25 s = word_zx (len:int32)";
   "read X26 s = word_zx (count:int32)"; "read X27 s = wire";
   Printf.sprintf "read (memory :> bytes64 (%s)) s = conn" (sca_slot 104)] @
  sca_pol_facts @ sca_env_all;;

let sca_callN2 k = S2N_SCA_CT_NOW_TAC THEN S2N_CALL_TAC "n2" sca_ex
  [`fl2:int32`] k;;
let sca_n3_subs = sca_subs0 @ [323096, sca_stepR; 323108, sca_stepR; 323112,
  sca_callN2];;
let sca_n3_apart =
  SUBGOAL_THEN `contained (word_add cp (word 16):int64,1) (word (pc +
    1016080):int64,205832)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_CP16_CONT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  sca_apart `(word_add cp (word 16):int64,1)` THEN
  sca_apart `(word_add (if override:int64 = word 0 then cpolicy else override)
    (word 8):int64,8)`;;
let sca_a_nonnull off n =
  SUBGOAL_THEN (parse_term (Printf.sprintf "~(word_add (word_sub stackpointer \
    (word 176)) (word %d):int64 = word 0)" off)) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_NONNULL THEN EXISTS_TAC (mk_small_numeral n) THEN
    CONJ_TAC THENL [NONOVERLAPPING_TAC; ARITH_TAC]; ALL_TAC];;
let sca_n3_init = ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  sca_ct0_tac THEN sca_a_nonnull 160 8;;
let sca_n3_proof =
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `wire:int64 = word 0` THENL
   [sca_eqt_case `wire:int64 = word 0` THEN sca_n3_init THEN sca_n3_apart THEN
    S2N_SCA_RUN_TAC (sca_ex,sca_n3_subs,[]) THEN sca_pass_leaf;
    sca_n3_init THEN sca_resolve `~(wire:int64 = word 0)` THEN sca_wire0_apart
      THEN
    sca_n3_apart THEN S2N_SCA_RUN_TAC (sca_ex,sca_n3_subs,[]) THEN
      sca_pass_leaf];;

(* RS: the scan of the list for TLS_EMPTY_RENEGOTIATION_INFO_SCSV (0x00ff),  *)
(* from 4edd4, k entries compared; the pattern is at sp + 152                *)
let sca_pat_tm off = Printf.sprintf "word_add (word_sub stackpointer (word \
  176)) (word %d)" off;;
let sca_rs_facts =
  sca_common 323028 @
  ["read X19 s = word_add wire (word (val (len:int32) - 2 + k * val len))";
   "read X21 s = word k"; "read X22 s = word_zx (len:int32)";
   "read X23 s = " ^ sca_pat_tm 152;
   "read X20 s = word_zx (count:int32)"; "read X25 s = word_zx (len:int32)";
   "read X26 s = word_zx (count:int32)"; "read X27 s = wire";
   Printf.sprintf "read (memory :> bytes64 (%s)) s = conn" (sca_slot 104);
   "read (memory :> bytelist (" ^ sca_pat_tm 152 ^ ",2)) s = tls_u16 (word \
     255)";
   "read (memory :> bytes8(word_add conn (word 2056))) s = rf"] @
  sca_pol_facts @ sca_env_all;;
let sca_rs_hyps =
  ["k + m + 1 = val (count:int32)";
   "!j. j < k ==> ~((e:num->int16) j = word 255)"];;
let sca_rs_post =
  "\\s. " ^ sca_conj (["read PC s = returnaddress";
    "(if s2n_sca_listed_gcc13_O2 e (val (count:int32)) (word 255) /\\ bit \
      s2n_connection__handshake__renegotiation_bit rf then read X0 s = word \
      0xffffffff /\\ read (memory :> bytes32(word_add tlsb (word \
      tls_s2n_errno))) s = word S2N_ERR_BAD_MESSAGE else read (memory :> \
      bytes32 conn) s = (if s2n_sca_listed_gcc13_O2 e (val count) (word 255) \
      then word_or fl2 (word 8) else fl2) /\\ s2n_sca_final_gcc13_O2 \
      (s2n_sca_loop_gcc13_O2 (val (ncs:int16)) 0 gg st (word 0) (word 0)) sec \
      tlsb s)"] @ sca_post_regs);;

(* the apartness of the facts that survive to the policy *)
let sca_pol_apart =
  SUBGOAL_THEN `contained (word_add cp (word 16):int64,1) (word (pc +
    1016080):int64,205832)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCA_CP16_CONT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  sca_apart `(word_add cp (word 16):int64,1)` THEN
  sca_apart `(word_add (if override:int64 = word 0 then cpolicy else override)
    (word 8):int64,8)`;;

let sca_rs_hyp_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
    [h2;h3] ->
      ASSUME_TAC h2 THEN ASSUME_TAC h3 THEN
      SUBGOAL_THEN `k < val (count:int32)` ASSUME_TAC THENL
       [MP_TAC h2 THEN ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPEC `count:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      DISCH_TAC
  | _ -> failwith "sca_rs_hyp_tac");;
let sca_rs_init =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN sca_ct0_tac THEN
  sca_resolve `~(wire:int64 = word 0)` THEN
  sca_wire_inst `k:num` THEN sca_a_nonnull 152 2 THEN sca_wire0_apart THEN
  sca_pol_apart;;

(* the call of s2n_constant_time_equals(pattern, entry, 2) *)
let sca_cteH_gen lat k =
  let s = sca_stateq (k - 1) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`] `read W2 s = word 2:int32`) ASSUME_TAC
    THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `val (word 2:int32) = 2` ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (sca_lth, sca_ex,
    S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `read X1 s`; `word 2:int32`; lat;
    `tls_u16 ((e:num->int16) k)`; `pc:num`; `read X30 s`] k THEN
  FIRST_X_ASSUM(fun th -> if concl th = `val (word 2:int32) = 2` then ALL_TAC
    else NO_TAC);;

let sca_rs_neg_base =
  MP_TAC(SPECL [`e:num->int16`; `k:num`; `val (count:int32)`; `word 255:int16`]
    S2N_SCA_NOT_LISTED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN sca_h2_arith; DISCH_TAC] THEN
  sca_cnt_eq_tac `word_add (word k) (word 1):int64 = word_zx (count:int32)`;;
let sca_rs_neg_step =
  MP_TAC(SPECL [`e:num->int16`; `k:num`; `word 255:int16`] S2N_SCA_NOT_IN_STEP)
    THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  sca_cnt_eq_tac `~(word_add (word k) (word 1):int64 = word_zx
    (count:int32))`;;

let sca_rs_listed_tm = `s2n_sca_listed_gcc13_O2 (e:num->int16) (val
  (count:int32)) (word 255)`;;
let sca_rs_tbzH neg_tac k =
  ARM_STEPS_TAC sca_ex [k] THEN
  ASM_CASES_TAC `word 255:int16 = (e:num->int16) k` THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `word 255:int16 = (e:num->int16) k`
     then ASSUME_TAC(EQT_INTRO th) else NO_TAC) THEN
    sca_pc_tac (S2N_SCA_TLS_U16_INJ :: sca_bit_tac2) THEN
    SUBGOAL_THEN sca_rs_listed_tm ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_SCA_LISTED_AT THEN EXISTS_TAC `k:num` THEN
      CONJ_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC];
    sca_pc_tac (S2N_SCA_TLS_U16_INJ :: sca_bit_tac2) THEN neg_tac];;

let sca_hsrH k =
  S2N_SUBROUTINE_SIM_TAC (sca_lth, sca_ex,
    S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `rf:byte`; `pc:num`; `read X30 s`] k THEN
  ASM_CASES_TAC `bit s2n_connection__handshake__renegotiation_bit (rf:byte)`;;

let sca_callN3 fl k =
  S2N_SCA_CT_NOW_TAC THEN
  TRY(sca_norm_zx (fun s -> mk_comb(`read (memory :> bytes32
    conn):armstate->int32`,s))) THEN
  S2N_CALL_TAC "n3" sca_ex [fl] k;;
let sca_callN3H k =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = sca_rs_listed_tm) asl
    then sca_callN3 `word_or fl2 (word 8):int32` k
    else sca_callN3 `fl2:int32` k);;

let sca_rs_subs mode = sca_subs0 @
  [layout "s2n_constant_time_equals", sca_cteH_gen `tls_u16 (word 255:int16)`;
   323048, sca_rs_tbzH (if mode = 0 then sca_rs_neg_base else sca_rs_neg_step);
   layout "s2n_handshake_is_renegotiation", sca_hsrH;
   323060, sca_stepR;
   323024, (fun k -> ARM_STEPS_TAC sca_ex [k] THEN sca_pc_tac sca_bit_tac2);
   323080, sca_callN3H] @
  (if mode = 0 then [] else
   [323028, (fun k ->
      S2N_SCA_CT_NOW_TAC THEN
      sca_norm_reg `read X19:armstate->int64` [S2N_SCA_PTR_STEP] THEN
      sca_norm_reg `read X21:armstate->int64` [GSYM WORD_ADD] THEN
      SUBGOAL_THEN `(k + 1) + m + 1 = val (count:int32)` ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `val
         (count:int32)` && can (find_term ((=) `SUC`)) (concl th) then MP_TAC
         th else NO_TAC) THEN ARITH_TAC; ALL_TAC] THEN
      S2N_CALL_TAC "rs" sca_ex [`k + 1`; `fl2:int32`] k)]);;

let sca_rs_leaf = FIRST
  [sca_pass_leaf;
   sca_final_tac (ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC
     WORD_RULE)) THEN NO_TAC];;
let sca_rs_proof =
  INDUCT_TAC THENL
   [sca_rs_hyp_tac THEN sca_scan_pre THEN sca_rs_init THEN ARM_STEPS_TAC sca_ex
     (1--4) THEN
    S2N_SCA_RUN_TAC (sca_ex,sca_rs_subs 0,[]) THEN sca_rs_leaf;
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) && can (find_term ((=)
      `m:num`)) (concl th) && sca_has_const "ensures" (concl th) then LABEL_TAC
      "rs" th else NO_TAC) THEN
    sca_rs_hyp_tac THEN sca_scan_pre THEN sca_rs_init THEN ARM_STEPS_TAC sca_ex
      (1--4) THEN
    S2N_SCA_RUN_TAC (sca_ex,sca_rs_subs 1,[]) THEN sca_rs_leaf];;

(* RSETUP: from 4edb8 (the setup of the scan for the renegotiation SCSV)     *)
let sca_rsetup_facts =
  sca_common 323000 @
  ["read X19 s = word_zx (word_sub (len:int32) (word 2):int32):int64";
   "read X20 s = word_zx (count:int32)"; "read X22 s = word_zx len";
   "read X25 s = word_zx len"; "read X26 s = word_zx count";
   "read X27 s = wire";
   Printf.sprintf "read (memory :> bytes64 (%s)) s = conn" (sca_slot 104);
   "read (memory :> bytelist (" ^ sca_pat_tm 152 ^ ",2)) s = tls_u16 (word \
     255)";
   "read (memory :> bytes8(word_add conn (word 2056))) s = rf"] @
  sca_pol_facts @ sca_env_all;;
let sca_rsetup_hyps = ["~(count:int32 = word 0)"];;
let sca_callRS0 k =
  S2N_SCA_CT_NOW_TAC THEN
  sca_norm_zx (fun s -> mk_comb(`read X19:armstate->int64`,s)) THEN
  sca_norm_reg `read X19:armstate->int64` [sca_h_ptr_init] THEN
  SUBGOAL_THEN `0 + (val (count:int32) - 1) + 1 = val count` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `~(count:int32 = word 0)` then
     MP_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else NO_TAC) THEN ARITH_TAC;
     ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < 0 ==> ~((e:num->int16) j = word 255)` ASSUME_TAC THENL
   [REWRITE_TAC[CONJUNCT1 LT]; ALL_TAC] THEN
  S2N_CALL_TAC "rs" sca_ex [`val (count:int32) - 1`; `0`; `fl2:int32`] k;;
let sca_rsetup_proof =
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN sca_ct0_tac THEN
  S2N_SCA_RUN_TAC (sca_ex,sca_subs0 @ [323028, sca_callRS0],[]) THEN
    sca_pass_leaf;;

(* FS: the scan of the list for TLS_FALLBACK_SCSV (0x5600), from 4f098, k    *)
(* entries compared; the pattern is at sp + 168                              *)
let sca_fs_facts =
  sca_common 323736 @
  ["read X21 s = word_add wire (word (val (len:int32) - 2 + k * val len))";
   "read X23 s = word k"; "read X22 s = word_zx (len:int32)";
   "read X24 s = " ^ sca_pat_tm 168;
   "read X19 s = word_zx (word_sub (len:int32) (word 2):int32):int64";
   "read X20 s = word_zx (count:int32)"; "read X25 s = word_zx len";
   "read X26 s = word_zx count"; "read X27 s = wire";
   Printf.sprintf "read (memory :> bytes64 (%s)) s = conn" (sca_slot 104);
   "read (memory :> bytelist (" ^ sca_pat_tm 168 ^ ",2)) s = tls_u16 (word \
     22016)";
   "read (memory :> bytelist (" ^ sca_pat_tm 152 ^ ",2)) s = tls_u16 (word \
     255)";
   "read (memory :> bytes8(word_add conn (word 2056))) s = rf"] @
  sca_pol_facts @ sca_env_all;;
let sca_fs_hyps =
  ["k + m + 1 = val (count:int32)";
   "!j. j < k ==> ~((e:num->int16) j = word 22016)";
   "val (cv:byte) < val (sv:byte)"];;
let sca_fs_post =
  "\\s. " ^ sca_conj (["read PC s = returnaddress";
    "(if val (cv:byte) < val (sv:byte) /\\ s2n_sca_listed_gcc13_O2 e (val \
      (count:int32)) (word 22016) then read X0 s = word 0xffffffff /\\ read \
      (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s = word \
      S2N_ERR_FALLBACK_DETECTED else (if s2n_sca_listed_gcc13_O2 e (val \
      count) (word 255) /\\ bit s2n_connection__handshake__renegotiation_bit \
      rf then read X0 s = word 0xffffffff /\\ read (memory :> \
      bytes32(word_add tlsb (word tls_s2n_errno))) s = word \
      S2N_ERR_BAD_MESSAGE else read (memory :> bytes32 conn) s = (if \
      s2n_sca_listed_gcc13_O2 e (val count) (word 255) then word_or fl2 (word \
      8) else fl2) /\\ s2n_sca_final_gcc13_O2 (s2n_sca_loop_gcc13_O2 (val \
      (ncs:int16)) 0 gg st (word 0) (word 0)) sec tlsb s))"] @ sca_post_regs);;

let sca_fs_hyp_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
    [h2;h3;h4] ->
      ASSUME_TAC h2 THEN ASSUME_TAC h3 THEN ASSUME_TAC h4 THEN
      SUBGOAL_THEN `k < val (count:int32)` ASSUME_TAC THENL
       [MP_TAC h2 THEN ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPEC `count:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      DISCH_TAC
  | _ -> failwith "sca_fs_hyp_tac");;
let sca_fs_init =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN sca_ct0_tac THEN
  sca_resolve `~(wire:int64 = word 0)` THEN
  sca_wire_inst `k:num` THEN sca_a_nonnull 168 2 THEN sca_wire0_apart THEN
  sca_pol_apart;;

let sca_fs_neg_base =
  MP_TAC(SPECL [`e:num->int16`; `k:num`; `val (count:int32)`; `word
    22016:int16`] S2N_SCA_NOT_LISTED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN sca_h2_arith; DISCH_TAC] THEN
  sca_cnt_eq_tac `word_add (word k) (word 1):int64 = word_zx (count:int32)`;;
let sca_fs_neg_step =
  MP_TAC(SPECL [`e:num->int16`; `k:num`; `word 22016:int16`]
    S2N_SCA_NOT_IN_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  sca_cnt_eq_tac `~(word_add (word k) (word 1):int64 = word_zx
    (count:int32))`;;

let sca_fs_listed_tm = `s2n_sca_listed_gcc13_O2 (e:num->int16) (val
  (count:int32)) (word 22016)`;;
let sca_fs_tbzH neg_tac k =
  ARM_STEPS_TAC sca_ex [k] THEN
  ASM_CASES_TAC `word 22016:int16 = (e:num->int16) k` THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `word 22016:int16 = (e:num->int16) k`
     then ASSUME_TAC(EQT_INTRO th) else NO_TAC) THEN
    sca_pc_tac (S2N_SCA_TLS_U16_INJ :: sca_bit_tac2) THEN
    SUBGOAL_THEN sca_fs_listed_tm ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_SCA_LISTED_AT THEN EXISTS_TAC `k:num` THEN
      CONJ_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC];
    sca_pc_tac (S2N_SCA_TLS_U16_INJ :: sca_bit_tac2) THEN neg_tac];;

let sca_callRSETUP k = S2N_SCA_CT_NOW_TAC THEN S2N_CALL_TAC "rsetup" sca_ex
  [`fl2:int32`] k;;
let sca_fs_subs mode = sca_subs0 @
  [layout "s2n_constant_time_equals", sca_cteH_gen `tls_u16 (word
    22016:int16)`;
   323756, sca_fs_tbzH (if mode = 0 then sca_fs_neg_base else sca_fs_neg_step);
   323732, (fun k -> ARM_STEPS_TAC sca_ex [k] THEN sca_pc_tac sca_bit_tac2);
   323000, sca_callRSETUP] @
  (if mode = 0 then [] else
   [323736, (fun k ->
      S2N_SCA_CT_NOW_TAC THEN
      sca_norm_reg `read X21:armstate->int64` [S2N_SCA_PTR_STEP] THEN
      sca_norm_reg `read X23:armstate->int64` [GSYM WORD_ADD] THEN
      SUBGOAL_THEN `(k + 1) + m + 1 = val (count:int32)` ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `val
         (count:int32)` && can (find_term ((=) `SUC`)) (concl th) then MP_TAC
         th else NO_TAC) THEN ARITH_TAC; ALL_TAC] THEN
      S2N_CALL_TAC "fs" sca_ex [`k + 1`; `fl2:int32`] k)]);;

let sca_fs_leaf = FIRST
  [sca_pass_leaf;
   sca_final_tac (ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC
     WORD_RULE)) THEN NO_TAC];;
let sca_fs_proof =
  INDUCT_TAC THENL
   [sca_fs_hyp_tac THEN sca_scan_pre THEN sca_fs_init THEN ARM_STEPS_TAC sca_ex
     (1--4) THEN
    S2N_SCA_RUN_TAC (sca_ex,sca_fs_subs 0,[]) THEN sca_fs_leaf;
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) && can (find_term ((=)
      `m:num`)) (concl th) && sca_has_const "ensures" (concl th) then LABEL_TAC
      "fs" th else NO_TAC) THEN
    sca_fs_hyp_tac THEN sca_scan_pre THEN sca_fs_init THEN ARM_STEPS_TAC sca_ex
      (1--4) THEN
    S2N_SCA_RUN_TAC (sca_ex,sca_fs_subs 1,[]) THEN sca_fs_leaf];;

(* ------------------------------------------------------------------------- *)
(* The main proof: the prologue, the scans and the calls of the tails.       *)
(* ------------------------------------------------------------------------- *)
let sca_cc_split k =
  ARM_STEPS_TAC sca_ex [k] THEN
  ASM_CASES_TAC `val (cv:byte) < val (sv:byte)` THEN sca_pc_tac sca_bit_tac3;;

(* the main proof: the 32-bit arguments are the low halves of X2 and X3     *)
let sca_cnt = `word_zx (x2:int64):int32`;;
let sca_len = `word_zx (x3:int64):int32`;;
let sca_m tm = subst [sca_cnt,`count:int32`; sca_len,`len:int32`] tm;;
let sca_cnt0_tm = sca_m `count:int32 = word 0`;;
let sca_subst_arg v x w =
  SUBGOAL_THEN (mk_eq(v,mk_comb(`word_zx:int64->int32`,x))) SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = w)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    MESON_TAC[];
    ALL_TAC];;
let sca_main_init =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN sca_ct0_tac THEN
  sca_subst_arg `count:int32` `x2:int64` `read W2 s0` THEN
  sca_subst_arg `len:int32` `x3:int64` `read W3 s0`;;

(* CT at the current state, after the substitution of the arguments *)
let S2N_SCA_CT_NOW_TAC_M =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (sca_m (sca_ct_tm s))
      (fun th -> MAP_EVERY ASSUME_TAC
                   (CONJUNCTS(REWRITE_RULE[s2n_sca_cpsk_gcc13_O2] th))) THENL
     [USE_THEN "pres" (fun th -> MP_TAC(SPECL [`s0:armstate`; s] th)) THEN
      ANTS_TAC THENL [S2N_MONOTONE_MAYCHANGE_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "ct0" ACCEPT_TAC;
      ALL_TAC]);;

(* count = 0: the lists that the scans would see are empty *)
let sca_m_cnt0_facts =
  FIRST_ASSUM(fun th ->
    if concl th = mk_eq(sca_cnt0_tm,`T`) then
      MAP_EVERY (fun t ->
        ASSUME_TAC(MP (SPECL [`e:num->int16`; sca_cnt; t] S2N_SCA_NOT_LISTED_Z)
          (EQT_ELIM th)))
        [`word 22016:int16`; `word 255:int16`]
    else NO_TAC);;
let sca_m_cnt_split_z k =
  ARM_STEPS_TAC sca_ex [k] THEN sca_pc_tac sca_bit_tac3 THEN sca_m_cnt0_facts;;
let sca_m_cnt_split k =
  ARM_STEPS_TAC sca_ex [k] THEN
  W(fun g -> if sca_pc_is_cond g then
    ASM_CASES_TAC sca_cnt0_tm THENL
     [sca_eqt_case sca_cnt0_tm THEN sca_pc_tac sca_bit_tac3 THEN
       sca_m_cnt0_facts;
      sca_pc_tac sca_bit_tac3]
  else ALL_TAC);;
let sca_m_callN3 k =
  S2N_SCA_CT_NOW_TAC_M THEN
  sca_norm_zx (fun s -> mk_comb(`read X25:armstate->int64`,s)) THEN
  sca_norm_zx (fun s -> mk_comb(`read X20:armstate->int64`,s)) THEN
  S2N_CALL_TAC "n3" sca_ex [`flg:int32`] k;;
let sca_main_subs_w0 = sca_subs0 @
  [322984, sca_cc_split;
   322988, sca_m_cnt_split_z;
   323080, sca_m_callN3;
   323692, sca_m_cnt_split_z];;

(* wire is not NULL *)
let sca_main_init_w =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN sca_ct0_tac THEN
  sca_resolve `~(wire:int64 = word 0)` THEN sca_wire0_apart THEN
  sca_pol_apart THEN
  sca_subst_arg `count:int32` `x2:int64` `read W2 s0` THEN
  sca_subst_arg `len:int32` `x3:int64` `read W3 s0`;;

let sca_h_ptr_init_m =
  MP (SPECL [`wire:int64`; sca_len] S2N_SCA_PTR_INIT)
     (ASSUME (sca_m `2 <= val (len:int32)`));;

(* the bytes of a pattern from the 16-bit store of the code *)
let sca_pat_tac pat =
  W(fun (asl,w) ->
    ASSUME_TAC(tryfind (fun (_,th) -> MATCH_MP pat th) asl));;

let sca_m_callRSETUP k =
  S2N_SCA_CT_NOW_TAC_M THEN sca_pat_tac S2N_SCA_PAT_FF THEN
  sca_norm_zx (fun s -> mk_comb(`read X20:armstate->int64`,s)) THEN
  S2N_CALL_TAC "rsetup" sca_ex [`flg:int32`] k;;
let sca_m_callFS0 k =
  S2N_SCA_CT_NOW_TAC_M THEN sca_pat_tac S2N_SCA_PAT_FF THEN
  sca_pat_tac S2N_SCA_PAT_56 THEN
  sca_norm_zx (fun s -> mk_comb(`read X20:armstate->int64`,s)) THEN
  sca_norm_reg `read X21:armstate->int64` [sca_h_ptr_init_m] THEN
  SUBGOAL_THEN (sca_m `0 + (val (count:int32) - 1) + 1 = val count`) ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th -> if concl th = mk_neg(sca_cnt0_tm) then
     MP_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else NO_TAC) THEN ARITH_TAC;
     ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < 0 ==> ~((e:num->int16) j = word 22016)` ASSUME_TAC
    THENL
   [REWRITE_TAC[CONJUNCT1 LT]; ALL_TAC] THEN
  S2N_CALL_TAC "fs" sca_ex [sca_m `val (count:int32) - 1`; `0`; `flg:int32`]
    k;;
let sca_main_subs = sca_subs0 @
  [322984, sca_cc_split;
   322988, sca_m_cnt_split;
   323000, sca_m_callRSETUP;
   323080, sca_m_callN3;
   323692, sca_m_cnt_split;
   323736, sca_m_callFS0];;

(* ------------------------------------------------------------------------- *)
(* The tails of the main proof as tactics, and the error paths of a NULL     *)
(* connection and of a NULL crypto parameters structure.                     *)
(* ------------------------------------------------------------------------- *)

let sca_tail_e70 =
  S2N_SCA_TAILX "tailE70" ["i";"f";"l";"fl2"] sca_e70_hyps [sca_tailH_fn]
    sca_e70_facts sca_e70_post
    (sca_e70_init THEN sca_run_e70 THEN sca_leaf_any);;
let sca_tail_i =
  S2N_SCA_TAILX "tailI" ["i";"f";"l";"fl2"] sca_tailI_hyps [sca_tailH_fn]
    sca_tailI_facts sca_e70_post
    (sca_tailI_init THEN sca_run_tailI THEN sca_leaf_i);;
let sca_tail_scan =
  S2N_SCA_TAILX "scan" ["m";"k";"i";"f";"l";"fl2"] sca_scan_hyps
    [sca_tailH_fn] sca_scan_facts sca_e70_post
    (INDUCT_TAC THENL
      [sca_scan_hyp_tac THEN sca_scan_pre THEN sca_scan_init THEN
       ARM_STEPS_TAC sca_ex (1--4) THEN sca_run_scan_base THEN sca_leaf_i;
       sca_label_ih THEN sca_scan_hyp_tac THEN sca_scan_pre THEN
       sca_scan_init THEN ARM_STEPS_TAC sca_ex (1--4) THEN sca_run_scan_step
         THEN
       sca_leaf_i]);;
let sca_tail_g =
  S2N_SCA_TAILX "tailG" ["i";"f";"l";"fl2"] sca_tailG_hyps [sca_tailH_fn]
    sca_tailG_facts sca_e70_post
    (sca_tailG_init THEN sca_shl_fact THEN sca_run_tailG THEN sca_leaf_i);;
let sca_tail_loop =
  S2N_SCA_TAIL "loop" ["n";"i";"f";"l";"fl2"]
    ["i + n + 1 = val (ncs:int16)"] sca_loop_facts_pre sca_loop_post
    (INDUCT_TAC THENL [sca_loop_base; sca_loop_step]);;
let sca_tail_n1 =
  S2N_SCA_TAIL "n1" ["fl2"] [] sca_n1_facts sca_main_post
    (sca_n1_init THEN sca_run_n1 THEN sca_n1_leaf);;
let sca_tail_n2 =
  S2N_SCA_TAIL "n2" ["fl2"] [] sca_n2_facts sca_main_post sca_n2_proof;;
let sca_tail_n3 =
  S2N_SCA_TAIL "n3" ["fl2"] [] sca_n3_facts sca_main_post sca_n3_proof;;
let sca_tail_rs =
  S2N_SCA_TAIL "rs" ["m";"k";"fl2"] sca_rs_hyps sca_rs_facts sca_rs_post
    sca_rs_proof;;
let sca_tail_rsetup =
  S2N_SCA_TAIL "rsetup" ["fl2"] sca_rsetup_hyps sca_rsetup_facts sca_rs_post
    sca_rsetup_proof;;
let sca_tail_fs =
  S2N_SCA_TAIL "fs" ["m";"k";"fl2"] sca_fs_hyps sca_fs_facts sca_fs_post
    sca_fs_proof;;

let sca_conn_null_tac =
  TRY STRIP_TAC THEN sca_pre THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN ARM_STEPS_TAC sca_ex (1--4) THEN
  S2N_ERROR_REPORT_TAC (sca_ex,sca_cst) 5 THEN ARM_STEPS_TAC sca_ex (33--36)
    THEN sca_fin;;
let sca_sec_null_tac =
  TRY STRIP_TAC THEN sca_nonnull `conn:int64` THEN sca_pre THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC sca_ex (1--7) THEN S2N_JOINED_ERROR_REPORT_TAC (sca_ex,sca_cst)
    8 THEN
  ARM_STEPS_TAC sca_ex (37--40) THEN sca_fin;;

(* wire is NULL, so that count is 0 *)
let sca_w0_tac =
  sca_eqt_case `wire:int64 = word 0` THEN
  SUBGOAL_THEN `count:int32 = word 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `~(count:int32 = word 0) ==> ~(wire:int64 = word 0)`)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  sca_eqt_case `count:int32 = word 0` THEN
  sca_main_init THEN sca_pol_apart THEN
  S2N_SCA_RUN_TAC (sca_ex,sca_main_subs_w0,[]) THEN sca_pass_leaf;;
let sca_w_tac =
  sca_main_init_w THEN S2N_SCA_RUN_TAC (sca_ex,sca_main_subs,[]) THEN
  sca_pass_leaf;;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_SET_CIPHER_AS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SET_CIPHER_AS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [sca_conn_null_tac; ALL_TAC] THEN
  ASM_CASES_TAC `sec:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [sca_sec_null_tac; ALL_TAC] THEN
  STRIP_TAC THEN sca_nonnull `conn:int64` THEN sca_nonnull `sec:int64` THEN
  sca_nonnull `cp:int64` THEN sca_pre THEN
  ABBREV_TAC `gg = s2n_sca_g_gcc13_O2 e (val (count:int32)) av psk hm pc ex
                    wcf em wm dc cs csv svv r b cr fs fc ciph` THEN
  ABBREV_TAC `st = ~s2n_sca_boost_gcc13_O2 pc wire boost v rafn cifn` THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `pol:int64 = (if override:int64 = word 0
                                then cpolicy else override)`
    then SUBST_ALL_TAC th else NO_TAC) THEN
  S2N_SCA_FR_TAC sca_fr_proof_tac THEN
  S2N_SCA_PRES_TAC sca_pres_proof_tac THEN
  sca_tail_e70 THEN sca_tail_i THEN sca_tail_scan THEN sca_tail_g THEN
  sca_tail_loop THEN sca_tail_n1 THEN sca_tail_n2 THEN sca_tail_n3 THEN
  sca_tail_rs THEN sca_tail_rsetup THEN sca_tail_fs THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  GHOST_INTRO_TAC `x3:int64` `read X3` THEN
  ASM_CASES_TAC `wire:int64 = word 0` THENL [sca_w0_tac; sca_w_tac]);;
