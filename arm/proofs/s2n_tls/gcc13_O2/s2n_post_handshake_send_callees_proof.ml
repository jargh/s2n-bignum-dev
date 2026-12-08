(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_post_handshake_send_callees_spec.ml, from the *)
(* theorems of the four callees that the function calls on the path of its   *)
(* scope: the variant of s2n_post_handshake_write_records for an empty       *)
(* stuffer (s2n_post_handshake_write_records_empty_spec.ml), the variant of  *)
(* s2n_key_update_send for a clear flag (s2n_key_update_send_clear_spec.ml), *)
(* s2n_tls13_server_nst_send and s2n_stuffer_resize. They are the only       *)
(* hypotheses of the result.                                                 *)
(*                                                                           *)
(* The code, from the disassembly: s2n_post_handshake_send saves x29, x30,   *)
(* x19 and x20 in a frame of 32 bytes, tests the connection for NULL (an     *)
(* error report in that case) and returns 0 if the protocol version byte (at *)
(* offset 163) is at most 33. Otherwise it calls                             *)
(* s2n_post_handshake_write_records, s2n_key_update_send and                 *)
(* s2n_tls13_server_nst_send with the connection and blocked, in this order  *)
(* (a nonzero result of the first or the third, or a negative result of the  *)
(* second, makes it return -1), and at last                                  *)
(* s2n_stuffer_resize(&handshake.io, 0), the stuffer being at offset 1872 of *)
(* the connection. It returns the sign of that result (0 or -1).             *)
(*                                                                           *)
(* There are two steps. S2N_PSC_PHASE is the statement for a connection that *)
(* is apart from all the regions of the allocator (a model in which the      *)
(* connection is not a live block). The simulation steps through the         *)
(* function; the first three callees are called with the standard simulation *)
(* of utils/s2n_tls.ml (their theorems, simplified by the closed facts of    *)
(* the scope), and s2n_stuffer_resize with the heap tactics of               *)
(* utils/alloc_call.ml (snapshot of the live blocks, rebase of the frame,    *)
(* update at the call). Then the theorem of the spec file is derived from it *)
(* in the manner of alloc_inblock_examples.ml: the block of the connection   *)
(* is carved out of the model, the phase theorem is instantiated at the      *)
(* carved model, and its conclusions are lifted back (the live blocks, their *)
(* contents, the frame).                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_post_handshake_send_callees_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let () = assert
 (map layout ["libs2n_data"; "libs2n_data_size"; "s2n_connection_size";
              "s2n_crypto_parameters_size"; "s2n_connection__handshake__io";
              "s2n_connection__key_update_pending"; "s2n_cipher_suite_size";
              "s2n_record_algorithm_size"; "s2n_cipher_suite__record_alg";
              "s2n_record_algorithm__encryption_limit"] =
  [1016080; 205832; 4280; 952; 1872; 4208; 104; 24; 48; 16]);;

(* ------------------------------------------------------------------------- *)
(* The phase theorem: the statement of the spec file for a connection that   *)
(* is not a live block of the allocator model. The connection is apart from  *)
(* all the regions, only the crypto parameters and the blob of handshake.io  *)
(* are among the live blocks, and the postcondition keeps the contents of    *)
(* all the live blocks but the one that is released.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_PHASE_STMT =
 `!conn cfg tk cpar cs ra lim l data size allocated g fl irc (h:H)
   (cont:int64#num->num) pc returnaddress stackpointer sk regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff tga msf mmf tlsb ea el
   ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\ memmove_contract mmf ea el ev /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word((sk + 208) + 32)),(sk + 208) + 32]
      regions /\
     ALL (nonoverlapping
           (word_sub stackpointer (word((sk + 208) + 32)),(sk + 208) + 32))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size; cfg,4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       conn,s2n_connection_size; cfg,4] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; cfg,4] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size)
                    (word 0,1) /\
     contained (cs,s2n_cipher_suite_size)
               (word(pc + libs2n_data),libs2n_data_size) /\
     contained (ra,s2n_record_algorithm_size)
               (word(pc + libs2n_data),libs2n_data_size) /\
     ~(conn = word 0) /\ ~(cpar = word 0) /\
     MEM (cpar,s2n_crypto_parameters_size) (live h) /\
     ~bit 0 tk /\ tls_num l < val lim /\
     (bit 1 fl
      ==> (data = word 0 ==> size = word 0 /\ allocated = word 0) /\
          (~(data = word 0)
           ==> bit 0 g /\ MEM (data,val allocated) (live h) /\
               ~(allocated = word 0) /\ val size <= val allocated))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_post_handshake_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               word 34 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = word 0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               read (memory :> bytes8(word_add cfg
                      (word s2n_config__use_tickets))) s = tk /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = cpar /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__key_update_pending))) s =
               word 0 /\
               read (memory :> bytes64 cpar) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64(word_add ra
                      (word s2n_record_algorithm__encryption_limit))) s =
               lim /\
               read (memory :> bytelist(word_add cpar
                      (word s2n_crypto_parameters__server_sequence_number),
                      8)) s = l /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               data /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__size)))
                    s = size /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__allocated)))
                    s =
               allocated /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__blob__growable)))
                    s = g /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor)))
                    s = irc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor)))
                    s = irc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__high_water_mark)))
                    s =
               word 0 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__alloced))) s = fl /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               read X0 s = (if bit 1 fl then word 0 else word 0xffffffff) /\
               (~bit 1 fl
                ==> read (memory :> bytes32(word_add tlsb
                           (word tls_s2n_errno))) s =
                    word S2N_ERR_RESIZE_STATIC_STUFFER) /\
               heap_repr (if s2n_psend_freed fl size then free h data else h)
                         s /\
               live (if s2n_psend_freed fl size then free h data else h) =
               (if s2n_psend_freed fl size
                then FILTER (\(q,n). ~(q = data)) (live h) else live h) /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (FILTER (\(q,n). ~(q = data)) (live h)) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               (if s2n_psend_freed fl size then word 0 else data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s =
               (if s2n_psend_freed fl size then word 0 else size) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__allocated)))
                    s =
               (if s2n_psend_freed fl size then word 0 else allocated) /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__blob__growable)))
                    s =
               (if s2n_psend_freed fl size then word 0 else g) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__high_water_mark)))
                    s =
               word 0 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__alloced))) s =
               word_and fl (word 0xfb) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__key_update_pending))) s =
               word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer
                                        (word((sk + 208) + 32)),
                                      (sk + 208) + 32);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__io),40);
                      memory :> bytes(word_add conn
                        (word s2n_connection__key_update_pending),4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;


(* ------------------------------------------------------------------------- *)
(* Helpers for the heap steps. The frame of the function has two memory      *)
(* components (the explicit ranges and MAYCHANGE (MAP .. regions)): the      *)
(* idempotency C ,, C = C that the heap tactics need is built after merging  *)
(* them (a variant of ALLOC_FRAME_IDEMPOT_RULE). Then: the bound of a stack  *)
(* window, the normalization of the stack pointer of a callee, the snapshot  *)
(* of the heap from the assumptions, the conditions of the theorem of a      *)
(* callee, and the arguments of the model.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_PSC_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_PSC_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_PSC_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_PSC_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_PSC_STACK_BOUND = prove
 (`!(sp:int64) sk k a n.
     nonoverlapping (word_sub sp (word sk),sk + k) (a,n) /\ ~(n = 0)
     ==> sk + k <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `sk + k = 0` THEN
  ASM_REWRITE_TAC[LE_0] THEN
  MP_TAC(ISPECL [`2 EXP 64`; `val(word_sub sp (word sk):int64)`;
                 `sk + k:num`; `val(a:int64)`; `n:num`]
                NONOVERLAPPING_IMP_SMALL_2) THEN
  ASM_REWRITE_TAC[GSYM DIMINDEX_64; GSYM nonoverlapping] THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

(* word_sub (word_add x (word c)) (word(y + k)) for numerals c >= k, as      *)
(* word_sub (word_add x (word(c - k))) (word y) or word_sub x (word y)       *)

let S2N_PSC_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;


(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_PSC_SNAPSHOT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hr = el 2 (snd(strip_comb(concl model_th)))
    and lv = el 3 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lth =
      if is_comb blocks && rator blocks = lv &&
         rand blocks = rand(rator(concl hth))
      then [CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth))]
      else [] in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_PSC_SIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

let S2N_PSC_MODEL_ARGS h s =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   h; s];;

let S2N_PSC_FILTER_NONZERO = prove
 (`!regions align heap_repr live alloc free (h:H) s.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> FILTER (\(q,m). ~(q = word 0)) (live h) = live h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP ALLOCATOR_MODEL_LIVE) THEN
  REWRITE_TAC[FILTER_ALL]);;

(* ------------------------------------------------------------------------- *)
(* The code of the function, and the start: the variables, the stack window  *)
(* of sk + 208 + 32 bytes (the frame of the function and below it the        *)
(* windows of the callees, the largest being that of s2n_stuffer_resize) as  *)
(* ALLOC_STACK_TAC takes it, and the hypotheses as assumptions.              *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_post_handshake_send"];;

let S2N_PSC_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `cfg:int64`; `tk:byte`; `cpar:int64`; `cs:int64`;
    `ra:int64`; `lim:int64`; `l:byte list`; `data:int64`; `size:int32`;
    `allocated:int32`; `g:byte`; `fl:byte`; `irc:int32`; `h:H`;
    `cont:int64#num->num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `sk:num`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ALLOC_STACK_TAC;;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the stack windows: a window of k bytes below the stack pointer  *)
(* is contained in one of more bytes, so that what is apart from the larger  *)
(* window is apart from the smaller one, and a field of an object is         *)
(* contained in it.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_CONTAINED_SUB = prove
 (`!(sp:int64) k1 m k2 n.
     k1 <= k2 /\ (k2 - k1) + m <= n /\ k2 < 2 EXP 64
     ==> contained (word_sub sp (word k1),m) (word_sub sp (word k2),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)) =
                (word(k2 - k1):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)):int64 =
      word_sub (word k2) (word k1)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(k2 - k1) MOD 2 EXP 64 = k2 - k1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* the windows of the callees: from the facts about the window of sk' bytes  *)
(* below the stack pointer, those about the smaller window of k bytes        *)

let S2N_PSC_SUBWIN = prove
 (`!(sp:int64) sk k (a:int64) n.
     k <= sk /\ sk < 2 EXP 64 /\
     nonoverlapping (word_sub sp (word sk),sk) (a,n)
     ==> nonoverlapping (word_sub sp (word k),k) (a,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word sk):int64,sk)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_PSC_CONTAINED_SUB THEN ASM_ARITH_TAC;
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]]);;

let S2N_PSC_SUBWIN_ALL = prove
 (`!(sp:int64) sk k (l:(int64#num)list).
     k <= sk /\ sk < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub sp (word sk),sk)) l
     ==> ALL (nonoverlapping (word_sub sp (word k),k)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ALL (nonoverlapping (word_sub sp (word sk),sk)) (l:(int64#num)list)` THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_PSC_SUBWIN THEN
  EXISTS_TAC `sk:num` THEN ASM_REWRITE_TAC[]);;

let S2N_PSC_CONTAINED_FIELD = prove
 (`!(a:int64) j m n.
     j + m <= n /\ n < 2 EXP 64 ==> contained (word_add a (word j),m) (a,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a x) a:int64 = x`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `j MOD 2 EXP 64 = j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The facts before the simulation: the stack pointer of the callees is      *)
(* aligned, the bound of the window, and the facts about the windows of 64,  *)
(* 144 and 192 bytes (those of the callees nst_send, write_records and       *)
(* key_update_send) from those about the window of sk + 208 bytes below the  *)
(* stack pointer (the explicit lists and the regions).                       *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_PREP_TAC =
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 208) + 32 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PSC_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 208 < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `(sk + 208) + 32 <= 2 EXP 64` THEN ARITH_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
    let skbig =
      snd(find (fun (_,th) -> concl th = `sk + 208 < 2 EXP 64`) asl) in
    let sp = `stackpointer:int64` in
    let wins = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),
             Comb(Comb(Const(",",_),
                  Comb(Comb(Const("word_sub",_),sp'),
                       Comb(Const("word",_),skt))),skt')),
             Comb(Comb(Const(",",_),a),n)) when sp' = sp && skt = skt' ->
          skt,th,a,n
      | _ -> fail()) asl
    and walls = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("ALL",_),
             Comb(Const("nonoverlapping",_),
                  Comb(Comb(Const(",",_),
                       Comb(Comb(Const("word_sub",_),sp'),
                            Comb(Const("word",_),skt))),skt'))),l)
          when sp' = sp && skt = skt' -> skt,th,l
      | _ -> fail()) asl in
    let facts = flat(map (fun k ->
      let kt = mk_small_numeral k in
      let kle skt = EQT_ELIM(NUM_REDUCE_CONV
        (mk_binop `(<=):num->num->bool` kt skt)) in
      ignore kle;
      let kle skt = ARITH_RULE(mk_binop `(<=):num->num->bool` kt skt) in
      map (fun (skt,th,a,n) ->
        MP (SPECL [sp; skt; kt; a; n] S2N_PSC_SUBWIN)
           (CONJ (kle skt) (CONJ skbig th))) wins @
      map (fun (skt,th,l) ->
        MP (SPECL [sp; skt; kt; l] S2N_PSC_SUBWIN_ALL)
           (CONJ (kle skt) (CONJ skbig th))) walls) [64; 144; 192]) in
    MAP_EVERY ASSUME_TAC facts);;

(* ------------------------------------------------------------------------- *)
(* The preserved registers (those that the function saves: x29, x19, x20),   *)
(* the facts of the memory that the callees read, and the initial state.     *)
(* ------------------------------------------------------------------------- *)
let S2N_PSC_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_PSC_START_TAC =
  S2N_PSC_VALS_TAC THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20`;;

(* ------------------------------------------------------------------------- *)
(* The facts about the memory that the callees read, before the first store: *)
(* the crypto parameters (a live block) are apart from whatever the regions  *)
(* are apart from, and the fields of the cipher suite cs and of the record   *)
(* algorithm ra (objects in the data of the image) from what the data is     *)
(* apart from.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_CPAR_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let allth = find (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),f),_) ->
          can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "contained")) f
      | _ -> false) ths in
    let memth = find (fun th ->
      concl th = `MEM (cpar:int64,s2n_crypto_parameters_size)
                  ((live:H->(int64#num)list) (h:H))`) ths in
    let th1 = SPEC `(cpar:int64,s2n_crypto_parameters_size)`
                (REWRITE_RULE[GSYM ALL_MEM] allth) in
    let th2 = CONV_RULE(ONCE_DEPTH_CONV GEN_BETA_CONV)
                (MP th1 memth) in
    let eth = th2 in
    let facts = mapfilter (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),
             Var("regions",_)) ->
          MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ eth th)
      | _ -> fail()) ths in
    MAP_EVERY ASSUME_TAC (eth::facts));;

let S2N_PSC_STATIC_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let fields = [`cs:int64`,48,8,104; `ra:int64`,16,8,24] in
    let facts = flat(map (fun (x,j,m,n) ->
      let cth = find (fun th ->
        match concl th with
          Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),x'),_)),_)
            -> x' = x
        | _ -> false) ths in
      let d = rand(concl cth) in
      let fth = SPECL [x; mk_small_numeral j; mk_small_numeral m;
                       mk_small_numeral n] S2N_PSC_CONTAINED_FIELD in
      let fth' = MP fth (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl fth)))) in
      let th2 = MATCH_MP CONTAINED_TRANS (CONJ fth' cth) in
      mapfilter (fun th ->
        match concl th with
          Comb(Comb(Const("nonoverlapping",_),r),d') when d' = d ->
            MATCH_MP CONTAINED_NONOVERLAPPING (CONJ th2 th)
        | _ -> fail()) ths) fields) in
    MAP_EVERY ASSUME_TAC facts);;

let S2N_PSC_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_PSC_SNAPSHOT_TAC `s0:armstate` THEN
  MP_TAC(SPECL (S2N_PSC_MODEL_ARGS `h:H` `s0:armstate`)
               S2N_PSC_FILTER_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  S2N_PSC_CPAR_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `read (memory :> bytes8 (word_add cfg (word 0))) s0 = tk`
    then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th) else NO_TAC);;


let S2N_PSC_NONZERO = prove
 (`!(x:int64) n. 0 < n /\ nonoverlapping (x,n) (word 0,1) ==> ~(x = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[nonoverlapping_modulo; NOT_CLAUSES] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN ASM_REWRITE_TAC[CONG_REFL] THEN
  ARITH_TAC);;

(* cs and ra are not NULL: they are objects in the data of the image         *)

let S2N_PSC_STATIC_NZ_TAC =
  MAP_EVERY (fun (x,n) ->
    SUBGOAL_THEN (mk_neg(mk_eq(x,`word 0:int64`))) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PSC_NONZERO THEN EXISTS_TAC n THEN CONJ_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `(word(pc + 1016080):int64,205832)` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC])
   [`cs:int64`,`104`; `ra:int64`,`24`];;

(* ------------------------------------------------------------------------- *)
(* Frames of the heap steps: the subsumption of a frame by that of the goal  *)
(* (copies of the tactics of utils/alloc_call.ml that accept the frame of    *)
(* this function, with the idempotency of S2N_PSC_FRAME_IDEMPOT_RULE), and   *)
(* the rebase of the goal to the state after a call.                         *)
(* ------------------------------------------------------------------------- *)

(* a region in the free part of a buffer is contained in the buffer *)
let S2N_PSC_CONTAINED_TAIL = prove
 (`!(a:int64) m n. m <= n ==> contained (word_add a (word m),n - m) (a,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `m + i:num` THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]]);;

let S2N_PSC_ARITH_TAC =
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let c = concl th in
      (is_binary "<" c || is_binary "<=" c) && type_of(lhand c) = `:num`)))
    THEN ARITH_TAC));;

let S2N_PSC_SUBSUMED_LEAF_TAC =
  let mem_gen norm ctac =
    (if norm then CONV_TAC S2N_STACK_ADDR_CONV else ALL_TAC) THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN ctac in
  let mem_tac =
    mem_gen false (REWRITE_TAC[GSYM contained] THEN
                   (ALLOC_CONTAINED_TAC ORELSE
                    (MATCH_MP_TAC S2N_PSC_CONTAINED_TAIL THEN
                     FIRST_ASSUM ACCEPT_TAC) ORELSE
                    (MATCH_MP_TAC S2N_PSC_CONTAINED_SUB THEN
                     S2N_PSC_ARITH_TAC))) ORELSE
    mem_gen true CONTAINED_TAC in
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
let S2N_PSC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_PSC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

(* the frame at the end of a path (up to the post) *)
let S2N_PSC_FRAME_TAC =
  S2N_PSC_IDEMPOT_TAC THEN
  W(fun (asl,w) ->
    let sv = rand w in
    GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
    W(fun (asl,w) ->
      let fsv = rand w in
      let f = rator(rator fsv) and sb = rand(rator fsv) in
      let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
      let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
      let t = rator(rator(concl tr_th)) in
      let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                          S2N_PSC_SUBSUMED_TAC idem_th) in
      CONJ_TAC THENL
       [ALL_TAC;
        ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]));;
let S2N_PSC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_PSC_SUBSUMED_TAC idem_th) in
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


(* ------------------------------------------------------------------------- *)
(* The calls of the callees without the allocator: the standard simulation   *)
(* of utils/s2n_tls.ml for the theorem simplified by the closed facts.       *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_VAL8 = prove
 (`val(word 34:byte) = 34 /\ val(word 0:int32) = 0`,
  CONJ_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

let S2N_PSC_SIMS simps (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try REWRITE_RULE simps (SPECL ilist subth) with Failure _ ->
        failwith "S2N_PSC_SIMS: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      (NONOVERLAPPING_TAC ORELSE
       (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
       (DISJ2_TAC THEN NONOVERLAPPING_TAC));
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "S2N_PSC_SIMS: could not discharge the precondition"));;

let S2N_PSC_SIMPS =
  [VAL_WORD_0; ARITH_EQ; ARITH_LT; ARITH_LE; ADD_CLAUSES; LE_0; LE_REFL;
   WORD_ADD_0; SUB_0; CONJUNCT1 S2N_PSC_VAL8; CONJUNCT2 S2N_PSC_VAL8];;

let S2N_PSC_PHWE k =
  S2N_PSC_SIMS S2N_PSC_SIMPS
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PSC_EXEC,
    S2N_POST_HANDSHAKE_WRITE_RECORDS_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `irc:int32`; `fl:byte`; `pc:num`; `read X30 s`;
    `read SP s`] k;;

let S2N_PSC_KUSG k =
  S2N_PSC_SIMS S2N_PSC_SIMPS
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PSC_EXEC,
    S2N_KEY_UPDATE_SEND_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `cpar:int64`; `cs:int64`; `ra:int64`; `lim:int64`;
    `l:byte list`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_PSC_NST k =
  S2N_PSC_SIMS S2N_PSC_SIMPS
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PSC_EXEC,
    S2N_TLS13_SERVER_NST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `read X1 s`; `word 34:byte`; `word 0:int32`; `cfg:int64`;
    `tk:byte`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* ------------------------------------------------------------------------- *)
(* The call of a callee with the allocator: the call of the function of      *)
(* subth after the bl at step n - 1, with the arguments ilist of subth (in   *)
(* which s is the state before the call): the snapshot of the heap and the   *)
(* frame, ptac for what the call needs of the assumptions, the big step, and *)
(* the update of the snapshot at the state after the call.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_SUB_TAC_WITH ptac (execth,subth) =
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
    let th0 = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                (SPECL ilist subth) in
    S2N_PSC_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    ptac THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [VAL_WORD_0; LE_0; C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                   ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_PSC_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_PSC_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_PSC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_PSC_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_PSC_FINAL_STATE_TAC sv =
  S2N_PSC_IDEMPOT_TAC THEN ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  S2N_PSC_FRAME_TAC;;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_stuffer_resize(&handshake.io, 0): the theorem for n = 0   *)
(* and the allocator's answer for malloc(0) as p and h1 (which it does not   *)
(* use); the contents of the blob at the call are the ghost v.               *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_RESIZE_ZERO =
  let th = SPEC_ALL S2N_STUFFER_RESIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 = INST [`word 0:int32`,`n:int32`;
                  `FST((alloc:H->num->int64#H) h 0)`,`p:int64`;
                  `SND((alloc:H->num->int64#H) h 0)`,`h1:H`] th in
  let th2 = REWRITE_RULE[VAL_WORD_0; PAIR] th1 in
  GENL [`stuffer:int64`; `data:int64`; `size:int32`; `allocated:int32`;
        `g:byte`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `v:num`;
        `h:H`; `cont:int64#num->num`; `pc:num`; `returnaddress:int64`;
        `stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
        `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] th2;;

let S2N_PSC_ALL_FILTER = prove
 (`!P Q (l:A list). ALL P l ==> ALL P (FILTER Q l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
  MESON_TAC[]);;

(* the 32-bit register Wn of the state s (from the 64-bit one of the step)   *)

let S2N_PSC_W_TAC n v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN
     (mk_eq(mk_comb(parse_term
        (Printf.sprintf "read W%d:armstate->int32" n),s),v))
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; WORD_ZX_0] THEN
      TRY(CONV_TAC WORD_REDUCE_CONV);
      ALL_TAC]);;

(* the contents of the blocks other than the blob of handshake.io at s      *)

let S2N_PSC_FILTER_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let stm = subst [s,`s:armstate`]
      `ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
           (FILTER (\(q:int64,m:num). ~(q = data))
                   ((live:H->(int64#num)list) (h:H)))` in
    SUBGOAL_THEN stm ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PSC_ALL_FILTER THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]);;

(* the blocks after the release are in the owned regions (for the snapshot) *)

let S2N_PSC_FILTER_EX_TAC =
  SUBGOAL_THEN
   `ALL (\b. EX (contained b) regions)
        (FILTER (\(q:int64,m:num). ~(q = data))
                ((live:H->(int64#num)list) (h:H)))` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PSC_ALL_FILTER THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let S2N_PSC_RESIZE_SIZE sz k =
  S2N_PSC_W_TAC 1 `word 0:int32` THEN
  S2N_PSC_FILTER_EX_TAC THEN
  S2N_PSC_SUB_TAC_WITH S2N_PSC_FILTER_TAC (S2N_PSC_EXEC,S2N_PSC_RESIZE_ZERO)
   [`word_add conn (word 1872):int64`; `data:int64`; sz;
    `allocated:int32`; `g:byte`; `word 0:int32`; `word 0:int32`;
    `word 0:int32`; `word_and fl (word 251):byte`;
    subst [sz,`size:int32`]
     `read (memory :> bytes(data,val(size:int32))) s`; `h:H`;
    `cont:int64#num->num`; `pc:num`; `read X30 s`; `read SP s`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `fm:int64`; `ff:int64`; `sk:num`; `tga:int64`;
    `msf:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] k;;

let S2N_PSC_RESIZE k = S2N_PSC_RESIZE_SIZE `size:int32` k;;

(* ------------------------------------------------------------------------- *)
(* The facts for the call of s2n_stuffer_resize: the flags after the wipe    *)
(* (the tainted bit clear, the others as before), the stuffer is not at the  *)
(* address 0.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_PRERESIZE_TAC =
  SUBGOAL_THEN `~bit 2 (word_and (fl:byte) (word 251))` ASSUME_TAC THENL
   [BITBLAST_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `bit 1 (word_and (fl:byte) (word 251)) <=> bit 1 fl`
   ASSUME_TAC THENL [BITBLAST_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1872):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PSC_NONZERO THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[ARITH] THEN NONOVERLAPPING_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The end of the path in which the blob is released: the fields of the      *)
(* blob from its 24 zero bytes.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_BYTES64_ZERO = prove
 (`!(a:int64) k s.
     read (memory :> bytes64 (word_add a (word k))) s = word 0
     ==> read (memory :> bytes32 (word_add a (word k))) s = word 0 /\
         read (memory :> bytes32 (word_add a (word(k + 4)))) s = word 0 /\
         read (memory :> bytes8 (word_add a (word k))) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes8; bytes32; bytes64; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN `word_add (a:int64) (word(k + 4)) =
                word_add (word_add a (word k)) (word 4)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]; ALL_TAC] THEN
  SPEC_TAC(`word_add (a:int64) (word k)`,`b:int64`) THEN
  SPEC_TAC(`read memory (s:armstate)`,`m:int64->byte`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `read (bytes(b:int64,8)) m = 0` ASSUME_TAC THENL
   [UNDISCH_TAC `word(read (bytes(b:int64,8)) m):int64 = word 0` THEN
    MP_TAC(ISPECL [`b:int64`; `8`; `m:int64->byte`] READ_BYTES_BOUND) THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`b:int64`; `8`; `4`; `m:int64->byte`] READ_BYTES_MOD);
    MP_TAC(ISPECL [`b:int64`; `8`; `4`; `m:int64->byte`] READ_BYTES_DIV);
    MP_TAC(ISPECL [`b:int64`; `8`; `1`; `m:int64->byte`] READ_BYTES_MOD)] THEN
  ASM_REWRITE_TAC[MOD_0; DIV_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;

let S2N_PSC_BLOB_ZERO = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,24)) s = 0
     ==> read (memory :> bytes64 a) s = word 0 /\
         read (memory :> bytes32 (word_add a (word 8))) s = word 0 /\
         read (memory :> bytes32 (word_add a (word 12))) s = word 0 /\
         read (memory :> bytes8 (word_add a (word 16))) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_READ_BYTES24] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `val(read (memory :> bytes64 (a:int64)) (s:armstate)) = 0 /\
    val(read (memory :> bytes64 (word_add a (word 8))) s) = 0 /\
    val(read (memory :> bytes64 (word_add a (word 16))) s) = 0`
  MP_TAC THENL
   [UNDISCH_TAC
     `val(read (memory :> bytes64 (a:int64)) (s:armstate)) +
      2 EXP 64 * val(read (memory :> bytes64 (word_add a (word 8))) s) +
      2 EXP 128 * val(read (memory :> bytes64 (word_add a (word 16))) s)
      = 0` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_EQ_0] THEN STRIP_TAC THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV)
          (ISPECL [`a:int64`; `8`; `s:armstate`] S2N_PSC_BYTES64_ZERO)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `16`; `s:armstate`] S2N_PSC_BYTES64_ZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_PSC_BLOB_TAC =
  W(fun (asl,w) ->
    let facts = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("=",_),
             Comb(Comb(Const("read",_),
                  Comb(Comb(Const(":>",_),Const("memory",_)),
                       Comb(Const("bytes",_),
                            Comb(Comb(Const(",",_),a),n)))),_)),z)
          when n = `24` && z = `0` ->
          CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
            (MATCH_MP S2N_PSC_BLOB_ZERO th)
      | _ -> fail()) asl in
    MAP_EVERY STRIP_ASSUME_TAC facts);;

(* ------------------------------------------------------------------------- *)
(* The three cases of the last call: the stuffer is growable and its size is *)
(* not 0 (the blob is released), the size is 0 (nothing changes), the        *)
(* stuffer is not growable (the error).                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_TAIL_TAC =
  ARM_STEPS_TAC S2N_PSC_EXEC (28--32) THEN
  S2N_PSC_FINAL_STATE_TAC `s32:armstate` THEN
  TRY S2N_PSC_BLOB_TAC THEN REWRITE_TAC[s2n_psend_freed] THEN
  ASM_REWRITE_TAC[];;

let S2N_PSC_A2_TAC = S2N_PSC_RESIZE 27 THEN S2N_PSC_TAIL_TAC;;

let S2N_PSC_A1_TAC =
  FIRST_X_ASSUM(fun th ->
    if concl th = `size:int32 = word 0` then SUBST_ALL_TAC th else NO_TAC) THEN
  S2N_PSC_RESIZE_SIZE `word 0:int32` 27 THEN S2N_PSC_TAIL_TAC;;

let S2N_PSC_C_TAC = S2N_PSC_RESIZE 27 THEN S2N_PSC_TAIL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The phase theorem.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_PSC_PHASE = prove
 (S2N_PSC_PHASE_STMT,
  S2N_PSC_INTRO_TAC THEN S2N_PSC_PREP_TAC THEN S2N_PSC_STATIC_TAC THEN
  S2N_PSC_STATIC_NZ_TAC THEN S2N_PSC_START_TAC THEN S2N_PSC_INIT_TAC THEN
  ARM_STEPS_TAC S2N_PSC_EXEC (1--11) THEN S2N_PSC_PHWE 12 THEN
  ARM_STEPS_TAC S2N_PSC_EXEC (13--16) THEN S2N_PSC_KUSG 17 THEN
  ARM_STEPS_TAC S2N_PSC_EXEC (18--21) THEN S2N_PSC_NST 22 THEN
  ARM_STEPS_TAC S2N_PSC_EXEC (23--26) THEN S2N_PSC_PRERESIZE_TAC THEN
  ASM_CASES_TAC `bit 1 (fl:byte)` THENL
   [FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `bit 1 (fl:byte)`
      then STRIP_ASSUME_TAC(MP th (ASSUME `bit 1 (fl:byte)`))
      else NO_TAC) THEN
    ASM_CASES_TAC `size:int32 = word 0` THENL
     [S2N_PSC_A1_TAC; S2N_PSC_A2_TAC];
    S2N_PSC_C_TAC]);;

(* ========================================================================= *)
(* Step 2: the theorem of the spec file from the phase theorem. The block of *)
(* the connection (conn,4280) is carved out of the model of the allocator    *)
(* (alloc_ib_carve, alloc_ib_repr, alloc_ib_live of utils/alloc_inblock.ml), *)
(* as in S2N_IB_FREE_BLOCK of alloc_inblock_examples.ml: the model with the  *)
(* block carved out and the contracts that follow from the ones given for    *)
(* the model (ALLOC_IB_MODEL, ALLOC_IB_MALLOC_CARVE, ALLOC_IB_FREE_CARVE)    *)
(* are those of the phase theorem, whose statement then follows with the     *)
(* connection apart from all the regions. What is left is to lift its        *)
(* conclusions back: the live blocks after the call (the model's own axiom   *)
(* for free gives the list), their contents (the block of the connection is  *)
(* the block before with the 40 bytes of handshake.io replaced, by           *)
(* ALLOC_IB_BLOCK_SPLICE: the bytes of the block outside the stuffer are as  *)
(* before, the 4 bytes of the flag word because they are 0 before and after, *)
(* the others because the frame of the carved model does not contain them),  *)
(* and the frame (the carved regions are among the regions).                 *)
(* 4280 is s2n_connection_size, 952 s2n_crypto_parameters_size, 1872 the     *)
(* offset of handshake.io and 4208 that of the flag word key_update_pending  *)
(* (checked at the beginning of this file).                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Lemmas: the frame as one list of ranges (four ranges), and a 32-bit field *)
(* that is 0 before and after is the same bytes.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_PSI_FRAME_LIST4 = prove
 (`!(R1:armstate->armstate->bool) R2 a1 a2 a3 a4 L.
        R1 ,, R2 ,,
        MAYCHANGE [memory :> bytes a1; memory :> bytes a2;
                   memory :> bytes a3; memory :> bytes a4] ,,
        MAYCHANGE (MAP (\r. memory :> bytes r) L) =
        (R1 ,, R2) ,,
        MAYCHANGE (MAP (\r. memory :> bytes r)
                       (CONS a1 (CONS a2 (CONS a3 (CONS a4 L)))))`,
  REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC]);;

let S2N_PSI_BYTES32_ZERO = prove
 (`!(a:int64) s. read (memory :> bytes32 a) s = word 0 <=>
                 read (memory :> bytes(a,4)) s = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; READ_COMPONENT_COMPOSE; BYTES32_WBYTES;
              VAL_READ_WBYTES; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_PSI_FLAG_SAME = prove
 (`!(a:int64) s s'.
        read (memory :> bytes32 a) s' = word 0 /\
        read (memory :> bytes32 a) s = word 0
        ==> read (memory :> bytes(a,4)) s' = read (memory :> bytes(a,4)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_PSI_BYTES32_ZERO] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Facts of the hypotheses that the carved model needs: the crypto           *)
(* parameters are a live block other than the connection (the sizes differ), *)
(* and so is the blob of handshake.io when it is released (it is not the     *)
(* connection: a hypothesis of the statement).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_PSI_SIZES_TM =
  `ALL (\(q:int64,m:num). q = (conn:int64) ==> m = 4280)
       ((live:H->(int64#num)list) (h:H))`;;

let S2N_PSI_CPAR_TAC =
  REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(cpar:int64,952)` o
    REWRITE_RULE[GSYM ALL_MEM] o
    check (fun th -> concl th = S2N_PSI_SIZES_TM)) THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[ARITH_EQ];;

let S2N_PSI_DATA_TAC =
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `bit 1 (fl:byte)`
    then STRIP_ASSUME_TAC(MP th (ASSUME `bit 1 (fl:byte)`)) else NO_TAC) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(data:int64 = word 0)`
      then STRIP_ASSUME_TAC(MP th (ASSUME `~(data:int64 = word 0)`))
      else NO_TAC) THEN
    REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* The start: the hypotheses and the precondition at the state s0 as         *)
(* assumptions; the facts that the connection (a live block) is apart from   *)
(* what the regions are apart from, in both orientations (ALLOC_IB_INSIDE_   *)
(* APART); the facts of the live blocks.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_PSI_START_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALLPAIRS; ALL]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)));;

let S2N_PSI_SYM_TAC =
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),
                  Comb(Comb(Const(",",_),a),_)),_)
        when a = `conn:int64` ->
          ASSUME_TAC(ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th)
      | _ -> ALL_TAC) ths);;

let S2N_PSI_FACTS_TAC =
  SUBGOAL_THEN `0 < 4280` ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `conn:int64`; `4280`]
    ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (conn:int64,4280))
     [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
      ea,el; tlsb,libs2n_tls_size;
      word_sub stackpointer (word((sk + 208) + 32)),(sk + 208) + 32]`
  MP_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_INSIDE_APART THEN
    MAP_EVERY EXISTS_TAC [`conn:int64`; `4280`; `regions:(int64#num)list`] THEN
    ASM_REWRITE_TAC[CONTAINED_REFL; ALLPAIRS; ALL];
    REWRITE_TAC[ALL] THEN STRIP_TAC] THEN
  S2N_PSI_SYM_TAC THEN
  SUBGOAL_THEN `nonoverlapping (conn:int64,4280) (cfg,4)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The phase theorem at the carved model: the 11 conjuncts of its            *)
(* antecedent that the assumptions do not give (the model and its contracts, *)
(* the apartness of the connection from the carved regions and from the      *)
(* rest, the connection not NULL, the crypto parameters and the blob of      *)
(* handshake.io among the live blocks other than the connection).            *)
(* ------------------------------------------------------------------------- *)

let S2N_PSI_INST_TAC =
  MP_TAC(SPECL
   [`conn:int64`; `cfg:int64`; `tk:byte`; `cpar:int64`; `cs:int64`;
    `ra:int64`; `lim:int64`; `l:byte list`; `data:int64`; `size:int32`;
    `allocated:int32`; `g:byte`; `fl:byte`; `irc:int32`; `h:H`;
    `cont:int64#num->num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `sk:num`;
    `alloc_ib_carve conn 4280 regions`; `align:num`;
    `alloc_ib_repr (heap_repr:H->armstate->bool) live conn 4280`;
    `alloc_ib_live (live:H->(int64#num)list) conn`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`]
   S2N_PSC_PHASE) THEN ASM_REWRITE_TAC[] THEN ANTS_TAC;;

let S2N_PSI_HYPS_TAC =
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_MODEL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_MALLOC_CARVE THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `free:H->int64->H`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_FREE_CARVE THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_CARVE_ALLPAIRS THEN
    ASM_REWRITE_TAC[ALLPAIRS; ALL];
    REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_CARVE_INSIDE THEN
    ASM_REWRITE_TAC[CONTAINED_REFL];
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC;
    S2N_PSI_CPAR_TAC;
    S2N_PSI_DATA_TAC];;

(* ------------------------------------------------------------------------- *)
(* The conclusion of the phase theorem at the state s1, lifted: the          *)
(* precondition at s0 for the carved model (the contents of the blocks other *)
(* than the connection), the other assumptions from the instance, and what   *)
(* is left of the postcondition.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_PSI_RUN_TAC =
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[alloc_ib_repr; alloc_ib_live] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_PSC_ALL_FILTER THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s1:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[alloc_ib_repr] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The live blocks after the call: if the blob is released (the stuffer is   *)
(* growable and its size is not 0) it is a live block, and the free axiom of *)
(* the model gives the list.                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_PSI_LIVE_TAC =
  ASM_CASES_TAC `s2n_psend_freed fl size` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_psend_freed] o
    check (fun th -> concl th = `s2n_psend_freed fl size`)) THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `bit 1 (fl:byte)`
    then STRIP_ASSUME_TAC(MP th (ASSUME `bit 1 (fl:byte)`)) else NO_TAC) THEN
  ASM_CASES_TAC `data:int64 = word 0` THENL
   [FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `data:int64 = word 0`
      then STRIP_ASSUME_TAC(MP th (ASSUME `data:int64 = word 0`))
      else NO_TAC) THEN
    CONTR_TAC(MP (NOT_ELIM(ASSUME `~(size:int32 = word 0)`))
                 (ASSUME `size:int32 = word 0`));
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(data:int64 = word 0)`
      then STRIP_ASSUME_TAC(MP th (ASSUME `~(data:int64 = word 0)`))
      else NO_TAC) THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
      (REWRITE_RULE[allocator_model] (ASSUME ALLOC_IB_MODEL_TM)))))) THEN
    EXISTS_TAC `s0:armstate` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `val(allocated:int32)` THEN ASM_REWRITE_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* The frame of the statement from that of the phase theorem at the carved   *)
(* model: its ranges, as one list (S2N_PSI_FRAME_LIST), and the carved       *)
(* regions are among the regions (ALLOC_IB_FRAME_WEAKEN).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_PSI_FRAME_LIST =
 `CONS (word_sub stackpointer (word((sk + 208) + 32)):int64,
        (sk + 208) + 32)
   (CONS (tlsb:int64,libs2n_tls_size)
    (CONS (word_add conn (word s2n_connection__handshake__io):int64,40)
     (CONS (word_add conn
             (word s2n_connection__key_update_pending):int64,4)
      (alloc_ib_carve conn 4280 regions))))`;;

let S2N_PSI_FRAME_TAC =
  REWRITE_TAC[S2N_PSI_FRAME_LIST4] THEN
  MATCH_MP_TAC ALLOC_IB_FRAME_WEAKEN THEN
  EXISTS_TAC S2N_PSI_FRAME_LIST THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:int64` THEN REWRITE_TAC[EX] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC ALLOC_IB_EX_CARVE_REGIONS THEN
    MAP_EVERY EXISTS_TAC [`conn:int64`; `4280`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM S2N_PSI_FRAME_LIST4] THEN FIRST_ASSUM ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection's block that are not in the stuffer are as    *)
(* before: those of the flag word because its 32 bits are 0 before and       *)
(* after, the others because the frame of the carved model (the window, the  *)
(* thread-local block, the stuffer, the flag word, the carved regions) does  *)
(* not contain them.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_PSI_KEEPS_TAC =
  X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `contained (x:int64,1)
      (word_add conn (word s2n_connection__key_update_pending),4)` THENL
   [MATCH_MP_TAC ALLOC_IB_READ_BYTES_BYTE THEN
    MAP_EVERY EXISTS_TAC
     [`word_add conn (word s2n_connection__key_update_pending):int64`;
      `4`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_PSI_FLAG_SAME THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_FRAME_KEEPS THEN
    EXISTS_TAC
     `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18]` THEN
    EXISTS_TAC S2N_PSI_FRAME_LIST THEN
    CONJ_TAC THENL [ACCEPT_TAC ALLOC_IB_REGS_X18_PRESERVE_MEMORY; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM S2N_PSI_FRAME_LIST4] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EX; DE_MORGAN_THM] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ALLOC_IB_BYTE_APART THEN
      MAP_EVERY EXISTS_TAC [`conn:int64`; `4280`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALLOC_IB_BYTE_APART THEN
      MAP_EVERY EXISTS_TAC [`conn:int64`; `4280`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALLOC_IB_BLOCK_NOT_CARVED THEN ASM_REWRITE_TAC[]]];;

(* ------------------------------------------------------------------------- *)
(* The contents of the live blocks other than the blob that is released: the *)
(* connection's block is the spliced one, the others are kept (those of the  *)
(* postcondition of the phase theorem, for the blocks other than the         *)
(* connection).                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PSI_ALL_P c =
  is_comb c && is_comb(rator c) && is_const(rator(rator c)) &&
  fst(dest_const(rator(rator c))) = "ALL";;

let S2N_PSI_PRE_BLOCKS_P th =
  let c = concl th in
  S2N_PSI_ALL_P c && free_in `s0:armstate` c;;

let S2N_PSI_POST_BLOCKS_P th =
  let c = concl th in
  S2N_PSI_ALL_P c && free_in `s1:armstate` c &&
  can (find_term (fun t -> is_const t && fst(dest_const t) = "alloc_ib_live"))
      c;;

let S2N_PSI_MEM_QM_P =
  let qm = `(q:int64,m:num)` in
  fun th ->
    let c = concl th in
    is_comb c && is_comb(rator c) &&
    (match rator(rator c) with Const("MEM",_) -> true | _ -> false) &&
    lhand c = qm;;

let S2N_PSI_BLOCKS_TAC =
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV GEN_BETA_CONV) o
                REWRITE_RULE[MEM_FILTER] o check S2N_PSI_MEM_QM_P) THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && is_pair(lhs c)
      then MAP_EVERY SUBST_ALL_TAC (CONJUNCTS(REWRITE_RULE[PAIR_EQ] th))
      else NO_TAC) THEN
    SUBGOAL_THEN
     `read (memory :> bytes(conn:int64,4280)) s0 =
      (cont:int64#num->num)(conn,4280)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `(conn:int64,4280)` o
        REWRITE_RULE[GSYM ALL_MEM] o check S2N_PSI_PRE_BLOCKS_P) THEN
      CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; `4280`;
                  `(s2n_connection__handshake__io:num)`; `40`;
                  `s0:armstate`; `s1:armstate`] ALLOC_IB_BLOCK_SPLICE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ARITH_TAC; CONV_TAC NUM_REDUCE_CONV; S2N_PSI_KEEPS_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(q:int64 = conn)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(q:int64,m:num)` o
        REWRITE_RULE[GSYM ALL_MEM] o
        check (fun th -> concl th = S2N_PSI_SIZES_TM)) THEN
      CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~((q:int64,m:num) = (conn,4280))` THEN
      ASM_REWRITE_TAC[PAIR_EQ];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(q:int64,m:num)` o
      REWRITE_RULE[GSYM ALL_MEM] o check S2N_PSI_POST_BLOCKS_P) THEN
    REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_POST_HANDSHAKE_SEND_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_POST_HANDSHAKE_SEND_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_PSI_START_TAC THEN S2N_PSI_FACTS_TAC THEN S2N_PSI_INST_TAC THENL
   [S2N_PSI_HYPS_TAC;
    S2N_PSI_RUN_TAC THEN CONJ_TAC THENL
     [CONJ_TAC THENL [S2N_PSI_LIVE_TAC; S2N_PSI_BLOCKS_TAC];
      S2N_PSI_FRAME_TAC]]);;
