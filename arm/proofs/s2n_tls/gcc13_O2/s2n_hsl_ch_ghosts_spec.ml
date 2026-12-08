(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* GHOST EXTRACTION for the lift of the handler of the ClientHello           *)
(* (s2n_establish_session, message type 1): package D1 of the lift of        *)
(* s2n_hsl_ch_spec.ml.                                                       *)
(*                                                                           *)
(* WHAT THIS FILE STATES. The lift applies the statement of                  *)
(* s2n_establish_session (s2n_establish_session_gen_spec.ml, B3) at the      *)
(* entry state s0 of the handler, with the call of s2n_client_hello_recv     *)
(* discharged by S2N_CHV2_ES_CHR_DISCHARGE (B4), whose hypotheses are about  *)
(* the variables of the statement of s2n_client_hello_recv                   *)
(* (s2n_client_hello_recv_gen_spec.ml, B2: 173 variables, 79 conjuncts of    *)
(* the antecedent, 102 of the precondition). The ghosts of these statements  *)
(* are the contents of memory at s0 (and parameters of the contract) and     *)
(* the lift must show, from the invariant at s0 (the antecedent of the       *)
(* contract S2N_HSL_CH_RECV_CONTRACT of s2n_hsl_ch_spec.ml unfolded through  *)
(* s2n_hs_recv_contract_rep), every conjunct of the antecedent and of the    *)
(* precondition of the chain. This file generates, from the statements       *)
(* themselves, the lemmas that say so:                                       *)
(*  - S2N_HSL_CH_INV: the invariant at s0 as one predicate (the numeric      *)
(*    antecedent, the antecedent and the precondition of the contract,       *)
(*    77 arguments), defined from the statement of the contract;             *)
(*  - the ghost equations GH (87 conjuncts f s0 = g) and ESGH (the ghost of  *)
(*    s2n_establish_session): what the instance reads from the state (the    *)
(*    pairs s2n_hsl_ch_ghost_pairs, used by s2n_hsl_ch_instance.ml);         *)
(*  - 24 group lemmas for the conjuncts of s2n_client_hello_recv (B01 to     *)
(*    B79P: for each group the antecedent INV /\ GH, the conclusion the      *)
(*    conjuncts), 7 for those of s2n_establish_session (EA01 to EA13), the   *)
(*    existence of the witnesses of the map of the configuration (MAPEX)    *)
(*    and the interface of the callbacks CB (the contracts of the           *)
(*    extensions and of the key exchange at the explicit summaries R E mb    *)
(*    mw' merr wo wl, for the proofs of the callbacks);                      *)
(*  - the assembled lemmas S2N_HSL_CH_CHR_ANTPRE (the whole antecedent and   *)
(*    precondition of s2n_client_hello_recv at the entry, with the           *)
(*    witnesses chosen), S2N_HSL_CH_ES_ANTPRE (the antecedent and the        *)
(*    precondition of s2n_establish_session but for the predicates of the    *)
(*    call) and S2N_HSL_CH_ESD (the 13 hypotheses of S2N_ESGD_DISCHARGE_STMT *)
(*    and the predicate P of the discharge at s0, for the same witnesses).   *)
(*                                                                           *)
(* THE SUBSTITUTION. The variables of the chain that are not ghosts are      *)
(* replaced by terms of the invariant: the addresses of the library          *)
(* functions (imp "name"), the stack pointer of the chain (the one of the    *)
(* contract minus 128: the frames of s2n_establish_session, of               *)
(* s2n_client_hello_recv and of s2n_process_client_hello), the decoder of    *)
(* AWS-LC's region ko := S2N_HSL_CH_KO aeadv blkv cipv pkv ro (the tuple of  *)
(* the decoders that the chain keeps, the type variable K of the chain       *)
(* statements instantiated with the product type), the carved model          *)
(* (s2n_hsee_carves of the connection and of the configuration, the heap     *)
(* representation and the live blocks likewise), the policy, the block of    *)
(* the raw message (alloc), the decoded hello (S2N_HSL_CH_HELLO of the       *)
(* message), the flags byte of the hello. The witnesses that the lift        *)
(* chooses are the eight of the map of the configuration (from s2n_int_map); *)
(* the relations of the callbacks of the extensions (R E mb mw' merr) and    *)
(* the ranges wo wl are explicit: the summaries S2N_KT_RS (at the data of    *)
(* the extensions of the decoded hello, the curves of the policy with their  *)
(* share sizes cvsz and nids cvnid, read from memory), S2N_KT_ES,            *)
(* S2N_KT_MB, S2N_KT_MW, S2N_KT_MERR, S2N_KT_WO and S2N_KT_WL of             *)
(* s2n_chv2_kt_spec.ml.                                                      *)
(*                                                                           *)
(* The lemmas are bound as functions (fun () -> theorem) so that loading     *)
(* does not print their statements; the statements are S2N_HSL_CH_*_STMT.    *)
(* The proofs are in s2n_hsl_ch_ghosts_proof.ml.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_carve_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_carve.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_establish_session_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_recv_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_es_gen.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The decoded hello of a message (the lenient decode of the image: some     *)
(* hello if the bytes decode, else an arbitrary one) and its extensions.     *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_HELLO = new_definition
 `S2N_HSL_CH_HELLO (l:byte list) : tls_client_hello =
    @h. (?r. s2n_get_client_hello_gcc13_O2 l = SOME(h,r)) \/
        s2n_get_client_hello_gcc13_O2 l = NONE`;;

let S2N_HSL_CH_EXTS = define
 `S2N_HSL_CH_EXTS (ClientHello v r s c m e) = (e:tls_exts option)`;;

let S2N_HSL_CH_HELLO_SOME = prove
 (`!l h r. s2n_get_client_hello_gcc13_O2 l = SOME(h,r)
           ==> S2N_HSL_CH_HELLO l = h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HSL_CH_HELLO] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:tls_client_hello` THEN
  BETA_TAC THEN ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The decoder of AWS-LC's region that the chain keeps: at a memory m the    *)
(* tuple of the decoders of the aead contexts, the blocks, the ciphers, the  *)
(* keys of the certificates and the residual one. The digest group           *)
(* (mo) and the key exchange group (kko) of s2n_lib_ties determine it; the   *)
(* decoder of the digest states (mdr) and that of the key objects (kv) are   *)
(* not in it (the lookup of the name creates and frees digest contexts and   *)
(* the key share creates the key of the server).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_KO = new_definition
 `S2N_HSL_CH_KO (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (pkv:num->int64->num option) (ro:num->Q) (m:num) =
    (aeadv m, blkv m, cipv m, pkv m, ro m)`;;

let S2N_HSL_CH_KO_KEEP = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (pkv:num->int64->num option) (ro:num->Q)
    m0 m1.
     S2N_HSL_CH_KO aeadv blkv cipv pkv ro m1 =
     S2N_HSL_CH_KO aeadv blkv cipv pkv ro m0
     ==> aeadv m1 = aeadv m0 /\ blkv m1 = blkv m0 /\ cipv m1 = cipv m0 /\
         pkv m1 = pkv m0 /\ ro m1 = ro m0`,
  REWRITE_TAC[S2N_HSL_CH_KO; PAIR_EQ]);;

let S2N_HSL_CH_KO_TIES = prove
 (`!(mdr:num->int64->num->byte list->bool) (mo:num->K)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ao:num->L)
    (kv:num->int64->kex_obj option) (kko:num->M)
    (pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (sko:num->N) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q).
     s2n_lib_ties mdr mo aeadv blkv cipv ao kv kko pkv scv sko xv xo dhv dho
       rko ro
     ==> (!m1 m2. mo m1 = mo m2
                  ==> S2N_HSL_CH_KO aeadv blkv cipv pkv ro m1 =
                      S2N_HSL_CH_KO aeadv blkv cipv pkv ro m2 /\
                      kv m1 = kv m2) /\
         (!m1 m2. kko m1 = kko m2
                  ==> S2N_HSL_CH_KO aeadv blkv cipv pkv ro m1 =
                      S2N_HSL_CH_KO aeadv blkv cipv pkv ro m2)`,
  REWRITE_TAC[s2n_lib_ties; S2N_HSL_CH_KO; PAIR_EQ] THEN MESON_TAC[]);;

(* the type K of the chain statements: the product of the decoder values *)
let s2n_hsl_ch_ko_ty =
  `:(int64->(num#byte list)option) # (int64->num option) #
    (int64->C option) # (int64->num option) # Q`;;

(* ------------------------------------------------------------------------- *)
(* The invariant at the entry as one predicate: the statement of the         *)
(* contract unfolded through s2n_hs_recv_contract_rep; its arguments are the *)
(* variables of the contract (n and cfg, xv, regions, heap_repr and live     *)
(* renamed as the chain statements name other things nw, cfgr, xvd,          *)
(* regions0, heap_repr0, live0), the stack pointer sp and the return         *)
(* address ra, the heap h, the ghost g, the body and the kept bytes.         *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_ch_parts (stmt:term) =
  let vs,body = strip_forall stmt in
  let ant,ens = dest_imp body in
  let args = snd(strip_comb ens) in
  let pre = el 1 args in
  let s,pbody = dest_abs pre in
  (vs,ant,s,pbody,ens);;

let s2n_hsl_ch_ren =
 [`nw:num`,`n:num`; `cfgr:tls_cfg`,`cfg:tls_cfg`;
  `xvd:num->int64->x509_obj option`,`xv:num->int64->x509_obj option`;
  `regions0:(int64#num)list`,`regions:(int64#num)list`;
  `heap_repr0:H->armstate->bool`,`heap_repr:H->armstate->bool`;
  `live0:H->(int64#num)list`,`live:H->(int64#num)list`];;

let s2n_hsl_ch_cvars,s2n_hsl_ch_cbody =
  strip_forall S2N_HSL_CH_RECV_CONTRACT_STMT;;
let s2n_hsl_ch_cnum,s2n_hsl_ch_ccon = dest_imp s2n_hsl_ch_cbody;;
let s2n_hsl_ch_cunf =
  (REWRITE_CONV[s2n_hs_recv_contract_rep] THENC DEPTH_CONV BETA_CONV)
  s2n_hsl_ch_ccon;;
let s2n_hsl_ch_ivars,s2n_hsl_ch_ibody =
  strip_forall(rand(concl s2n_hsl_ch_cunf));;
let s2n_hsl_ch_iant,s2n_hsl_ch_iens = dest_imp s2n_hsl_ch_ibody;;
let s2n_hsl_ch_ipre =
  let args = snd(strip_comb s2n_hsl_ch_iens) in
  dest_abs (el 1 args);;

let s2n_hsl_ch_rename_var v =
  try fst(find (fun (n,ov) -> ov = v) s2n_hsl_ch_ren) with Failure _ -> v;;

let s2n_hsl_ch_ren2 =
  s2n_hsl_ch_ren @
  [`sp:int64`,`stackpointer:int64`; `ra:int64`,`returnaddress:int64`];;

let s2n_hsl_ch_inv_body =
  list_mk_conj [vsubst s2n_hsl_ch_ren2 s2n_hsl_ch_cnum;
                vsubst s2n_hsl_ch_ren2 s2n_hsl_ch_iant;
                vsubst s2n_hsl_ch_ren2 (snd s2n_hsl_ch_ipre)];;

let rec s2n_hsl_ch_uniq l =
  match l with
    [] -> []
  | x::t -> x :: s2n_hsl_ch_uniq (filter (fun y -> y <> x) t);;

let s2n_hsl_ch_inv_args =
  let cands =
    map s2n_hsl_ch_rename_var s2n_hsl_ch_cvars @
    map (fun v -> vsubst s2n_hsl_ch_ren2 v) s2n_hsl_ch_ivars @
    [fst s2n_hsl_ch_ipre] in
  let fv = frees s2n_hsl_ch_inv_body in
  filter (fun v -> mem v fv) (s2n_hsl_ch_uniq cands);;

let S2N_HSL_CH_INV =
  let ty = itlist (fun v r -> mk_type("fun",[type_of v; r]))
             s2n_hsl_ch_inv_args bool_ty in
  let lhs = list_mk_comb(mk_var("S2N_HSL_CH_INV",ty),s2n_hsl_ch_inv_args) in
  new_definition (mk_eq(lhs,s2n_hsl_ch_inv_body));;

let s2n_hsl_ch_inv_app =
  list_mk_comb(mk_const("S2N_HSL_CH_INV",[]),s2n_hsl_ch_inv_args);;

(* ------------------------------------------------------------------------- *)
(* The statements of the chain, as lists of conjuncts (right spine).         *)
(* ------------------------------------------------------------------------- *)

let rec s2n_hsl_ch_spine tm =
  try let l,r = dest_conj tm in l :: s2n_hsl_ch_spine r
  with Failure _ -> [tm];;

let s2n_hsl_ch_chr_stmt =
  inst [s2n_hsl_ch_ko_ty,`:K`]
    S2N_CLIENT_HELLO_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let s2n_hsl_ch_es_stmt =
  S2N_ESTABLISH_SESSION_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let (s2n_hsl_ch_chr_vars,s2n_hsl_ch_chr_ant,s2n_hsl_ch_chr_s,
     s2n_hsl_ch_chr_pre,s2n_hsl_ch_chr_ens) =
  s2n_hsl_ch_parts s2n_hsl_ch_chr_stmt;;
let s2n_hsl_ch_chr_ant_conjs = s2n_hsl_ch_spine s2n_hsl_ch_chr_ant;;
let s2n_hsl_ch_chr_pre_conjs = s2n_hsl_ch_spine s2n_hsl_ch_chr_pre;;
let (s2n_hsl_ch_es_vars,s2n_hsl_ch_es_ant,s2n_hsl_ch_es_s,
     s2n_hsl_ch_es_pre,s2n_hsl_ch_es_ens) =
  s2n_hsl_ch_parts s2n_hsl_ch_es_stmt;;
let s2n_hsl_ch_es_ant_conjs = s2n_hsl_ch_spine s2n_hsl_ch_es_ant;;
let s2n_hsl_ch_es_pre_conjs = s2n_hsl_ch_spine s2n_hsl_ch_es_pre;;

let () =
  if length s2n_hsl_ch_chr_ant_conjs <> 79 ||
     length s2n_hsl_ch_chr_pre_conjs <> 102 ||
     length s2n_hsl_ch_es_ant_conjs <> 22 ||
     length s2n_hsl_ch_es_pre_conjs <> 15
  then failwith "s2n_hsl_ch_ghosts: the chain statements have changed";;

(* ------------------------------------------------------------------------- *)
(* The ghost substitution: the variables of the chain that are given by      *)
(* terms (new,old); placeholders BLq (the blocks carved), ALq (the           *)
(* allocation of the message), HLq (the decoded hello), DCq (its decode) and *)
(* VWq (the view of the stored hello) are expanded after the substitution.   *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_ch_expand sub tm =
  let rec go t n =
    if n > 12 then failwith "s2n_hsl_ch_expand: no fixpoint" else
    let t' = vsubst sub t in
    if aconv t' t then t else go t' (n+1) in
  go tm 0;;

let s2n_hsl_ch_imps =
 [`imp "__tls_get_addr":int64`,`tga:int64`; `imp "memmove":int64`,`mmf:int64`;
  `imp "memset":int64`,`msf:int64`; `imp "memcpy":int64`,`mcpf:int64`;
  `imp "malloc":int64`,`fm:int64`; `imp "free":int64`,`ff:int64`;
  `imp "memcmp":int64`,`mcf:int64`; `imp "strlen":int64`,`slf:int64`;
  `imp "__ctype_tolower_loc":int64`,`tlf:int64`;
  `imp "EVP_MD_CTX_new":int64`,`nwf:int64`;
  `imp "EVP_DigestInit_ex":int64`,`dif:int64`;
  `imp "EVP_MD_CTX_md":int64`,`mdf:int64`;
  `imp "EVP_DigestUpdate":int64`,`duf:int64`;
  `imp "EVP_MD_CTX_size":int64`,`szf:int64`;
  `imp "EVP_DigestFinal_ex":int64`,`fnf:int64`;
  `imp "EVP_DigestFinalXOF":int64`,`xff:int64`;
  `imp "EVP_MD_CTX_free":int64`,`fcf:int64`];;

let s2n_hsl_ch_bl =
  `[(conn:int64,s2n_connection_size); (config:int64,s2n_config_size)]`;;
let s2n_hsl_ch_alloc =
  `(alloc:H->num->int64#H) (h:H) (val(word_sub (wc:int32) (rc:int32)))`;;

let s2n_hsl_ch_raw_sub =
  s2n_hsl_ch_imps @
 [`word_sub (sp:int64) (word 128)`,`stackpointer:int64`;
  `S2N_HSL_CH_KO (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option)
     (pkv:num->int64->num option) (ro:num->Q)`,
    mk_var("ko",mk_type("fun",[`:num`;s2n_hsl_ch_ko_ty]));
  `s2n_hsee_carves (BLq:(int64#num)list) (regions0:(int64#num)list)`,
    `regions:(int64#num)list`;
  `s2n_hsee_carves_repr (heap_repr0:H->armstate->bool)
     (live0:H->(int64#num)list) (BLq:(int64#num)list)`,
    `heap_repr:H->armstate->bool`;
  `s2n_hsee_carves_live (live0:H->(int64#num)list) (BLq:(int64#num)list)`,
    `live:H->(int64#num)list`;
  `config:int64`,`xa:int64`; `(s2n_config_size:num)`,`xl:num`;
  `216`,`ntab:num`;
  `if (override:int64) = word 0 then (cpolicy:int64) else override`,
    `pol:int64`;
  `FST(ALq:int64#H)`,`p:int64`;
  `SND(ALq:int64#H)`,`h1:H`;
  `csv:num->num`,`svv:num->num`;
  `recvx:num->int64`,`recvf:num->int64`];;

let s2n_hsl_ch_hello = `S2N_HSL_CH_HELLO (l:byte list)`;;
let s2n_hsl_ch_dec = `s2n_get_client_hello_gcc13_O2 (l:byte list)`;;
let s2n_hsl_ch_view =
  `s2n_pch_view_gcc13_O2
     (word_add (conn:int64) (word s2n_connection__client_hello))
     (read memory (s:armstate))`;;

let s2n_hsl_ch_phs =
 [s2n_hsl_ch_bl,`BLq:(int64#num)list`;
  s2n_hsl_ch_alloc,`ALq:int64#H`;
  s2n_hsl_ch_hello,`HLq:tls_client_hello`;
  s2n_hsl_ch_dec,`DCq:(tls_client_hello#byte list)option`;
  s2n_hsl_ch_view,
  `VWq:byte#byte list#(int32#byte list)#(int32#byte list)#
       (int32#byte list)#(num->(int32#byte list)#int16)`];;
let s2n_hsl_ch_pf tm = vsubst s2n_hsl_ch_phs tm;;

let s2n_hsl_ch_raw_sub2 =
 [`if (cdata:int64) = word 0
   then (if (wc:int32) = (rc:int32) then (h:H) else (h1:H))
   else (free:H->int64->H) (if wc = rc then h else h1) cdata`,`h2:H`;
  `alloc_ib_carve (p:int64) (val(word_sub (wc:int32) (rc:int32)))
     (regions:(int64#num)list)`,`regions2:(int64#num)list`;
  `alloc_ib_repr (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
     (p:int64) (val(word_sub (wc:int32) (rc:int32)))`,
    `heap_repr2:H->armstate->bool`;
  `alloc_ib_live (live:H->(int64#num)list) (p:int64)`,
    `live2:H->(int64#num)list`;
  `word_or
     (word_or (if s2n_pch_hrr_gcc13_O2 (actual0:byte) (mode:int32)
                    (cv0:byte) (sv0:byte) (htype0:int32)
               then word 0 else (fle:byte)) (word 16))
     (if s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0 htype0 \/ bit 1 fle
      then word 0 else word 2)`,`fl8:byte`;
  `FILTER (\b:int64#num. ~(FST b = cdata))
     ((live:H->(int64#num)list) (h:H))`,`blocks:(int64#num)list`;
  `\k:num. EL k (tls_ch_suites (HLq:tls_client_hello))`,`e:num->int16`;
  `EL 0 (tls_ch_suites (HLq:tls_client_hello))`,`v:int16`;
  `if (DCq:(tls_client_hello#byte list)option) = NONE then word 0
   else word_add (p:int64)
          (word(37 + LENGTH(tls_ch_sid (HLq:tls_client_hello))))`,
    `wire:int64`;
  `(if (DCq:(tls_client_hello#byte list)option) = NONE then word 0
    else word(2 * LENGTH(tls_ch_suites (HLq:tls_client_hello)))):int32`,
    `csz:int32`;
  `\j:num. S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (HLq:tls_client_hello))
                         ((iana:num->int16) j)`,`d:num->byte list`;
  (* the witnesses of the callbacks of the extensions: the summaries of the  *)
  (* library's callbacks and of the if_missing functions (s2n_chv2_kt_spec)  *)
  `S2N_KT_RS (mdr:num->int64->num->byte list->bool) (d:num->byte list)
     (val (ecnt:byte)) (ecv:num->int64) (eids:num->int16)
     (cvsz:num->byte) (cvnid:num->int32)
     (kv:num->int64->kex_obj option) (pt:tls_ptf)`,
    `R:num->num->num->num->num->bool`;
  `S2N_KT_ES`,`E:num->num->num->num->num->bool`;
  `S2N_KT_MB`,`mb:num->num->bool`;
  `S2N_KT_MW`,`mw':num->num->num`;
  `S2N_KT_MERR`,`merr:num->num->num`;
  `S2N_KT_WO`,`wo:num->num`;
  `S2N_KT_WL`,`wl:num->num`];;

let s2n_hsl_ch_sub =
  let raw = map (fun (n,ov) -> (s2n_hsl_ch_pf n,ov))
              (s2n_hsl_ch_raw_sub @ s2n_hsl_ch_raw_sub2) in
  map (fun (n,ov) -> (s2n_hsl_ch_expand raw n,ov)) raw;;

let s2n_hsl_ch_beta tm = rand(concl(DEPTH_CONV BETA_CONV tm));;
let s2n_hsl_ch_chr_ant_sub =
  map (fun c -> s2n_hsl_ch_beta (vsubst s2n_hsl_ch_sub c))
      s2n_hsl_ch_chr_ant_conjs;;
let s2n_hsl_ch_chr_pre_sub =
  map (fun c -> s2n_hsl_ch_beta (vsubst s2n_hsl_ch_sub c))
      s2n_hsl_ch_chr_pre_conjs;;

(* ------------------------------------------------------------------------- *)
(* The groups of the conjuncts of s2n_client_hello_recv. ca i, cp i: the     *)
(* conjunct i of the antecedent and of the precondition after the            *)
(* substitution.                                                             *)
(* ------------------------------------------------------------------------- *)

let rec s2n_hsl_ch_upto a b =
  if a > b then [] else a :: s2n_hsl_ch_upto (a+1) b;;

(* the leaves of a conjunction below foralls and implications *)
let rec s2n_hsl_ch_leaves tm =
  if is_forall tm then
    let v,b = dest_forall tm in
    map (fun l -> mk_forall(v,l)) (s2n_hsl_ch_leaves b)
  else if is_imp tm then
    let p,q = dest_imp tm in
    map (fun l -> mk_imp(p,l)) (s2n_hsl_ch_leaves q)
  else if is_conj tm then
    s2n_hsl_ch_leaves (lhand tm) @ s2n_hsl_ch_leaves (rand tm)
  else [tm];;

let s2n_hsl_ch_split_imp tm =
  let p,q = dest_imp tm in map (fun c -> mk_imp(p,c)) (conjuncts q);;

let s2n_hsl_ch_ca i = el (i-1) s2n_hsl_ch_chr_ant_sub;;
let s2n_hsl_ch_cp i = el (i-1) s2n_hsl_ch_chr_pre_sub;;

let s2n_hsl_ch_a69 = s2n_hsl_ch_split_imp (s2n_hsl_ch_ca 69);;
let s2n_hsl_ch_p10 = s2n_hsl_ch_split_imp (s2n_hsl_ch_cp 10);;
let s2n_hsl_ch_p58 =
  conjuncts(rand(concl(REWRITE_CONV[s2n_sca_data_gcc13_O2]
                         (s2n_hsl_ch_cp 58))));;
let s2n_hsl_ch_p58b = s2n_hsl_ch_leaves (el 1 s2n_hsl_ch_p58);;
let s2n_hsl_ch_p58_facts = [el 0 s2n_hsl_ch_p58b; el 1 s2n_hsl_ch_p58b];;
let s2n_hsl_ch_p58_defs = [el 2 s2n_hsl_ch_p58b; el 3 s2n_hsl_ch_p58b];;
let s2n_hsl_ch_p58_all = hd s2n_hsl_ch_p58 :: s2n_hsl_ch_p58b;;

(* the leaves of A79; those of the callbacks are those of the statement that *)
(* mention the relations R E mb mw' merr and the ranges wo wl, which the     *)
(* lift gives as explicit terms (the summaries of s2n_chv2_kt_spec.ml): no   *)
(* witness is chosen but those of the map of the configuration              *)
let s2n_hsl_ch_a79_leaves = s2n_hsl_ch_leaves (s2n_hsl_ch_ca 79);;
let s2n_hsl_ch_chosen = ([]:term list);;
let s2n_hsl_ch_cbv =
  map (fun n -> find (fun v -> fst(dest_var v) = n) s2n_hsl_ch_chr_vars)
      ["R";"E";"mb";"mw'";"merr";"wo";"wl"];;
let s2n_hsl_ch_a79_raw_leaves =
  s2n_hsl_ch_leaves (el 78 s2n_hsl_ch_chr_ant_conjs);;
let () =
  if length s2n_hsl_ch_a79_raw_leaves <> length s2n_hsl_ch_a79_leaves
  then failwith "s2n_hsl_ch_ghosts: the leaves of A79 changed their number";;
let s2n_hsl_ch_cb_idx =
  filter (fun i -> exists (fun v -> free_in v (el i s2n_hsl_ch_a79_raw_leaves))
                          s2n_hsl_ch_cbv)
         (s2n_hsl_ch_upto 0 (length s2n_hsl_ch_a79_raw_leaves - 1));;
let s2n_hsl_ch_cb_leaves = map (fun i -> el i s2n_hsl_ch_a79_leaves)
                               s2n_hsl_ch_cb_idx;;
let s2n_hsl_ch_a79_rest =
  map (fun i -> el i s2n_hsl_ch_a79_leaves)
      (filter (fun i -> not(mem i s2n_hsl_ch_cb_idx))
              (s2n_hsl_ch_upto 0 (length s2n_hsl_ch_a79_leaves - 1)));;

(* The leaves of A79 other than those of the callbacks are 32: the shape of  *)
(* the decoded hello (1 to 4), the table of the extension types (10 to 13)   *)
(* and the bytes of the parsed connection that the parse keeps (20 to 32)    *)
(* are the group B79; the 11 leaves about the addresses of the connection    *)
(* and of the parsed table of the extensions (the arithmetic of conn + 2808, *)
(* the regions of the table, of the array and of the types of the            *)
(* extensions against the stack, the library and the carved model, the       *)
(* pointers and sizes of the entries of the parsed table; leaves 5 to 9 and  *)
(* 14 to 19) are the group B79P.                                             *)
let s2n_hsl_ch_b79p_idx = [5;6;7;8;9;14;15;16;17;18;19];;
let s2n_hsl_ch_a79_par =
  map (fun i -> el (i-1) s2n_hsl_ch_a79_rest) s2n_hsl_ch_b79p_idx;;
let s2n_hsl_ch_a79_main =
  filter (fun t -> not(mem t s2n_hsl_ch_a79_par)) s2n_hsl_ch_a79_rest;;

(* ghosts that are not conjuncts of the precondition of the chain *)
let s2n_hsl_ch_vw_ty =
  `:byte#byte list#(int32#byte list)#(int32#byte list)#(int32#byte list)#
    (num->(int32#byte list)#int16)`;;
let s2n_hsl_ch_extras = map s2n_hsl_ch_pf
 [`read (memory :> bytes64 (word_add (conn:int64) (word 1592)))
    (s:armstate) = (psk:int64)`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 2032)))
    (s:armstate) = (mn:int32)`;
  `read (memory :> bytes8 (word_add (conn:int64) (word 1504)))
    (s:armstate) = (fex:byte)`;
  `read (memory :> bytes8 (word_add (conn:int64) (word 1505)))
    (s:armstate) = (fwc:byte)`;
  `!t. t < 4 ==> read (memory :> bytes64
        (word_add (conn:int64) (word(1440 + 8 * t)))) (s:armstate) =
       (fem:num->int64) t`;
  `!t. t < 4 ==> read (memory :> bytes64
        (word_add (conn:int64) (word(1472 + 8 * t)))) (s:armstate) =
       (fwm:num->int64) t`;
  `!j:num. j < val (ecnt:byte)
           ==> read (memory :> bytes8
                 (word_add ((ecv:num->int64) j) (word 16))) (s:armstate) =
               (cvsz:num->byte) j /\
               read (memory :> bytes32
                 (word_add (ecv j) (word 4))) s = (cvnid:num->int32) j`;
  `!b:int64#num. read (memory :> bytes b) (s:armstate) =
                 (cont:int64#num->num) b`;
  `val(read (memory :> bytes8 (a_prefs:int64)) (s:armstate)) =
   (a_count:num)`;
  `val(read (memory :> bytes8 (word(pc + 1048896))) (s:armstate)) = (n:num)`;
  `FST (VWq:byte#byte list#(int32#byte list)#(int32#byte list)#
           (int32#byte list)#(num->(int32#byte list)#int16)) = (lv0:byte)`;
  `FST(SND (VWq:byte#byte list#(int32#byte list)#(int32#byte list)#
           (int32#byte list)#(num->(int32#byte list)#int16))) =
   (r0:byte list)`;
  `FST(SND(SND (VWq:byte#byte list#(int32#byte list)#(int32#byte list)#
           (int32#byte list)#(num->(int32#byte list)#int16)))) =
   (sid0:int32#byte list)`;
  `FST(SND(SND(SND (VWq:byte#byte list#(int32#byte list)#
           (int32#byte list)#(int32#byte list)#
           (num->(int32#byte list)#int16))))) = (cs0:int32#byte list)`;
  `FST(SND(SND(SND(SND (VWq:byte#byte list#(int32#byte list)#
           (int32#byte list)#(int32#byte list)#
           (num->(int32#byte list)#int16)))))) = (cm0:int32#byte list)`;
  `SND(SND(SND(SND(SND (VWq:byte#byte list#(int32#byte list)#
           (int32#byte list)#(int32#byte list)#
           (num->(int32#byte list)#int16)))))) =
   (e0:num->(int32#byte list)#int16)`];;

(* the conjuncts of the precondition that are ghost equations (hypotheses) *)
let s2n_hsl_ch_gh_idx =
  [9;11;12;19;20;27;28;46;47;48;50;51;52;53;54;55;56;57;59] @
  s2n_hsl_ch_upto 60 77 @ [83;84;85;86;87;88;89;91;92;93;94;95;96;97;98;99];;

let s2n_hsl_ch_gh =
  map s2n_hsl_ch_cp s2n_hsl_ch_gh_idx @
  (butlast s2n_hsl_ch_p10) @ [hd s2n_hsl_ch_p58] @ s2n_hsl_ch_p58_defs @
  s2n_hsl_ch_extras;;

let s2n_hsl_ch_pick l xs = map (fun i -> el i xs) l;;

let s2n_hsl_ch_groups =
 [("B01", map s2n_hsl_ch_ca [1;32;44;50]);
  ("B02", map s2n_hsl_ch_ca [2;3;4;9;10;29]);
  ("B03", map s2n_hsl_ch_ca [6;7;8;28;39;40]);
  ("B04", map s2n_hsl_ch_ca [59;60;61;62;63;64;65;66]);
  ("B05", map s2n_hsl_ch_cp [16;17;18]);
  ("B06", map s2n_hsl_ch_ca [11;12;13;14;15;16;17;20;21;25;57;58;67;68] @
          s2n_hsl_ch_pick [1;2;3] s2n_hsl_ch_a69);
  ("B07", map s2n_hsl_ch_ca [22;23;70;74;75;76;77] @
          map s2n_hsl_ch_cp [101;102]);
  ("B08", map s2n_hsl_ch_ca [26;27]);
  ("B09", map s2n_hsl_ch_ca [41;42;43;56] @ [s2n_hsl_ch_cp 29]);
  ("B10", map s2n_hsl_ch_ca [33;35;36;37;38] @
          s2n_hsl_ch_pick [0] s2n_hsl_ch_a69);
  ("B11", map s2n_hsl_ch_ca [45;51;52;53;54] @ s2n_hsl_ch_p58_facts);
  ("B12", map s2n_hsl_ch_ca [47;48;49]);
  ("B13", map s2n_hsl_ch_ca [5;18;19] @ [s2n_hsl_ch_cp 21]);
  ("B14", map s2n_hsl_ch_ca [30;31]);
  ("B17", map s2n_hsl_ch_ca [34;71;72;73;78] @
          s2n_hsl_ch_pick [4] s2n_hsl_ch_a69);
  ("B18", s2n_hsl_ch_pick [7] s2n_hsl_ch_a69);
  ("B19", s2n_hsl_ch_pick [5;6] s2n_hsl_ch_a69 @ [last s2n_hsl_ch_p10]);
  ("B20", map s2n_hsl_ch_ca [55]);
  ("B22", map s2n_hsl_ch_ca [24;46]);
  ("B24", map s2n_hsl_ch_cp [13;14;15;22;23;24;25;30;31;32;33;34;35;36;37;
                             38;39;40;41;42;43;44;45;49;78;79;80;81;82;90]);
  ("B25", [s2n_hsl_ch_cp 100]);
  ("B26", [s2n_hsl_ch_cp 26]);
  ("B79", s2n_hsl_ch_a79_main);
  ("B79P", s2n_hsl_ch_a79_par)];;

(* every conjunct is in a group (or is a ghost equation) *)
let () =
  let covered = setify(itlist (fun (_,l) acc -> l @ acc)
                         s2n_hsl_ch_groups []) in
  let miss_a = filter (fun i -> not(mem (s2n_hsl_ch_ca i) covered) &&
                                i <> 69 && i <> 79) (s2n_hsl_ch_upto 1 79)
  and miss_p = filter (fun i -> not(mem (s2n_hsl_ch_cp i) covered) &&
                                not(mem i s2n_hsl_ch_gh_idx) &&
                                i <> 10 && i <> 58 && i > 8)
                      (s2n_hsl_ch_upto 1 102) in
  if miss_a <> [] || miss_p <> []
  then failwith "s2n_hsl_ch_ghosts: a conjunct of the chain is in no group";;

(* ------------------------------------------------------------------------- *)
(* The groups of s2n_establish_session.                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_ch_es_sub = map (fun (n,ov) -> (s2n_hsl_ch_pf n,ov))
 [`Pes:armstate->bool`,`P:armstate->bool`;
  `sec:int64`,`secure:int64`; `config:int64`,`cfg:int64`;
  `65856`,`N:num`; `sk + nw`,`NES:num`;
  `sp:int64`,`stackpointer:int64`; `ra:int64`,`returnaddress:int64`;
  `imp "__tls_get_addr":int64`,`tga:int64`; `imp "strlen":int64`,`slf:int64`;
  `s2n_hsee_carves (BLq:(int64#num)list) (regions0:(int64#num)list)`,
    `regions:(int64#num)list`;
  `x19e:int64`,`x19_init:int64`; `x20e:int64`,`x20_init:int64`;
  `x29e:int64`,`x29_init:int64`];;

let s2n_hsl_ch_es_ant_sub =
  map (fun c -> s2n_hsl_ch_beta (vsubst s2n_hsl_ch_es_sub c))
      s2n_hsl_ch_es_ant_conjs;;
let s2n_hsl_ch_es_pre_sub =
  map (fun c -> s2n_hsl_ch_beta (vsubst s2n_hsl_ch_es_sub c))
      s2n_hsl_ch_es_pre_conjs;;
let s2n_hsl_ch_ea i = el (i-1) s2n_hsl_ch_es_ant_sub;;
let s2n_hsl_ch_ep i = el (i-1) s2n_hsl_ch_es_pre_sub;;

let s2n_hsl_ch_es_extras =
 [`read (memory :> bytes64 (word_add (config:int64)
      (word s2n_config__early_data_cb))) (s:armstate) = (cb:int64)`];;

let s2n_hsl_ch_es_gh =
  map s2n_hsl_ch_ep [6;7;8;9] @ s2n_hsl_ch_es_extras;;

let s2n_hsl_ch_es_groups =
 [("EA01", map s2n_hsl_ch_ea [1;2;3;7;8;9]);
  ("EA02", map s2n_hsl_ch_ea [4;5;6]);
  ("EA04", map s2n_hsl_ch_ea [10;11] @ map s2n_hsl_ch_ep [12;13;14;15]);
  ("EA05", [s2n_hsl_ch_ea 12]);
  ("EA13", map s2n_hsl_ch_ea [16;17;18;19;20;21;22]);
  ("EA03", map s2n_hsl_ch_ep [1;2;3;4;5]);
  ("EA06", [s2n_hsl_ch_ep 10])];;

(* ------------------------------------------------------------------------- *)
(* The statements of the lemmas. The map block is what s2n_int_map of the   *)
(* invariant says with its witnesses; the lemmas that mention the witnesses  *)
(* (B08, B09 and the callbacks) have it as a hypothesis.                    *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_ch_mapg =
  `~(map:int64 = word 0) /\
   s2n_map_regs_gcc13_O2 (H:tls_hashf) map cap tbl keys kp mfound mdata mval
     mvr /\
   s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr (s:armstate) /\
   (!k. mfound k ==> LENGTH (mval k) = 32)`;;

let s2n_hsl_ch_map_vars =
 [`cap:num`; `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
  `mfound:byte list->bool`; `mdata:byte list->int64`;
  `mval:byte list->byte list`; `mvr:int64#num->num`];;

let s2n_hsl_ch_hyps_base =
  [s2n_hsl_ch_inv_app; list_mk_conj s2n_hsl_ch_gh];;

let s2n_hsl_ch_close_stmt body =
  let vs = sort (fun a b -> fst(dest_var a) <= fst(dest_var b)) (frees body) in
  list_mk_forall(vs,body);;

let s2n_hsl_ch_mk_lemma extra concl =
  let body0 = list_mk_conj concl in
  let uses_map = exists (fun v -> free_in v body0) s2n_hsl_ch_map_vars in
  let hyps = s2n_hsl_ch_hyps_base @
             (if uses_map then [s2n_hsl_ch_mapg] else []) @ extra in
  s2n_hsl_ch_close_stmt (mk_imp(list_mk_conj hyps,list_mk_conj concl));;

let s2n_hsl_ch_stmts =
  map (fun (n,c) -> (n,s2n_hsl_ch_mk_lemma [] c)) s2n_hsl_ch_groups;;
let s2n_hsl_ch_es_stmts =
  map (fun (n,c) ->
        (n,s2n_hsl_ch_mk_lemma [list_mk_conj s2n_hsl_ch_es_gh] c))
      s2n_hsl_ch_es_groups;;

(* the interface of the callbacks: existential in the witnesses *)
let S2N_HSL_CH_CB_STMT =
  s2n_hsl_ch_mk_lemma []
   [list_mk_exists(s2n_hsl_ch_chosen, list_mk_conj s2n_hsl_ch_cb_leaves)];;

(* the witnesses of the map of the configuration, from the invariant *)
let S2N_HSL_CH_MAPEX_STMT =
  s2n_hsl_ch_close_stmt
    (mk_imp(list_mk_conj s2n_hsl_ch_hyps_base,
            list_mk_exists(s2n_hsl_ch_map_vars, s2n_hsl_ch_mapg)));;

(* the whole antecedent and precondition of the chain at the entry *)
let s2n_hsl_ch_asm_concl =
  map s2n_hsl_ch_ca (filter (fun i -> i <> 69 && i <> 79)
                            (s2n_hsl_ch_upto 1 79)) @
  s2n_hsl_ch_a79_leaves @ s2n_hsl_ch_a69 @
  map s2n_hsl_ch_cp (filter (fun i -> i <> 10 && i <> 58)
                            (s2n_hsl_ch_upto 9 102)) @
  s2n_hsl_ch_p10 @ s2n_hsl_ch_p58_all;;

let S2N_HSL_CH_CHR_ANTPRE_STMT =
  s2n_hsl_ch_close_stmt
    (mk_imp(list_mk_conj s2n_hsl_ch_hyps_base,
       list_mk_exists(s2n_hsl_ch_chosen @ s2n_hsl_ch_map_vars,
                      list_mk_conj s2n_hsl_ch_asm_concl)));;

(* the part of s2n_establish_session that does not mention the predicates of *)
(* the call: A1-A12, A16-A22, P1-P10, P12-P15                                *)
let s2n_hsl_ch_es_asm_concl =
  map s2n_hsl_ch_ea [1;2;3;4;5;6;7;8;9;10;11;12;16;17;18;19;20;21;22] @
  map s2n_hsl_ch_ep [1;2;3;4;5;6;7;8;9;10;12;13;14;15];;
let S2N_HSL_CH_ES_ANTPRE_STMT =
  s2n_hsl_ch_mk_lemma [list_mk_conj s2n_hsl_ch_es_gh]
    s2n_hsl_ch_es_asm_concl;;

(* ------------------------------------------------------------------------- *)
(* The discharge of the contract of s2n_establish_session (B4,               *)
(* S2N_ESGD_DISCHARGE_STMT) at the entry: its 13 hypotheses, and the         *)
(* predicate P of the discharge (the antecedent that does not mention the    *)
(* stack pointer and the memory facts of the precondition of the chain),     *)
(* applied to the state, for the witnesses of the existential. The stack     *)
(* pointer of the chain is the one of the contract minus 128, esp is sp and  *)
(* NES is sk + nw.                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_ch_esd_stmt =
  inst [s2n_hsl_ch_ko_ty,`:K`] S2N_ESGD_DISCHARGE_STMT;;
let s2n_hsl_ch_esd_vars,s2n_hsl_ch_esd_body =
  strip_forall s2n_hsl_ch_esd_stmt;;
let s2n_hsl_ch_esd_ante,s2n_hsl_ch_esd_concl = dest_imp s2n_hsl_ch_esd_body;;
let s2n_hsl_ch_esd_hyps = s2n_hsl_ch_spine s2n_hsl_ch_esd_ante;;

let s2n_hsl_ch_esd_sub =
  s2n_hsl_ch_sub @
  map (fun (n,ov) -> (s2n_hsl_ch_pf n,ov))
   [`sp:int64`,`esp:int64`; `sk + nw`,`NES:num`];;

let s2n_hsl_ch_esd_hyps_sub =
  map (fun c -> s2n_hsl_ch_beta (vsubst s2n_hsl_ch_esd_sub c))
      s2n_hsl_ch_esd_hyps;;

let s2n_hsl_ch_esd_p_tm =
  let p = inst [s2n_hsl_ch_ko_ty,`:K`] s2n_esgd_p_tm in
  s2n_hsl_ch_beta (vsubst s2n_hsl_ch_esd_sub p);;
let s2n_hsl_ch_esd_p_s = mk_comb(s2n_hsl_ch_esd_p_tm,`s:armstate`);;

(* the hypotheses of the discharge but the stack leaf (the 10th, which is    *)
(* the whole of A79 at the stack pointer of the call)                        *)
let s2n_hsl_ch_dh10 = el 9 s2n_hsl_ch_esd_hyps_sub;;
let s2n_hsl_ch_dhx_concl =
  (map (fun i -> el i s2n_hsl_ch_esd_hyps_sub) [0;1;2;3;4;5;6;7;8]) @
  (map (fun i -> el i s2n_hsl_ch_esd_hyps_sub) [10;11;12]);;

let S2N_HSL_CH_DHX_STMT =
  s2n_hsl_ch_mk_lemma [list_mk_conj s2n_hsl_ch_es_gh] s2n_hsl_ch_dhx_concl;;

let S2N_HSL_CH_ESD_STMT =
  s2n_hsl_ch_close_stmt
    (mk_imp(list_mk_conj [s2n_hsl_ch_inv_app; list_mk_conj s2n_hsl_ch_gh;
                          list_mk_conj s2n_hsl_ch_es_gh],
       list_mk_exists(s2n_hsl_ch_chosen @ s2n_hsl_ch_map_vars,
         list_mk_conj (s2n_hsl_ch_esd_hyps_sub @ [s2n_hsl_ch_esd_p_s]))));;

(* ------------------------------------------------------------------------- *)
(* The ghost variables with the functions of the state that give them (for   *)
(* the instance, s2n_hsl_ch_instance.ml): the equations f s = g of GH and    *)
(* ESGH, ordered so that each function mentions only earlier ghosts.         *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_ch_ghost_of_conj (c:term) : (term*term) list =
  let sv = `s:armstate` in
  let rec peel c bound =
    if is_forall c then
      let v,b = dest_forall c in peel b (bound @ [v])
    else if is_imp c then peel (snd(dest_imp c)) bound
    else if is_conj c then
      flat(map (fun x -> peel x bound) (conjuncts c))
    else if is_eq c then
      let l,r = dest_eq c in
      let rv,rargs = strip_comb r in
      if is_var rv && forall (fun a -> mem a bound) rargs &&
         free_in sv l && not(free_in sv r)
      then [(rv, list_mk_abs(sv :: rargs, l))]
      else []
    else [] in
  peel c [];;

let s2n_hsl_ch_order_pairs (ps:(term*term)list) =
  let vars = map fst ps in
  let rec go done_ rest =
    if rest = [] then rev done_ else
    let ready,notready =
      partition (fun (v,f) ->
        forall (fun u -> not(mem u vars) || u = v ||
                         exists (fun (w,_) -> w = u) done_)
               (frees f)) rest in
    if ready = [] then failwith "s2n_hsl_ch_order_pairs: cycle"
    else go (rev ready @ done_) notready in
  go [] ps;;

let rec s2n_hsl_ch_nodup ps =
  match ps with
    [] -> []
  | (v,f)::t -> (v,f) :: s2n_hsl_ch_nodup (filter (fun (w,_) -> w <> v) t);;

let s2n_hsl_ch_ghost_pairs =
  let ps = flat(map s2n_hsl_ch_ghost_of_conj
                 (s2n_hsl_ch_gh @ s2n_hsl_ch_es_gh)) in
  s2n_hsl_ch_order_pairs (s2n_hsl_ch_nodup ps);;

(* ------------------------------------------------------------------------- *)
(* The lemmas, assumed here and proved in s2n_hsl_ch_ghosts_proof.ml.        *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_ch_stmt name =
  assoc name (s2n_hsl_ch_stmts @ s2n_hsl_ch_es_stmts);;

let S2N_HSL_CH_B01 = let th = assume_spec (s2n_hsl_ch_stmt "B01") in
                     fun () -> th;;
let S2N_HSL_CH_B02 = let th = assume_spec (s2n_hsl_ch_stmt "B02") in
                     fun () -> th;;
let S2N_HSL_CH_B03 = let th = assume_spec (s2n_hsl_ch_stmt "B03") in
                     fun () -> th;;
let S2N_HSL_CH_B04 = let th = assume_spec (s2n_hsl_ch_stmt "B04") in
                     fun () -> th;;
let S2N_HSL_CH_B05 = let th = assume_spec (s2n_hsl_ch_stmt "B05") in
                     fun () -> th;;
let S2N_HSL_CH_B06 = let th = assume_spec (s2n_hsl_ch_stmt "B06") in
                     fun () -> th;;
let S2N_HSL_CH_B07 = let th = assume_spec (s2n_hsl_ch_stmt "B07") in
                     fun () -> th;;
let S2N_HSL_CH_B08 = let th = assume_spec (s2n_hsl_ch_stmt "B08") in
                     fun () -> th;;
let S2N_HSL_CH_B09 = let th = assume_spec (s2n_hsl_ch_stmt "B09") in
                     fun () -> th;;
let S2N_HSL_CH_B10 = let th = assume_spec (s2n_hsl_ch_stmt "B10") in
                     fun () -> th;;
let S2N_HSL_CH_B11 = let th = assume_spec (s2n_hsl_ch_stmt "B11") in
                     fun () -> th;;
let S2N_HSL_CH_B12 = let th = assume_spec (s2n_hsl_ch_stmt "B12") in
                     fun () -> th;;
let S2N_HSL_CH_B13 = let th = assume_spec (s2n_hsl_ch_stmt "B13") in
                     fun () -> th;;
let S2N_HSL_CH_B14 = let th = assume_spec (s2n_hsl_ch_stmt "B14") in
                     fun () -> th;;
let S2N_HSL_CH_B17 = let th = assume_spec (s2n_hsl_ch_stmt "B17") in
                     fun () -> th;;
let S2N_HSL_CH_B18 = let th = assume_spec (s2n_hsl_ch_stmt "B18") in
                     fun () -> th;;
let S2N_HSL_CH_B19 = let th = assume_spec (s2n_hsl_ch_stmt "B19") in
                     fun () -> th;;
let S2N_HSL_CH_B20 = let th = assume_spec (s2n_hsl_ch_stmt "B20") in
                     fun () -> th;;
let S2N_HSL_CH_B22 = let th = assume_spec (s2n_hsl_ch_stmt "B22") in
                     fun () -> th;;
let S2N_HSL_CH_B24 = let th = assume_spec (s2n_hsl_ch_stmt "B24") in
                     fun () -> th;;
let S2N_HSL_CH_B25 = let th = assume_spec (s2n_hsl_ch_stmt "B25") in
                     fun () -> th;;
let S2N_HSL_CH_B26 = let th = assume_spec (s2n_hsl_ch_stmt "B26") in
                     fun () -> th;;
let S2N_HSL_CH_B79 = let th = assume_spec (s2n_hsl_ch_stmt "B79") in
                     fun () -> th;;
let S2N_HSL_CH_B79P = let th = assume_spec (s2n_hsl_ch_stmt "B79P") in
                      fun () -> th;;

let S2N_HSL_CH_EA01 = let th = assume_spec (s2n_hsl_ch_stmt "EA01") in
                      fun () -> th;;
let S2N_HSL_CH_EA02 = let th = assume_spec (s2n_hsl_ch_stmt "EA02") in
                      fun () -> th;;
let S2N_HSL_CH_EA03 = let th = assume_spec (s2n_hsl_ch_stmt "EA03") in
                      fun () -> th;;
let S2N_HSL_CH_EA04 = let th = assume_spec (s2n_hsl_ch_stmt "EA04") in
                      fun () -> th;;
let S2N_HSL_CH_EA05 = let th = assume_spec (s2n_hsl_ch_stmt "EA05") in
                      fun () -> th;;
let S2N_HSL_CH_EA06 = let th = assume_spec (s2n_hsl_ch_stmt "EA06") in
                      fun () -> th;;
let S2N_HSL_CH_EA13 = let th = assume_spec (s2n_hsl_ch_stmt "EA13") in
                      fun () -> th;;

let S2N_HSL_CH_MAPEX = let th = assume_spec S2N_HSL_CH_MAPEX_STMT in
                       fun () -> th;;
let S2N_HSL_CH_CB = let th = assume_spec S2N_HSL_CH_CB_STMT in
                    fun () -> th;;
let S2N_HSL_CH_DHX = let th = assume_spec S2N_HSL_CH_DHX_STMT in
                     fun () -> th;;

let S2N_HSL_CH_CHR_ANTPRE =
  let th = assume_spec S2N_HSL_CH_CHR_ANTPRE_STMT in fun () -> th;;
let S2N_HSL_CH_ES_ANTPRE =
  let th = assume_spec S2N_HSL_CH_ES_ANTPRE_STMT in fun () -> th;;
let S2N_HSL_CH_ESD = let th = assume_spec S2N_HSL_CH_ESD_STMT in
                     fun () -> th;;
